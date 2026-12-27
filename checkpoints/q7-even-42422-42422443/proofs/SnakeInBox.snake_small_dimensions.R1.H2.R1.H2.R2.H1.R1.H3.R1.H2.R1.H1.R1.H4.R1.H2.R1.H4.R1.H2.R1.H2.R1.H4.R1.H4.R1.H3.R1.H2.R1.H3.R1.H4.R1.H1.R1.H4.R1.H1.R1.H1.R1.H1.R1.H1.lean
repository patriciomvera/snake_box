import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s35244 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 1062930883168108564) (lf 57349)) (node (lf 1564833) (lf 113262784577614) (lf 1062958370959097926) (lf 1564833)) (node (lf 14698537163) (lf 8265006131814288850990) (lf 14698537163) (lf 14698537163)) (node (lf 7449960527) (lf 107764958068804) (lf 7449960527) (lf 7449960527))) (node (node (lf 1812045835) (lf 3211625) (lf 945864778902454308) (lf 1812045835)) (node (lf 102816082649227) (lf 7600923328666862616592) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135043605) (lf 1117024657037197384) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130743) (lf 12818743388) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422740499) (lf 1080971122617221136) (lf 891806190882308138) (lf 3422740499)) (node (lf 93696104730989123407757334) (lf 10469670940) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778327) (lf 801717705861644300) (lf 778327) (lf 778327)) (node (lf 1056887) (lf 6174474248) (lf 1056887) (lf 1056887))) (node (node (lf 87971199107220) (lf 1597524) (lf 127550328897592) (lf 87971199107220)) (node (lf 1564859) (lf 117659958689846) (lf 1564859) (lf 1564859)) (node (lf 15638257863) (lf 129755190755364) (lf 15638257863) (lf 15638257863)) (node (lf 3375377) (lf 972875385442549772) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1335431) (lf 3424585) (lf 8560181044298291658772) (lf 1335431)) (node (lf 2214797329) (lf 1008923977362178134) (lf 118761349611602) (lf 2214797329)) (node (lf 129755929673868) (lf 100061195862070) (lf 129755929673868) (lf 129755929673868)) (node (lf 1657386792662171752) (lf 108864469696582) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 15944059559947) (lf 3228021) (lf 129749620588580) (lf 15944059559947)) (node (lf 11745452175) (lf 7084252369413516525592) (lf 11745452175) (lf 11745452175)) (node (lf 135804116066455) (lf 9150666042126304673878) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872528070710259515448) (lf 76971988058120) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 46730922074131) (lf 963859940656201752) (lf 972885283597484082) (lf 46730922074131)) (node (lf 1405189058732695576) (lf 8855256896282189807644) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 843877) (lf 1044940126306500620) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 118760409694216) (lf 2023663) (lf 2023663))) (node (node (lf 14698127515) (lf 878301994572759086) (lf 8707755018878469062716) (lf 14698127515)) (node (lf 614467) (lf 12885590080) (lf 614467) (lf 614467)) (node (lf 13282196222757368004680) (lf 105014501474342) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3391773) (lf 7305793435686459179020) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483200005) (lf 3277139) (lf 8707908119275567382548) (lf 2483200005)) (node (lf 8265006124671490523280) (lf 6715299469142098378768) (lf 1062977063193772136) (lf 8265006124671490523280)) (node (lf 15101190289) (lf 8265069192104676802624) (lf 15101190289) (lf 15101190289)) (node (lf 7852679219) (lf 1044946171204460618) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154255887) (lf 3473789) (lf 972885282792177702) (lf 3154255887)) (node (lf 16174817425) (lf 6715398552731947221016) (lf 16174817425) (lf 16174817425)) (node (lf 1794139) (lf 6375637000) (lf 1794139) (lf 1794139)) (node (lf 8255266907) (lf 103358119837704) (lf 8255266907) (lf 8255266907))) (node (node (lf 10537345173) (lf 927848736091652124) (lf 1062947376379822130) (lf 10537345173)) (node (lf 138001394393259) (lf 7896134290838605381660) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892515) (lf 909832138022010900) (lf 1892515) (lf 1892515)) (node (lf 8657838145) (lf 1044950569250865160) (lf 8657838145) (lf 8657838145))) (node (node (lf 51131384569869) (lf 927848737836482614) (lf 8707755023276515573828) (lf 51131384569869)) (node (lf 47834058006599) (lf 117661569302606) (lf 47834058006599) (lf 47834058006599)) (node (lf 109412288176133265261412394) (lf 891817741525762098) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3211559) (lf 118756651794444) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208417415) (lf 3244381) (lf 7785087012) (lf 11208417415)) (node (lf 10846928735012479320070) (lf 105562780467216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 102158438020455122562727954) (lf 9298239982621621616704) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936103172250681444) (lf 115456506323026) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1187857) (lf 10939924496) (lf 972875387455815722) (lf 1187857)) (node (lf 1540274) (lf 1008889885857742872) (lf 1540274) (lf 1540274)) (node (lf 9224371956382669815962) (lf 6376095752) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366077) (lf 891806189405683720) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12282159251) (lf 12214362166) (lf 108857825738808) (lf 12282159251)) (node (lf 106115557187741) (lf 100067235512366) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852564517) (lf 105015306240036) (lf 7852564517) (lf 7852564517)) (node (lf 3252619) (lf 7748299120674179547148) (lf 3252619) (lf 3252619))) (node (node (lf 846764701413228692) (lf 105564055601216) (lf 1062957271447470148) (lf 846764701413228692)) (node (lf 40136939708425) (lf 123159932829786) (lf 40136939708425) (lf 40136939708425)) (node (lf 1639378441600868458) (lf 12818743352) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3162419) (lf 1044916484390027284) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 155655) (lf 3522881) (lf 846758099980615700) (lf 155655)) (node (lf 1564827) (lf 1080977171206242382) (lf 1062958371496099910) (lf 1564827)) (node (lf 14698504331) (lf 1008901980485648430) (lf 14698504331) (lf 14698504331)) (node (lf 16175194319) (lf 1044942872669577284) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033385995) (lf 3244397) (lf 1062958370958917668) (lf 5033385995)) (node (lf 1053944579064422562) (lf 8855301925681393827856) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1761367) (lf 1117005965339295822) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 1062977068226936936) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570453523) (lf 10201096216) (lf 909820589391822890) (lf 5570453523)) (node (lf 855784546461073558) (lf 131951865233436) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827031) (lf 882782499154460684) (lf 1827031) (lf 1827031)) (node (lf 974959) (lf 882808885621522440) (lf 974959) (lf 974959))) (node (node (lf 118757994471574) (lf 14631329882) (lf 129750157590584) (lf 118757994471574)) (node (lf 70922862534689) (lf 138550679928886) (lf 70922862534689) (lf 70922862534689)) (node (lf 16577781959) (lf 7785406500) (lf 16577781959) (lf 16577781959)) (node (lf 3522833) (lf 882782497342423052) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597579) (lf 3195211) (lf 909808496374530068) (lf 1597579)) (node (lf 6509830161) (lf 1008926174237950042) (lf 8707908153360427843666) (lf 6509830161)) (node (lf 12322920488879339945998) (lf 1080963973643927606) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507192107241) (lf 1062958376529264710) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1206973497100812292) (lf 3252619) (lf 129750157590564) (lf 1206973497100812292)) (node (lf 16040452239) (lf 100065759117336) (lf 16040452239) (lf 16040452239)) (node (lf 9076798002144061472918) (lf 9298240000213807661152) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775456473) (lf 81366276538376) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 46730922074117) (lf 1080953530968047640) (lf 972886383109128242) (lf 46730922074117)) (node (lf 67624059232307) (lf 7600923335263932383260) (lf 67624059232307) (lf 67624059232307)) (node (lf 942183) (lf 105012756643852) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 107759924707336) (lf 1958079) (lf 1958079))) (node (node (lf 14698111115) (lf 107214061338670) (lf 118759873019964) (lf 14698111115)) (node (lf 1663171) (lf 131954281152576) (lf 1663171) (lf 1663171)) (node (lf 16712016101) (lf 882798991828877354) (lf 16712016101) (lf 16712016101)) (node (lf 3359007) (lf 8560172032700990390284) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 91265639432228) (lf 13221601413)) (node (lf 417827) (lf 8264825971336519286800) (lf 417827) (lf 417827)) (node (lf 131956429406352) (lf 1008911876090396736) (lf 131956429406352) (lf 131956429406352)) (node (lf 16577880243) (lf 111063493148746) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723143) (lf 3383707) (lf 882796794214907942) (lf 5301723143)) (node (lf 63225878470707) (lf 8264925054926368129048) (lf 63225878470707) (lf 63225878470707)) (node (lf 51133398212635) (lf 105015306240008) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599003) (lf 115454224138248) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237015) (lf 981874339434151964) (lf 103360267518008) (lf 1237015)) (node (lf 138001260044443) (lf 981870486714220572) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990851) (lf 118760074805268) (lf 1990851) (lf 1990851)) (node (lf 17249050817) (lf 129756868476936) (lf 17249050817) (lf 17249050817))) (node (node (lf 85837127663781805736280076) (lf 1008913531129298998) (lf 8560199085085080240196) (lf 85837127663781805736280076)) (node (lf 98530627489893313900199942) (lf 136353267253326) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726059) (lf 122607492628530) (lf 15906726059) (lf 15906726059)) (node (lf 3326247) (lf 1044912086343974924) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13745036271623) (lf 3375457) (lf 118759872757796) (lf 13745036271623)) (node (lf 11745419399) (lf 117657408552976) (lf 11745419399) (lf 11745419399)) (node (lf 1089988771729391762) (lf 1117005965339246664) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13724936103172250566740) (lf 14967046236) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1224996691971784716) (lf 819744752043212816) (lf 909820588183715882) (lf 1224996691971784716)) (node (lf 1499191) (lf 963853888913047576) (lf 1499191) (lf 1499191)) (node (lf 68725718605909) (lf 129749620613128) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658419772) (lf 1044928579017981960) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14429905047) (lf 13087752250) (lf 118760812396600) (lf 14429905047)) (node (lf 139100906021021) (lf 113261375242286) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906676933) (lf 107758515421220) (lf 15906676933) (lf 15906676933)) (node (lf 3318163) (lf 666609718449569804) (lf 3318163) (lf 3318163))) (node (node (lf 270363) (lf 963875884313002048) (lf 1062957271984472132) (lf 270363)) (node (lf 1477220814650114056) (lf 136354475212896) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16175177963) (lf 118760075132988) (lf 16175177963) (lf 16175177963)) (node (lf 3424567) (lf 747678909788897300) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 7748515297854340235284) (lf 77978150488493595035746308)) (node (lf 1826967) (lf 119857706909780) (lf 1044953874362597450) (lf 1826967)) (node (lf 1941707) (lf 8855446057362144362542) (lf 1941707) (lf 1941707)) (node (lf 16040911055) (lf 1062972120760156228) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476770955) (lf 3375473) (lf 1044946171204288548) (lf 11476770955)) (node (lf 1433647) (lf 1008885487811330064) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248573974) (lf 1080981565829988436) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 66528440393833) (lf 129750157590623) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161191059) (lf 878304192119652376) (lf 8560235099588448108586) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 7600842270470639566876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585337444088922204) (lf 909804096918732812) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105591) (lf 118759872757768) (lf 2105591) (lf 2105591))) (node (node (lf 3959660571) (lf 16107044899) (lf 882808887232200764) (lf 3959660571)) (node (lf 11806492703664705568800) (lf 12482936890) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528037642343) (lf 882810541465698342) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326229) (lf 76971988418572) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1089541) (lf 3342667) (lf 945837293393559572) (lf 1089541)) (node (lf 12953329821) (lf 1135026965952036954) (lf 129756868477020) (lf 12953329821)) (node (lf 13893197967) (lf 927847081589669952) (lf 13893197967) (lf 13893197967)) (node (lf 16175177961) (lf 945866978798223434) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731940491) (lf 3506553) (lf 972870989140803622) (lf 9731940491)) (node (lf 1581231) (lf 113259898847256) (lf 1581231) (lf 1581231)) (node (lf 136903762043033) (lf 12818571300) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905708339416) (lf 909808493555515400) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10182981046451145187346) (lf 10940022812) (lf 909824989048946738) (lf 10182981046451145187346)) (node (lf 67623924949035) (lf 8265006121918684200988) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892581) (lf 860280997248581652) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 108857825738760) (lf 8658067569) (lf 8658067569))) (node (node (lf 15944730714125) (lf 1080971124630487086) (lf 1062952873400959036) (lf 15944730714125)) (node (lf 46734143692805) (lf 688200) (lf 46734143692805) (lf 46734143692805)) (node (lf 8255283307) (lf 1004413778987139114) (lf 8255283307) (lf 8255283307)) (node (lf 3522847) (lf 891789698207891468) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1006706695) (lf 3490135) (lf 97864319909924) (lf 1006706695)) (node (lf 160531180961796) (lf 6715317483540607893520) (lf 160531180961796) (lf 160531180961796)) (node (lf 63228026200147) (lf 8265105220901695832128) (lf 63228026200147) (lf 63228026200147)) (node (lf 1126035163082014898) (lf 122610043732050) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 11745239183) (lf 3506559) (lf 891803993469665318) (lf 11745239183)) (node (lf 12550856883) (lf 8264961083723387158552) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825608357357895706) (lf 107758515421192) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250203) (lf 129749620129800) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838675991) (lf 1080953531236483100) (lf 945863679390810168) (lf 5838675991)) (node (lf 9224227824150619963546) (lf 8855401011470265925660) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315726437) (lf 1062954525352886292) (lf 7315726437) (lf 7315726437)) (node (lf 17248952513) (lf 7785381896) (lf 17248952513) (lf 17248952513))) (node (node (lf 103914386186389) (lf 107214866546746) (lf 8560235113882099269700) (lf 103914386186389)) (node (lf 127008023109831) (lf 15033172052) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250155) (lf 97864320278578) (lf 16846250155) (lf 16846250155)) (node (lf 3260715) (lf 1062926485658894348) (lf 3260715) (lf 3260715)))) (node (node (node (lf 40133852209157) (lf 3490145) (lf 103361878130724) (lf 40133852209157)) (node (lf 8486322024707295297670) (lf 136349106503696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327672045651) (lf 136347495596104) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147479) (lf 129757339123820) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187983) (lf 107212047974416) (lf 7453367404769078444074) (lf 1187983)) (node (lf 65424767508519) (lf 8855446045267516456984) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332555767837) (lf 860268902083624972) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224653501) (lf 1044932977064558600) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 31337759301641) (lf 13087801408) (lf 118761349333048) (lf 31337759301641)) (node (lf 16980091037) (lf 131953073193006) (lf 16980091037) (lf 16980091037)) (node (lf 7047274567) (lf 111057050353700) (lf 7047274567) (lf 7047274567)) (node (lf 3211529) (lf 118756651335692) (lf 3211529) (lf 3211529))) (node (node (lf 221207) (lf 113262784528456) (lf 945864779573641286) (lf 221207)) (node (lf 1663051) (lf 138555109113976) (lf 1663051) (lf 1663051)) (node (lf 16980517101) (lf 909834883244310596) (lf 16980517101) (lf 16980517101)) (node (lf 3277113) (lf 765693308298412052) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 8707745989688981749780) (lf 1335429)) (node (lf 2214830105) (lf 131952334995540) (lf 111058459787338) (lf 2214830105)) (node (lf 1941701) (lf 864791189650931766) (lf 1941701) (lf 1941701)) (node (lf 1974385) (lf 909835989198389318) (lf 1974385) (lf 1974385))) (node (node (lf 13624369291) (lf 3482023) (lf 127557845188644) (lf 13624369291)) (node (lf 11142328850567594852390) (lf 9298140877041540218896) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119311441649815) (lf 1135026961187029076) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926621122617) (lf 846753699786227720) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 14161240211) (lf 107212584845336) (lf 8707908131370195288106) (lf 14161240211)) (node (lf 66524816023577) (lf 7084369465202851627036) (lf 66524816023577) (lf 66524816023577)) (node (lf 1585337444088922144) (lf 118756651819020) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056439) (lf 103361878130696) (lf 2056439) (lf 2056439))) (node (node (lf 85232590957988797898440714) (lf 16644333688) (lf 7453376421863937851452) (lf 85232590957988797898440714)) (node (lf 1153027620231151776) (lf 136351925076026) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 62129454227529) (lf 1004418176765280294) (lf 62129454227529) (lf 62129454227529)) (node (lf 3490073) (lf 7305757406889440149516) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630585349) (lf 3490127) (lf 118757188861972) (lf 4630585349)) (node (lf 15100813465) (lf 1117024662070427760) (lf 129756868542572) (lf 15100813465)) (node (lf 1843407) (lf 1080969471201968192) (lf 1843407) (lf 1843407)) (node (lf 1974505) (lf 111063492952138) (lf 1974505) (lf 1974505))) (node (node (lf 702640716170477700) (lf 3375485) (lf 118758396330022) (lf 702640716170477700)) (node (lf 16174817455) (lf 123155503644696) (lf 16174817455) (lf 16174817455)) (node (lf 1117015867454570648) (lf 105012755791880) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8389615731) (lf 1062930883167813640) (lf 8389615731) (lf 8389615731))) (node (node (lf 86321931657363) (lf 878301993364799516) (lf 118759202127922) (lf 86321931657363)) (node (lf 103916399648939) (lf 981870486714122268) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876131) (lf 882786897200971796) (lf 1876131) (lf 1876131)) (node (lf 8658034785) (lf 1044946171204288520) (lf 8658034785) (lf 8658034785))) (node (node (lf 51129505521677) (lf 878307492667850806) (lf 7748524331441874059332) (lf 51129505521677)) (node (lf 11953940565910645915652) (lf 16107044936) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449960491) (lf 1044940128319766570) (lf 7449960491) (lf 7449960491)) (node (lf 3260709) (lf 8560199054298754662412) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764917767) (lf 3473755) (lf 14495973412) (lf 4764917767)) (node (lf 1315106069256880132) (lf 9297861653864642740240) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 63227757748243) (lf 9298140903429819285568) (lf 63227757748243) (lf 63227757748243)) (node (lf 68727597867109) (lf 1062964973599031378) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11745222791) (lf 117660831105059) (lf 7231925411090868355114) (lf 11745222791)) (node (lf 16308986035) (lf 8265006119719660945432) (lf 16308986035) (lf 16308986035)) (node (lf 1126021967331868874) (lf 122609103093768) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2072701) (lf 945847186716147720) (lf 2072701) (lf 2072701))) (node (node (lf 10268893331) (lf 11678277678) (lf 1062957271447273528) (lf 10268893331)) (node (lf 68723839311931) (lf 9150593952646429409308) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852630117) (lf 122605479559188) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 666609713080860684) (lf 3187075) (lf 3187075))) (node (node (lf 103914654638221) (lf 981891933633462330) (lf 1044953873959944260) (lf 103914654638221)) (node (lf 1035941177349128326) (lf 123159664394326) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727060930667) (lf 122608700391480) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408175) (lf 891794094777729044) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9740205143286557491204) (lf 3228003) (lf 107758314094628) (lf 9740205143286557491204)) (node (lf 58827831894059) (lf 819734302656217104) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327135158293) (lf 1135026961187029064) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986667575) (lf 127556167467100) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 963877532305375248) (lf 8707746001783609655338) (lf 1204243)) (node (lf 65424633258007) (lf 102265050841116) (lf 65424633258007) (lf 65424633258007)) (node (lf 12839366271999406669852) (lf 860278797688422412) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1153060609606910140) (lf 108856349229064) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10330428900450345598996) (lf 1597512) (lf 14496268344) (lf 10330428900450345598996)) (node (lf 516155) (lf 105565330604086) (lf 516155) (lf 516155)) (node (lf 7986798631) (lf 12818546724) (lf 7986798631) (lf 7986798631)) (node (lf 3195149) (lf 8707610877302113878028) (lf 3195149) (lf 3195149))) (node (node (lf 86441664369572614215221262) (lf 123158389325896) (lf 1044953874094161990) (lf 86441664369572614215221262)) (node (lf 12175256455500754599946) (lf 8855256906177794457646) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211051) (lf 1004418178778546244) (lf 7584211051) (lf 7584211051)) (node (lf 3506491) (lf 909808493555810324) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 90117) (lf 3440961) (lf 81371645542420) (lf 90117)) (node (lf 1826977) (lf 963883583041880142) (lf 108859436531782) (lf 1826977)) (node (lf 15772278987) (lf 8855301942174068244526) (lf 15772278987) (lf 15772278987)) (node (lf 7449927759) (lf 107758515617860) (lf 7449927759) (lf 7449927759))) (node (node (lf 2885787659) (lf 3309929) (lf 118760543928356) (lf 2885787659)) (node (lf 129205167055019) (lf 864770298930003984) (lf 129205167055019) (lf 129205167055019)) (node (lf 12544200348022960848916) (lf 981897974504915022) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880279) (lf 7785406556) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570224147) (lf 1135014318145765392) (lf 8560181056392919564330) (lf 5570224147)) (node (lf 93696104730988573316399126) (lf 117658213859356) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778319) (lf 105012756152332) (lf 778319) (lf 778319)) (node (lf 1056879) (lf 127550328602632) (lf 1056879) (lf 1056879))) (node (node (lf 972865490711134356) (lf 14362632278) (lf 129749620588600) (lf 972865490711134356)) (node (lf 1564855) (lf 123157516910646) (lf 1564855) (lf 1564855)) (node (lf 15638257831) (lf 129749620613156) (lf 15638257831) (lf 15638257831)) (node (lf 3440913) (lf 8707664920497642422284) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1597575) (lf 3490121) (lf 8707754996888236507156) (lf 1597575)) (node (lf 4362346521) (lf 1080981569252753494) (lf 1044950569250947154) (lf 4362346521)) (node (lf 1695823) (lf 927841584434233398) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723052) (lf 108858027245638) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 15944059559941) (lf 3277173) (lf 7785381924) (lf 15944059559941)) (node (lf 16040452267) (lf 8264843990133075312664) (lf 16040452267) (lf 16040452267)) (node (lf 9076798002144061571270) (lf 9150593986731289870426) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872496543863466164280) (lf 1044912086343319560) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 46731190509587) (lf 963877532842246168) (lf 8560172053591711318066) (lf 46731190509587)) (node (lf 1531963) (lf 9150404801462079504412) (lf 1531963) (lf 1531963)) (node (lf 876645) (lf 1044912086343999500) (lf 876645) (lf 876645)) (node (lf 2023647) (lf 107758314094600) (lf 2023647) (lf 2023647))) (node (node (lf 12550627475) (lf 878304193596047406) (lf 891816088097570876) (lf 12550627475)) (node (lf 680003) (lf 117660629778496) (lf 680003) (lf 680003)) (node (lf 16175145191) (lf 860285396771553322) (lf 16175145191) (lf 16175145191)) (node (lf 3473693) (lf 7748515293456293724172) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630683653) (lf 3375445) (lf 1044916485195890708) (lf 4630683653)) (node (lf 303139) (lf 7084234350616960499728) (lf 303139) (lf 303139)) (node (lf 1974497) (lf 9150512907644345892928) (lf 1974497) (lf 1974497)) (node (lf 7986896947) (lf 1062960575552520266) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301739535) (lf 3506557) (lf 882796792604295206) (lf 5301739535)) (node (lf 131954281660560) (lf 7084333434206809341976) (lf 131954281660560) (lf 131954281660560)) (node (lf 51133398278219) (lf 14965571592) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 107756703219720) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268876933) (lf 89620667334684) (lf 882808885621522488) (lf 10268876933)) (node (lf 102816351084699) (lf 8855364982673246896156) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 909808494965243924) (lf 1990891) (lf 1990891)) (node (lf 17249050873) (lf 115456506216456) (lf 17249050873) (lf 17249050873))) (node (node (lf 85835946946058649289785356) (lf 107214598209590) (lf 891820486144081988) (lf 85835946946058649289785356)) (node (lf 56630687948871) (lf 119860592590926) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040960235) (lf 909832140035276850) (lf 16040960235) (lf 16040960235)) (node (lf 3227943) (lf 1044953870201847820) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355901063) (lf 3277149) (lf 891816085010481188) (lf 13355901063)) (node (lf 10847144907794593103878) (lf 9664266256) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 133605361377491) (lf 113255335444552) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936103172250681428) (lf 122609640308818) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 9346855575561) (lf 9664225296) (lf 801734199945347114) (lf 9346855575561)) (node (lf 1458324) (lf 927825091759816728) (lf 1458324) (lf 1458324)) (node (lf 53332555817045) (lf 14966030344) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329235005) (lf 909820588183601160) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429642899) (lf 13087719478) (lf 1044943972181000248) (lf 14429642899)) (node (lf 139101174472891) (lf 102266258800686) (lf 139101174472891) (lf 139101174472891)) (node (lf 6778560549) (lf 12818251812) (lf 6778560549) (lf 6778560549)) (node (lf 3260675) (lf 972858892767887372) (lf 3260675) (lf 3260675))) (node (node (lf 846764701413228684) (lf 927847087293972544) (lf 107759924904004) (lf 846764701413228684)) (node (lf 57729259986953) (lf 131956025983066) (lf 57729259986953) (lf 57729259986953)) (node (lf 1639378441399517284) (lf 882810542942093372) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3277107) (lf 1062930883167944724) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 548871) (lf 3547567) (lf 8707709960891962720276) (lf 548871)) (node (lf 1826971) (lf 1080977173353726030) (lf 945866978596896842) (lf 1826971)) (node (lf 129207314800843) (lf 1116988373153153070) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194287) (lf 1062957271447273535) (lf 16175194287) (lf 16175194287))) (node (node (lf 5033517067) (lf 3260781) (lf 108859436351524) (lf 5033517067)) (node (lf 1053937981793255562) (lf 9150449830861283524624) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12618104422856248672326) (lf 1135020364117213262) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577650871) (lf 1062977062656868447) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 13087473688) (lf 8560199070791429079082) (lf 10134659219)) (node (lf 1107989974220161190) (lf 136349911810076) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827023) (lf 891817738975625228) (lf 1827023) (lf 1827023)) (node (lf 909407) (lf 891816085010481160) (lf 909407) (lf 909407))) (node (node (lf 118757994471572) (lf 15033720928) (lf 7305793462074738245692) (lf 118757994471572)) (node (lf 11806208975238779568160) (lf 105565599039546) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577781927) (lf 14966226980) (lf 16577781927) (lf 16577781927)) (node (lf 3178773) (lf 891789696731381772) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335443) (lf 3244363) (lf 972892978165727252) (lf 1335443)) (node (lf 6510092321) (lf 1008926176385433690) (lf 1044950570056351826) (lf 6510092321)) (node (lf 12322920488879339913230) (lf 8855446061760190873654) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194349) (lf 1062958370959122502) (lf 16175194349) (lf 16175194349))) (node (node (lf 1206980094371930122) (lf 3375481) (lf 7231889380094826070054) (lf 1206980094371930122)) (node (lf 96218744414351) (lf 102264782405656) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798001593970114710) (lf 9298276029010826690656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956185305) (lf 81367618715656) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 46731190509573) (lf 1080971123154092056) (lf 8560181060790966075442) (lf 46731190509573)) (node (lf 33539064422427) (lf 864776895999770652) (lf 33539064422427) (lf 33539064422427)) (node (lf 942187) (lf 76973599350796) (lf 942187) (lf 942187)) (node (lf 9445859000902036996286) (lf 909835981346619400) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698373275) (lf 963877534318641198) (lf 1044953873423073340) (lf 14698373275)) (node (lf 1728707) (lf 136352327729216) (lf 1728707) (lf 1728707)) (node (lf 16712081641) (lf 1004410480452206634) (lf 16712081641) (lf 16712081641)) (node (lf 3440927) (lf 8707745985290935238668) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221666949) (lf 3408215) (lf 909820588183601188) (lf 13221666949)) (node (lf 1368227) (lf 8855121781696298680336) (lf 1368227) (lf 1368227)) (node (lf 1728595) (lf 1080969471202066496) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 111058459811914) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301985295) (lf 3408255) (lf 972886382303821862) (lf 5301985295)) (node (lf 11289920815357227327522) (lf 9150368770466037219352) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 104576584825608357357961290) (lf 97862910623752) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980598971) (lf 14495809544) (lf 16980598971) (lf 16980598971))) (node (node (lf 1677910035) (lf 981891931620196380) (lf 1062952873400696888) (lf 1677910035)) (node (lf 7010609527555859234970) (lf 1008892084881096732) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990819) (lf 105013293318164) (lf 1990819) (lf 1990819)) (node (lf 17249018097) (lf 14496464904) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127663780156267462668) (lf 1080963977066709046) (lf 8707773037675025088580) (lf 85837127663780156267462668)) (node (lf 98531217785703672605851654) (lf 138552290541646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943819) (lf 1062954527366152242) (lf 16040943819) (lf 16040943819)) (node (lf 3162411) (lf 1062926485121892364) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40133315338247) (lf 3408225) (lf 103360267517988) (lf 40133315338247)) (node (lf 15503581351) (lf 119856431841296) (lf 15503581351) (lf 15503581351)) (node (lf 1089990970752647314) (lf 119852807913544) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2023543) (lf 127557845901416) (lf 2023543) (lf 2023543))) (node (node (lf 1224996691971784712) (lf 878301992559493136) (lf 118758664765482) (lf 1224996691971784712)) (node (lf 31339772796967) (lf 1008889885857841176) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398294557) (lf 129757338238984) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658288700) (lf 882803388063301640) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7896026202252887867526) (lf 12885426211) (lf 1044946171204288568) (lf 7896026202252887867526)) (node (lf 12953559197) (lf 11677630510) (lf 12953559197) (lf 12953559197)) (node (lf 129757943210180) (lf 122608700391460) (lf 129757943210180) (lf 129757943210180)) (node (lf 3326211) (lf 76969572335628) (lf 3326211) (lf 3326211))) (node (node (lf 270359) (lf 981890282822516800) (lf 972888583474593862) (lf 270359)) (node (lf 12101532526851584983048) (lf 138553498501216) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16980484331) (lf 891820491177246788) (lf 16980484331) (lf 16980484331)) (node (lf 3506487) (lf 7231889370199221420052) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 972885281584218132) (lf 1106053)) (node (lf 1564815) (lf 119859854393428) (lf 1062968272872112202) (lf 1564815)) (node (lf 1663117) (lf 837769591886659638) (lf 1663117) (lf 1663117)) (node (lf 16040911023) (lf 107764958265412) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624254603) (lf 3408241) (lf 115454895603748) (lf 13624254603)) (node (lf 25841409253391) (lf 1116971880478834704) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311441748167) (lf 1008926169741606996) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440393785) (lf 666609712007053320) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12013723795) (lf 864780748853870616) (lf 1044953872215113770) (lf 12013723795)) (node (lf 35737953558553) (lf 8264925057125391384604) (lf 35737953558553) (lf 35737953558553)) (node (lf 1585320401457348640) (lf 1004413776973873164) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2105583) (lf 103360267517960) (lf 2105583) (lf 2105583))) (node (node (lf 6107144219) (lf 16107462768) (lf 8560172059089269456956) (lf 6107144219)) (node (lf 12953559201) (lf 117660227125306) (lf 12953559201) (lf 12953559201)) (node (lf 62129454243913) (lf 882796792805621798) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375385) (lf 1044912086343680012) (lf 3375385) (lf 3375385)))) (node (node (node (lf 872488965) (lf 3359055) (lf 118757188665364) (lf 872488965)) (node (lf 15100813469) (lf 1080987068958376032) (lf 14496464988) (lf 15100813469)) (node (lf 16040714439) (lf 105558754000960) (lf 16040714439) (lf 16040714439)) (node (lf 16175177961) (lf 1004418179181199434) (lf 16175177961) (lf 16175177961))) (node (node (lf 10537246859) (lf 3539321) (lf 7231925408891845099558) (lf 10537246859)) (node (lf 1433745) (lf 10201235480) (lf 1433745) (lf 1433745)) (node (lf 136904298930329) (lf 107764958093380) (lf 136904298930329) (lf 136904298930329)) (node (lf 1153058410315186392) (lf 945837291111350280) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10182981044251920580612) (lf 10469531676) (lf 8707809056576439468082) (lf 10182981044251920580612)) (node (lf 94905178124558541550665770) (lf 9150449837458353291292) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925349) (lf 1004396185324437524) (lf 1925349) (lf 1925349)) (node (lf 8658067553) (lf 1062958370958917640) (lf 8658067553) (lf 8658067553))) (node (node (lf 33537051025421) (lf 1135014320159031342) (lf 8707908141265799938108) (lf 33537051025421)) (node (lf 11953868501719538221060) (lf 14362001480) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7315742795) (lf 1004418177033715754) (lf 7315742795) (lf 7315742795)) (node (lf 3178789) (lf 8560181039900245147660) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543577607) (lf 3539287) (lf 103358120001572) (lf 1543577607)) (node (lf 160535408844834) (lf 7084252365015470014480) (lf 160535408844834) (lf 160535408844834)) (node (lf 50033483997203) (lf 9298122889031309770816) (lf 50033483997203) (lf 50033483997203)) (node (lf 68727597867123) (lf 115461539463250) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892722831) (lf 3539327) (lf 118758396624934) (lf 13892722831)) (node (lf 12282388627) (lf 8855256894083166552088) (lf 12282388627) (lf 12282388627)) (node (lf 138003407855819) (lf 108864469516296) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250171) (lf 7784923144) (lf 16846250171) (lf 16846250171))) (node (node (lf 3691175955) (lf 1080971123422527516) (lf 118760409694264) (lf 3691175955)) (node (lf 9224227823600260169882) (lf 8265123215508996046876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852597349) (lf 1062930883168428052) (lf 7852597349) (lf 7852597349)) (node (lf 17248821441) (lf 1062977062656868360) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914386186381) (lf 927848738104918074) (lf 8707809066472044118084) (lf 103914386186381)) (node (lf 118211393151111) (lf 16107044948) (lf 118211393151111) (lf 118211393151111)) (node (lf 15772246187) (lf 107756703440952) (lf 15772246187) (lf 15772246187)) (node (lf 3309867) (lf 81367618846740) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 891820483057057828) (lf 40133852274697)) (node (lf 1908903) (lf 138548129792016) (lf 1908903) (lf 1908903)) (node (lf 51132995624981) (lf 138546787287112) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147447) (lf 14497079412) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715085) (lf 927831143100301328) (lf 972885283060613162) (lf 10805715085)) (node (lf 65424767508503) (lf 9150593950447406153752) (lf 65424767508503) (lf 65424767508503)) (node (lf 68725987057693) (lf 666609717040283660) (lf 68725987057693) (lf 68725987057693)) (node (lf 140754468946156) (lf 1062947375842476040) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 31337759285257) (lf 589859) (lf 115454895603768) (lf 31337759285257)) (node (lf 1135012671898730652) (lf 136351119769646) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047274535) (lf 122609103093796) (lf 7047274535) (lf 7047274535)) (node (lf 3293449) (lf 76971988254732) (lf 3293449) (lf 3293449))) (node (node (lf 221199) (lf 13086916680) (lf 8560235114981610897478) (lf 221199)) (node (lf 58829979639883) (lf 7084369475098456277038) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980484325) (lf 1004413780731969604) (lf 16980484325) (lf 16980484325)) (node (lf 3359035) (lf 801722105317441556) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 882786898610257940) (lf 1597573)) (node (lf 2214830097) (lf 131954482479188) (lf 8707908148962381332554) (lf 2214830097)) (node (lf 1613965) (lf 8043645207327418089526) (lf 1613965) (lf 1613965)) (node (lf 62129856946281) (lf 909835982755938374) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624500363) (lf 3506545) (lf 129756868476964) (lf 13624500363)) (node (lf 11142328850567594852366) (lf 9298167898639304491024) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804250415255) (lf 1080987063388209236) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528306077753) (lf 882782497342062600) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161436819) (lf 927831143637172248) (lf 882803388063350834) (lf 14161436819)) (node (lf 1405158271937331224) (lf 819740898920677404) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 17248821465) (lf 105012756447244) (lf 17248821465) (lf 17248821465)) (node (lf 2056431) (lf 891820483057057800) (lf 2056431) (lf 2056431))) (node (node (lf 10537361555) (lf 16644595832) (lf 972886383780216892) (lf 10537361555)) (node (lf 1597507) (lf 138550948364346) (lf 1597507) (lf 1597507)) (node (lf 66527500738633) (lf 105014501277734) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522841) (lf 972880883000770572) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1409392645) (lf 3539279) (lf 1044916484390486036) (lf 1409392645)) (node (lf 12953329809) (lf 1135039060579942512) (lf 1062977062656868444) (lf 12953329809)) (node (lf 1974479) (lf 1116998268757803072) (lf 1974479) (lf 1974479)) (node (lf 2105585) (lf 111057050501194) (lf 2105585) (lf 2105585))) (node (node (lf 1171471) (lf 3391869) (lf 7231970444888118886438) (lf 1171471)) (node (lf 1581201) (lf 131951596797976) (lf 1581201) (lf 1581201)) (node (lf 136354006220952) (lf 76972189384712) (lf 136354006220952) (lf 136354006220952)) (node (lf 8389615723) (lf 81371645247496) (lf 8389615723) (lf 8389615723))) (node (node (lf 10268876947) (lf 878304192388087836) (lf 97864320254002) (lf 10268876947)) (node (lf 103916399648923) (lf 1008892084880998428) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925351) (lf 1004410478975811604) (lf 1925351) (lf 1925351)) (node (lf 8658034753) (lf 111058459639816) (lf 8658034753) (lf 8658034753))) (node (node (lf 33537050976269) (lf 100066497462326) (lf 972886384317087812) (lf 33537050976269)) (node (lf 15369543813) (lf 16643981384) (lf 15369543813) (lf 15369543813)) (node (lf 8255266891) (lf 1062954526829281322) (lf 8255266891) (lf 8255266891)) (node (lf 3309861) (lf 945832893736435724) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3490139) (lf 6174474276) (lf 4765048839)) (node (lf 1368103) (lf 95667175669776) (lf 1368103) (lf 1368103)) (node (lf 63228026183699) (lf 8855446067257749012544) (lf 63228026183699) (lf 63228026183699)) (node (lf 68727597867093) (lf 1062964968028889170) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892706439) (lf 734170311808974864) (lf 7305712387385840779306) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 8855301930079440338968) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 999919527894007962) (lf 115461539381256) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 68727732084845) (lf 118758396182536) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10268893319) (lf 11677491246) (lf 107759924707384) (lf 10268893319)) (node (lf 68723570860061) (lf 9298167905236374257692) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693637) (lf 105014500835364) (lf 7315693637) (lf 7315693637)) (node (lf 3195139) (lf 666609714423037964) (lf 3195139) (lf 3195139))) (node (node (lf 103914386137229) (lf 1008913531397734458) (lf 1062968272469459012) (lf 103914386137229)) (node (lf 1035945575395639430) (lf 131955757547606) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930661) (lf 14497079352) (lf 68727060930661) (lf 68727060930661)) (node (lf 3457327) (lf 945837291111481364) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9740205143287027277830) (lf 3309923) (lf 1044942872669356068) (lf 9740205143287027277830)) (node (lf 10994520702000933650442) (lf 8855256889685120040976) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 64327672045637) (lf 1080987063388209224) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130803) (lf 129755190755420) (lf 16712130803) (lf 16712130803))) (node (node (lf 1543675923) (lf 981891930814890000) (lf 882798993238163498) (lf 1543675923)) (node (lf 65424633159703) (lf 105563585773596) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826911) (lf 860280996711710732) (lf 1826911) (lf 1826911)) (node (lf 139105000063164) (lf 111055640920072) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 10330428900450345598984) (lf 13825761358) (lf 127557845188664) (lf 10330428900450345598984)) (node (lf 516151) (lf 12214403126) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 6376095780) (lf 6912794663) (lf 6912794663)) (node (lf 3244301) (lf 7231889365801174908940) (lf 3244301) (lf 3244301))) (node (node (lf 1319067) (lf 131952334995528) (lf 1062968272603676742) (lf 1319067)) (node (lf 12175328513094792527882) (lf 9150404811357684154414) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211047) (lf 118760410701892) (lf 7584211047) (lf 7584211047)) (node (lf 3522875) (lf 945837291111645204) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155653) (lf 3473729) (lf 7231970434992514236436) (lf 155653)) (node (lf 1269911) (lf 981897981551394894) (lf 8707908146763358076998) (lf 1269911)) (node (lf 13893197963) (lf 9150449847353957941294) (lf 13893197963) (lf 13893197963)) (node (lf 7449927727) (lf 122608700588100) (lf 7449927727) (lf 7449927727))) (node (node (lf 5033271307) (lf 3506539) (lf 108857825738788) (lf 5033271307)) (node (lf 129204361715851) (lf 7896071233846752313360) (lf 129204361715851) (lf 129204361715851)) (node (lf 12544308434414017740820) (lf 1008919572671791182) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577880247) (lf 14966227036) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422773267) (lf 878287699444989976) (lf 891806192492920874) (lf 3422773267)) (node (lf 135801968418983) (lf 119857237147676) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843423) (lf 846753702135431180) (lf 1843423) (lf 1843423)) (node (lf 1007735) (lf 129749620293640) (lf 1007735) (lf 1007735))) (node (node (lf 972865490711134356) (lf 14362894422) (lf 7785381944) (lf 972865490711134356)) (node (lf 1564847) (lf 131953610063926) (lf 1564847) (lf 1564847)) (node (lf 16040911047) (lf 129757338239012) (lf 16040911047) (lf 16040911047)) (node (lf 3457297) (lf 801717707270930444) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1204363) (lf 3539273) (lf 891794097865015316) (lf 1204363)) (node (lf 6509830169) (lf 1080981571400237142) (lf 1062964968028864594) (lf 6509830169)) (node (lf 61028197556295) (lf 9150512902146787754038) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657395039200723048) (lf 122608834805830) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9887580933094851559428) (lf 3309941) (lf 1062977062656868388) (lf 9887580933094851559428)) (node (lf 11745419407) (lf 9150287705672744402968) (lf 11745419407) (lf 11745419407)) (node (lf 8191327264458147414166) (lf 9298167939321234718810) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872528070710259417144) (lf 1062926485121237000) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 15944596496389) (lf 981891931351760920) (lf 8707746006181656166450) (lf 15944596496389)) (node (lf 33539064487979) (lf 837755298235498524) (lf 33539064487979) (lf 33539064487979)) (node (lf 942181) (lf 1062954524816015372) (lf 942181) (lf 942181)) (node (lf 2023615) (lf 1044942872669356040) (lf 2023615) (lf 2023615))) (node (node (lf 14698111123) (lf 107214061240366) (lf 8560199080687033729084) (lf 14698111123)) (node (lf 1614019) (lf 119859653066816) (lf 1614019) (lf 1614019)) (node (lf 16712016103) (lf 105014769418282) (lf 16712016103) (lf 16712016103)) (node (lf 3490077) (lf 972885281047347212) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3391829) (lf 1062930883705405460) (lf 4630814725)) (node (lf 319523) (lf 7600743184681767469072) (lf 319523) (lf 319523)) (node (lf 1843345) (lf 9298086860234290741312) (lf 1843345) (lf 1843345)) (node (lf 7718199347) (lf 1062960569982378058) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154239499) (lf 3539325) (lf 8560172046994641551398) (lf 3154239499)) (node (lf 1466419) (lf 783709902878392344) (lf 1466419) (lf 1466419)) (node (lf 51133398278171) (lf 91265840758792) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599027) (lf 108856349065224) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537312389) (lf 107212853379100) (lf 945859281344233528) (lf 10537312389)) (node (lf 138001260109995) (lf 9150512887853136592924) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925315) (lf 1004413777510744084) (lf 1925315) (lf 1925315)) (node (lf 17249050865) (lf 14496268296) (lf 17249050865) (lf 17249050865))) (node (node (lf 85837127537679366701088780) (lf 963877534855512118) (lf 972888583340376132) (lf 85837127537679366701088780)) (node (lf 47834057990151) (lf 123159127523406) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846266603) (lf 118760075051058) (lf 16846266603) (lf 16846266603)) (node (lf 3260711) (lf 1062968268711362572) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13356032135) (lf 3342685) (lf 909830483788398628) (lf 13356032135)) (node (lf 10847144912192639614982) (lf 113259361976336) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1089990970954113218) (lf 981897974504865864) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13724918087124272316500) (lf 14497079388) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 18143082815497) (lf 13087408144) (lf 882798990016839722) (lf 18143082815497)) (node (lf 12617924756) (lf 8855364980474223640600) (lf 12617924756) (lf 12617924756)) (node (lf 68725987057755) (lf 127556167467016) (lf 68725987057755) (lf 68725987057755)) (node (lf 68726792364093) (lf 118758664650760) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12282159239) (lf 12483584058) (lf 1062958370958917688) (lf 12282159239)) (node (lf 12685107357) (lf 105564793733166) (lf 12685107357) (lf 12685107357)) (node (lf 15906709733) (lf 105015977410596) (lf 15906709733) (lf 15906709733)) (node (lf 3285391) (lf 666609716838957068) (lf 3285391) (lf 3285391))) (node (node (lf 846763051944411276) (lf 105564055699520) (lf 8707908145663846449220) (lf 846763051944411276)) (node (lf 57729259970569) (lf 138553095848026) (lf 57729259970569) (lf 57729259970569)) (node (lf 1639378441600868452) (lf 909832140706365500) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3326259) (lf 81371645378580) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 155659) (lf 3178821) (lf 846758101591228436) (lf 155659)) (node (lf 1237135) (lf 1135020368882270286) (lf 945866980207509578) (lf 1237135)) (node (lf 8634058124478159274122) (lf 8265069182209072152622) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 1062957277017636932) (lf 16040943823) (lf 16040943823))) (node (node (lf 9597722763) (lf 3342701) (lf 118760812396580) (lf 9597722763)) (node (lf 1053944578863022218) (lf 79170474934288) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12617996332616565440534) (lf 8265105228598277226574) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9150697582724241866934) (lf 127551134302271) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10403094675) (lf 878297595049787416) (lf 8707773023381373927466) (lf 10403094675)) (node (lf 1107989974220161174) (lf 138548935098396) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1843297) (lf 891789698409218060) (lf 1843297) (lf 1843297)) (node (lf 115457138689183988937637950) (lf 909830483788398600) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269787) (lf 15033172035) (lf 7748515319844572790844) (lf 1269787)) (node (lf 96718788228421268288241696) (lf 12482838586) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15503777959) (lf 860280998456541222) (lf 15503777959) (lf 15503777959)) (node (lf 3277077) (lf 945832893065134092) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3260747) (lf 945837291782946836) (lf 1597587)) (node (lf 10805813401) (lf 1080983768276009050) (lf 1062964968565866578) (lf 10805813401)) (node (lf 13893198023) (lf 9150593966940080570422) (lf 13893198023) (lf 13893198023)) (node (lf 16175194345) (lf 1062972120894373958) (lf 16175194345) (lf 16175194345))) (node (node (lf 1206980094170578948) (lf 3424633) (lf 7305676356389798494246) (lf 1206980094170578948)) (node (lf 131403384971431) (lf 105563317338136) (lf 131403384971431) (lf 131403384971431)) (node (lf 136904298930391) (lf 9298276037806919712880) (lf 136904298930391) (lf 136904298930391)) (node (lf 140754200477928) (lf 882786895388639240) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10182728842672787832836) (lf 1135014318682636312) (lf 8707755013380910923826) (lf 10182728842672787832836)) (node (lf 67624059232299) (lf 7896071240443822080028) (lf 67624059232299) (lf 67624059232299)) (node (lf 876579) (lf 105013292859412) (lf 876579) (lf 876579)) (node (lf 2105473) (lf 945864778902454280) (lf 2105473) (lf 2105473))) (node (node (lf 8043618171440365453450) (lf 981891932828155950) (lf 118759873216572) (lf 8043618171440365453450)) (node (lf 1613893) (lf 138551351017536) (lf 1613893) (lf 1613893)) (node (lf 1117024664621465828) (lf 891817740988891178) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3473695) (lf 882782500563746828) (lf 3473695) (lf 3473695)))) (node (node (node (lf 107762072780933) (lf 3424599) (lf 93464662720548) (lf 107762072780933)) (node (lf 1400995) (lf 9150269686876188377104) (lf 1400995) (lf 1400995)) (node (lf 50033618231379) (lf 1116998268757901376) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315699) (lf 122609103437898) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956875) (lf 3441023) (lf 891803991859052582) (lf 9731956875)) (node (lf 11289920813158002606098) (lf 7084369463003828371480) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 104575551798932480008470554) (lf 105015977410568) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846315739) (lf 6174310408) (lf 16846315739) (lf 16846315739))) (node (node (lf 1677910023) (lf 1008895937198424092) (lf 103361878130744) (lf 1677910023)) (node (lf 9224227824150620029098) (lf 1080949679992766492) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8929278100447367282850) (lf 122605479362580) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018081) (lf 127550328897544) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127663781805736230924) (lf 1080971125167358006) (lf 972892981386952772) (lf 85837127663781805736230924)) (node (lf 98531217821732469624815622) (lf 14362001492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943787) (lf 97864320016434) (lf 16040943787) (lf 16040943787)) (node (lf 3195179) (lf 76973599326220) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13745036271621) (lf 3440993) (lf 1044938474622779428) (lf 13745036271621)) (node (lf 12282290311) (lf 123154966773776) (lf 12282290311) (lf 12282290311)) (node (lf 8929206034056095482002) (lf 123151745450056) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147507) (lf 127558315868264) (lf 8121147507) (lf 8121147507))) (node (node (lf 1224996691971768328) (lf 878304191582781456) (lf 1044928579018096682) (lf 1224996691971768328)) (node (lf 31339772796951) (lf 1080947480969510936) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725718605853) (lf 12818743304) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672121417788) (lf 891810587452260360) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1253401) (lf 12886237248) (lf 1062960569982206008) (lf 1253401)) (node (lf 16980123837) (lf 117659421818926) (lf 16980123837) (lf 16980123837)) (node (lf 1892455) (lf 108864469516324) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 846753699786424332) (lf 3350935) (lf 3350935))) (node (node (lf 270351) (lf 1080969474624847936) (lf 909835984165224518) (lf 270351)) (node (lf 1477237857281687560) (lf 136355548954736) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 139104396091621) (lf 891820484734795844) (lf 139104396091621) (lf 139104396091621)) (node (lf 3522871) (lf 7453250299084138692628) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 882786896999645204) (lf 1138821)) (node (lf 8191210140627507527822) (lf 123156241842260) (lf 118760812740682) (lf 8191210140627507527822)) (node (lf 15906463941) (lf 864791188845625398) (lf 15906463941) (lf 15906463941)) (node (lf 16040714415) (lf 107759924928580) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476787339) (lf 3441009) (lf 115456506216484) (lf 11476787339)) (node (lf 61026049810471) (lf 1134986279256752144) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804250415315) (lf 1080983764853276756) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440295481) (lf 76968229961736) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14161207443) (lf 878307490654584856) (lf 1044928579018391594) (lf 14161207443)) (node (lf 66524816023607) (lf 9297942725255005323292) (lf 66524816023607) (lf 66524816023607)) (node (lf 12987084341976450695200) (lf 945860934504169484) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105567) (lf 1044938474622779400) (lf 2105567) (lf 2105567))) (node (node (lf 3959644179) (lf 16107044931) (lf 8707746011679214305340) (lf 3959644179)) (node (lf 17248559293) (lf 123157785346106) (lf 17248559293) (lf 17248559293)) (node (lf 66527500755017) (lf 909832139229970470) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424537) (lf 1062926485121597452) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409359877) (lf 3440975) (lf 1044953870738718740) (lf 1409359877)) (node (lf 10805780625) (lf 1117015865977405536) (lf 1062977069904658536) (lf 10805780625)) (node (lf 13893165199) (lf 981890277923422272) (lf 13893165199) (lf 13893165199)) (node (lf 17248952557) (lf 118760812568650) (lf 17248952557) (lf 17248952557))) (node (node (lf 10537279629) (lf 3187075) (lf 801732000922091558) (lf 10537279629)) (node (lf 1974447) (lf 117657945423896) (lf 1974447) (lf 1974447)) (node (lf 136354476007638) (lf 122609103093823) (lf 136354476007638) (lf 136354476007638)) (node (lf 140754200363224) (lf 81370034634760) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 10182981046450943836164) (lf 13087506460) (lf 945853786067976242) (lf 10182981046450943836164)) (node (lf 94905178124558541550665754) (lf 9298023790048298139676) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990885) (lf 1004400583371014164) (lf 1990885) (lf 1990885)) (node (lf 8658067521) (lf 108859436351496) (lf 8658067521) (lf 8658067521))) (node (node (lf 51129237069837) (lf 878304194132918326) (lf 1044938475428446268) (lf 51129237069837)) (node (lf 11953940559313576148996) (lf 14630469704) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315742763) (lf 105014769713194) (lf 7315742763) (lf 7315742763)) (node (lf 3195173) (lf 8707754992490189996044) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 3359067) (lf 107756703383588) (lf 2617319431)) (node (lf 1315106069256880132) (lf 702640712344371216) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 63227623530515) (lf 8265123235300205346880) (lf 63227623530515) (lf 63227623530515)) (node (lf 66528306159701) (lf 115455097012306) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 11745222795) (lf 1597475) (lf 118758396821542) (lf 11745222795)) (node (lf 16308953267) (lf 7600923333064909127704) (lf 16308953267) (lf 16308953267)) (node (lf 120410684874907) (lf 111063492804616) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846119099) (lf 846767993437601800) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838659603) (lf 1135014318951071772) (lf 107758314094648) (lf 5838659603)) (node (lf 1548349) (lf 9150566931048665137180) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 1062972117538930708) (lf 7047258181) (lf 7047258181)) (node (lf 9482761497348356702400) (lf 127551134302216) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 88521223348365) (lf 107214866645050) (lf 945863681672626244) (lf 88521223348365)) (node (lf 1035945575865442498) (lf 16643981396) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9224444023324234301610) (lf 107764957872184) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326251) (lf 846758097832935444) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9739988966106397196292) (lf 3539297) (lf 945863679390810148) (lf 9739988966106397196292)) (node (lf 1900710) (lf 7084369458605781860368) (lf 1900710) (lf 1900710)) (node (lf 64327135158341) (lf 1008923970718318664) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986896951) (lf 14496464991) (lf 7986896951) (lf 7986896951))) (node (node (lf 1187981) (lf 927848735286345744) (lf 882798991627550762) (lf 1187981)) (node (lf 30239992635415) (lf 95667980976156) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718556701) (lf 105012755988492) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609606910140) (lf 97864319909896) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 31338296188937) (lf 1335368) (lf 1062964968028782648) (lf 31338296188937)) (node (lf 1564735) (lf 138550143057966) (lf 1564735) (lf 1564735)) (node (lf 7449927751) (lf 115461539381284) (lf 7449927751) (lf 7449927751)) (node (lf 3326217) (lf 1044912086343516172) (lf 3326217) (lf 3326217))) (node (node (lf 188431) (lf 117660831105096) (lf 945864781184254022) (lf 188431)) (node (lf 50033081278475) (lf 819750794525327406) (lf 50033081278475) (lf 50033081278475)) (node (lf 1135039063399416036) (lf 945863686705791044) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3391803) (lf 846758097833099284) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 7748524305053594992660) (lf 1138823)) (node (lf 4362346525) (lf 138551552344148) (lf 1044946172009840714) (lf 4362346525)) (node (lf 1941645) (lf 8265006136212335362102) (lf 1941645) (lf 1941645)) (node (lf 70926084186217) (lf 1004413780866187334) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7453250302387237781643) (lf 3539313) (lf 14496464932) (lf 7453250302387237781643)) (node (lf 11142328850567594819598) (lf 85772107743256) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804116164807) (lf 1135030259721961556) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926621024313) (lf 891789696731021320) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1220629) (lf 927848735823216664) (lf 97864319959090) (lf 1220629)) (node (lf 1405189058732695606) (lf 7600878299267658596380) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 15101272225) (lf 76972190040076) (lf 15101272225) (lf 15101272225)) (node (lf 2056415) (lf 909834881834975240) (lf 2056415) (lf 2056415))) (node (node (lf 10537361547) (lf 16912769148) (lf 891816086486958140) (lf 10537361547)) (node (lf 565315) (lf 12885491776) (lf 565315) (lf 565315)) (node (lf 66528037642313) (lf 122606687322150) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244315) (lf 8560136003903971360780) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483134469) (lf 3162451) (lf 1062930883168403476) (lf 2483134469)) (node (lf 15100813457) (lf 5756068777307456864272) (lf 127551134302300) (lf 15100813457)) (node (lf 1695889) (lf 1135012667535720512) (lf 1695889) (lf 1695889)) (node (lf 1990771) (lf 122609103241290) (lf 1990771) (lf 1990771))) (node (node (lf 1140973579) (lf 3416479) (lf 7305757421183091310630) (lf 1140973579)) (node (lf 1974465) (lf 136349643374616) (lf 1974465) (lf 1974465)) (node (lf 1117015867454570648) (lf 122605478772744) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8389615707) (lf 91262015537160) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537312403) (lf 864780749122306076) (lf 8707908135768241799218) (lf 10537312403)) (node (lf 138001394393267) (lf 1134992876326420508) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990887) (lf 891817739512496148) (lf 1990887) (lf 1990887)) (node (lf 8657969249) (lf 118761349333000) (lf 8657969249) (lf 8657969249))) (node (node (lf 51129237020685) (lf 107214598111286) (lf 891820484533469252) (lf 51129237020685)) (node (lf 125357547602052) (lf 16912449608) (lf 125357547602052) (lf 125357547602052)) (node (lf 8255266859) (lf 1062972119015325738) (lf 8255266859) (lf 8255266859)) (node (lf 3326245) (lf 8707809035685718540300) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208351879) (lf 3539291) (lf 127550328602660) (lf 11208351879)) (node (lf 30239724199943) (lf 100065222246416) (lf 30239724199943) (lf 30239724199943)) (node (lf 102158438020456222141603906) (lf 9150593972437638709312) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528306045013) (lf 1062972121699680338) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 13892968591) (lf 878285499884830736) (lf 7453286339975785627690) (lf 13892968591)) (node (lf 12685041813) (lf 927825091357114392) (lf 12685041813) (lf 12685041813)) (node (lf 1126021967331868826) (lf 122609640030216) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 68727732019293) (lf 91267250044936) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12282175639) (lf 13087653934) (lf 945864778902454328) (lf 12282175639)) (node (lf 68723839311901) (lf 9298239962830412316700) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693605) (lf 105014769303588) (lf 7315693605) (lf 7315693605)) (node (lf 3219847) (lf 6936642381429482881036) (lf 3219847) (lf 3219847))) (node (node (lf 6936696433977169445004) (lf 1080971125435793466) (lf 118760410087492) (lf 6936696433977169445004)) (node (lf 8486466157489704943750) (lf 136353804124246) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314408036) (lf 14967046200) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506479) (lf 118757188206612) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9740205143287027277828) (lf 3342691) (lf 1062957271447273508) (lf 9740205143287027277828)) (node (lf 10994736874783047434250) (lf 9150404794865009737744) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51132995510293) (lf 1117015860944044104) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 129749620613212) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422724115) (lf 1008913528579162128) (lf 7453376411968333201450) (lf 3422724115)) (node (lf 93694038668630720082395158) (lf 10469572636) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 794719) (lf 765688908842614796) (lf 794719) (lf 794719)) (node (lf 140754468831420) (lf 115454224302088) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 119307280507029) (lf 13826023502) (lf 129756868476984) (lf 119307280507029)) (node (lf 516143) (lf 113261912113206) (lf 516143) (lf 516143)) (node (lf 16040927463) (lf 14966030372) (lf 16040927463) (lf 16040927463)) (node (lf 3293453) (lf 7453250294686092181516) (lf 3293453) (lf 3293453))) (node (node (lf 1319063) (lf 131954482479176) (lf 118760544305222) (lf 1319063)) (node (lf 12175328519691862294538) (lf 864786790799114286) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211023) (lf 118760409915460) (lf 7584211023) (lf 7584211023)) (node (lf 3350935) (lf 81370034929684) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3506497) (lf 7453331363877431509012) (lf 90119)) (node (lf 1269903) (lf 1008919579315667022) (lf 1044943972986585158) (lf 1269903)) (node (lf 15772377291) (lf 9298023799943902789678) (lf 15772377291) (lf 15772377291)) (node (lf 7449731119) (lf 1044942878508122180) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885902347) (lf 3178861) (lf 1044943972181000228) (lf 2885902347)) (node (lf 837765199679471754) (lf 8265006115321614434320) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12544308438262509764628) (lf 1080977167783460942) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577781975) (lf 1062977062656868415) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570256915) (lf 10939990040) (lf 7748542331546732412970) (lf 5570256915)) (node (lf 135801968320663) (lf 123155772080156) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827035) (lf 882810539720867852) (lf 1827035) (lf 1827035)) (node (lf 1007727) (lf 7785086984) (lf 1007727) (lf 1007727))) (node (node (lf 118757524684948) (lf 14631067738) (lf 1062977062656868408) (lf 118757524684948)) (node (lf 1581121) (lf 136351656640566) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 12818743332) (lf 16040911015) (lf 16040911015)) (node (lf 3490065) (lf 846753699786588172) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335435) (lf 3162443) (lf 8560199058696801173524) (lf 1335435)) (node (lf 4362346513) (lf 1135024766928781398) (lf 115456506298450) (lf 4362346513)) (node (lf 43435743043599) (lf 1008906378532257846) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657395039200706664) (lf 1044943978019749958) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9887580933094851559428) (lf 3342709) (lf 127551134302244) (lf 9887580933094851559428)) (node (lf 16040452263) (lf 95667712540696) (lf 16040452263) (lf 16040452263)) (node (lf 9076798002144061571222) (lf 9298276025712291807322) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872528070710125199416) (lf 76973598670856) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 46731190542357) (lf 1008913529116033048) (lf 882803391284674610) (lf 46731190542357)) (node (lf 33539064487963) (lf 864776895194464284) (lf 33539064487963) (lf 33539064487963)) (node (lf 876647) (lf 1062926485121916940) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 1062957271447273480) (lf 1958111) (lf 1958111))) (node (node (lf 12550627467) (lf 927848737299611694) (lf 972892980850081852) (lf 12550627467)) (node (lf 1630403) (lf 123158187999296) (lf 1630403) (lf 1630403)) (node (lf 16175145189) (lf 882810541734133802) (lf 16175145189) (lf 16175145189)) (node (lf 3522845) (lf 882782498953134092) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 118758396182564) (lf 10000375941)) (node (lf 352291) (lf 684626313834856464) (lf 352291) (lf 352291)) (node (lf 1974417) (lf 981890277923520576) (lf 1974417) (lf 1974417)) (node (lf 16577880275) (lf 1062972121162809418) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301723147) (lf 3359103) (lf 8707745999584586399782) (lf 5301723147)) (node (lf 32439284424723) (lf 7600842268271616311320) (lf 32439284424723) (lf 32439284424723)) (node (lf 67626206978123) (lf 105014769303560) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599019) (lf 111055640756232) (lf 16980599019) (lf 16980599019))) (node (node (lf 702645114753925252) (lf 963877533110681628) (lf 118759872757816) (lf 702645114753925252)) (node (lf 138001260109979) (lf 963856087936303132) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925283) (lf 1004418175557320724) (lf 1925283) (lf 1925283)) (node (lf 17249050849) (lf 127557845188616) (lf 17249050849) (lf 17249050849))) (node (node (lf 85837127663781805736280084) (lf 981891933365026870) (lf 909834883042984004) (lf 85837127663781805736280084)) (node (lf 98531217821735768226848834) (lf 131955220676686) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906726091) (lf 105015306584114) (lf 15906726091) (lf 15906726091)) (node (lf 3309863) (lf 118756651991052) (lf 3309863) (lf 3309863)))) (node (node (node (lf 891803995751956615) (lf 3318163) (lf 945859281344233508) (lf 891803995751956615)) (node (lf 12282355879) (lf 9664364560) (lf 12282355879) (lf 12282355879)) (node (lf 981902380672499858) (lf 1008919572671742024) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13724936101522781798484) (lf 14496292956) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1224988445433233416) (lf 878297594512916496) (lf 891806189405798442) (lf 1224988445433233416)) (node (lf 1540244) (lf 9150512885654113337368) (lf 1540244) (lf 1540244)) (node (lf 53332555816989) (lf 129755190755336) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419804) (lf 93464662720520) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429642887) (lf 12482797626) (lf 108859436351544) (lf 14429642887)) (node (lf 16980091067) (lf 11677532206) (lf 16980091067) (lf 16980091067)) (node (lf 15638241477) (lf 107764957872164) (lf 15638241477) (lf 15638241477)) (node (lf 3293443) (lf 8707529812508821061644) (lf 3293443) (lf 3293443))) (node (node (lf 846764701413179532) (lf 107215269298240) (lf 1044942873474957380) (lf 846764701413179532)) (node (lf 1477237857281687620) (lf 131956428636256) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 139104396091627) (lf 1004418178241675324) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359031) (lf 7231871355800711905300) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 286739) (lf 3195205) (lf 7305793440084505690132) (lf 286739)) (node (lf 1564823) (lf 117660831105108) (lf 118760812544074) (lf 1564823)) (node (lf 1663173) (lf 9298086850338686091310) (lf 1663173) (lf 1663173)) (node (lf 16040943791) (lf 1062957271447494724) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403029131) (lf 3285391) (lf 111056849027108) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 981863889644453904) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12618104422856248672278) (lf 1008923970718318676) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2039929) (lf 127551134302303) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 878301993096364056) (lf 909820591002435626) (lf 12013707411)) (node (lf 1107989974220062870) (lf 6715398554930970476572) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 70925010313249) (lf 909832137485139980) (lf 70925010313249) (lf 70925010313249)) (node (lf 2105595) (lf 945859281344233480) (lf 2105595) (lf 2105595))) (node (node (lf 1946378259) (lf 15033983072) (lf 972885284268572732) (lf 1946378259)) (node (lf 11806492703664705601568) (lf 113262180548666) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1908841) (lf 882796790993641510) (lf 1908841) (lf 1908841)) (node (lf 3293461) (lf 118756651499532) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7158066364012550996100) (lf 3293515) (lf 8560235087493820203028) (lf 7158066364012550996100)) (node (lf 10805813393) (lf 1080983770423492698) (lf 127557845188700) (lf 10805813393)) (node (lf 16040714443) (lf 8043645209526441345082) (lf 16040714443) (lf 16040714443)) (node (lf 1974511) (lf 108859436556358) (lf 1974511) (lf 1974511))) (node (node (lf 1206980094371930116) (lf 3449251) (lf 7453250308979743342630) (lf 1206980094371930116)) (node (lf 8781505959233624260750) (lf 10201137176) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709622509721) (lf 122605479125012) (lf 123709622509721) (lf 123709622509721)) (node (lf 140754200477912) (lf 891794094777597960) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 83418980732527781374738436) (lf 10469269532) (lf 891810590539431986) (lf 83418980732527781374738436)) (node (lf 32439015923739) (lf 8043645193033766928412) (lf 32439015923739) (lf 32439015923739)) (node (lf 106994141370981130044981282) (lf 1004393986301149204) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067577) (lf 118760543928328) (lf 8658067577) (lf 8658067577))) (node (node (lf 1286173) (lf 1008913530592428078) (lf 1044938474623041596) (lf 1286173)) (node (lf 55531042054213) (lf 13825065032) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925227) (lf 909832139498405930) (lf 1925227) (lf 1925227)) (node (lf 3490079) (lf 972886380558991372) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3473751) (lf 118759201587236) (lf 1105927)) (node (lf 1466531) (lf 85771570872336) (lf 1466531) (lf 1466531)) (node (lf 47834460741651) (lf 1135012667535818816) (lf 47834460741651) (lf 47834460741651)) (node (lf 16309182643) (lf 118761350226002) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956871) (lf 3473791) (lf 8707755006783841157158) (lf 9731956871)) (node (lf 11289920815357025861650) (lf 7600878297068635340824) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 104576584825608357357961242) (lf 107764957872136) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315707) (lf 127550328438792) (lf 16846315707) (lf 16846315707))) (node (node (lf 3691192343) (lf 1008913529384468508) (lf 891820483057057848) (lf 3691192343)) (node (lf 9224227824150620029082) (lf 1134992876326518812) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 1044940126843371540) (lf 1876069) (lf 1876069)) (node (lf 17249018049) (lf 129749620588552) (lf 17249018049) (lf 17249018049))) (node (node (lf 86322065875085) (lf 1135014320695902262) (lf 945863680062013508) (lf 86322065875085)) (node (lf 98531217821735768159698950) (lf 14630469716) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250187) (lf 105015306780722) (lf 16846250187) (lf 16846250187)) (node (lf 3244331) (lf 8707908114877520871436) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40133315338245) (lf 3473761) (lf 1062952873400696868) (lf 40133315338245)) (node (lf 15503646887) (lf 131951059927056) (lf 15503646887) (lf 15503646887)) (node (lf 51132995625029) (lf 131948912214088) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147495) (lf 129756868477023) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731956877) (lf 864780748316999696) (lf 7305793452179133595690) (lf 9731956877)) (node (lf 65424767508531) (lf 8855401009271242670104) (lf 65424767508531) (lf 65424767508531)) (node (lf 68725987057749) (lf 7785406472) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067180221) (lf 118759201587208) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 13745439023113) (lf 12885450816) (lf 111058459639864) (lf 13745439023113)) (node (lf 139101174472861) (lf 123156980039726) (lf 139101174472861) (lf 139101174472861)) (node (lf 7986815079) (lf 111063492804644) (lf 7986815079) (lf 7986815079)) (node (lf 3178761) (lf 882782497342259212) (lf 3178761) (lf 3178761))) (node (node (lf 778273) (lf 113260637044808) (lf 972892981521170502) (lf 778273)) (node (lf 1477237857281671176) (lf 138554572243056) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16175177957) (lf 909834889686761540) (lf 16175177957) (lf 16175177957)) (node (lf 3211577) (lf 972870987932844052) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 8560172037099036901396) (lf 1204357)) (node (lf 1318945) (lf 123158389325908) (lf 1044946171204436042) (lf 1318945)) (node (lf 15906463885) (lf 7600923349557583544374) (lf 15906463885) (lf 15906463885)) (node (lf 8855513644349823500462) (lf 122608700784708) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476885643) (lf 3457393) (lf 14496268324) (lf 11476885643)) (node (lf 11142112669538808283150) (lf 8265123208911926280208) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 119311441748119) (lf 1117012562409111636) (lf 119311441748119) (lf 119311441748119)) (node (lf 70926621122665) (lf 76969572139016) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12013756563) (lf 89620398800920) (lf 93466273742890) (lf 12013756563)) (node (lf 66524279136281) (lf 6863008536317934354460) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450695200) (lf 945832893937762316) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105535) (lf 1062952873400696840) (lf 2105535) (lf 2105535))) (node (node (lf 6107389979) (lf 16107724912) (lf 882808888842813500) (lf 6107389979)) (node (lf 17248559265) (lf 131953878499386) (lf 17248559265) (lf 17248559265)) (node (lf 66528037642341) (lf 1004413778718703654) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473689) (lf 76973599031308) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2483101701) (lf 3457359) (lf 1062968269248233492) (lf 2483101701)) (node (lf 12953329817) (lf 1135030264486920288) (lf 127557845287016) (lf 12953329817)) (node (lf 8781650092016033906830) (lf 1008911876090298432) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974509) (lf 122610043666506) (lf 1974509) (lf 1974509))) (node (node (lf 10537246853) (lf 3219847) (lf 882796790993584166) (lf 10537246853)) (node (lf 12953444497) (lf 119856968712216) (lf 12953444497) (lf 12953444497)) (node (lf 123159866687640) (lf 122609640030271) (lf 123159866687640) (lf 123159866687640)) (node (lf 2056315) (lf 1044916484389896200) (lf 2056315) (lf 2056315))) (node (node (lf 10182981046451145187332) (lf 878297595318222876) (lf 118759201931314) (lf 10182981046451145187332)) (node (lf 94905178124558541550600218) (lf 85767544700956) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876163) (lf 882810540257738772) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 118760812396552) (lf 8658034801) (lf 8658034801))) (node (node (lf 18143888187405) (lf 864791194952532022) (lf 7453376426261984362564) (lf 18143888187405)) (node (lf 97926681115941660810297348) (lf 15033172040) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449960523) (lf 122606955757610) (lf 7449960523) (lf 7449960523)) (node (lf 3227941) (lf 891789699818504204) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764803079) (lf 3391835) (lf 108856349229092) (lf 4764803079)) (node (lf 1315106069256880132) (lf 8264843985735028801552) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 50033618214931) (lf 8855419045659984740416) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727329415253) (lf 122609640112210) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 13892706443) (lf 107214597963811) (lf 1062940779310055462) (lf 13892706443)) (node (lf 12550824083) (lf 7896071238244798824472) (lf 12550824083) (lf 12550824083)) (node (lf 138003407855771) (lf 111057050353672) (lf 138003407855771) (lf 138003407855771)) (node (lf 9298289549712696230074) (lf 882796790993436680) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838921751) (lf 11677319203) (lf 1044942872669356088) (lf 5838921751)) (node (lf 35738222026781) (lf 9298140883638609985564) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258149) (lf 105013293514772) (lf 7047258149) (lf 7047258149)) (node (lf 3162371) (lf 129750157590536) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638229) (lf 963877535123947578) (lf 118760409890884) (lf 103914654638229)) (node (lf 963883583311200390) (lf 16912449620) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1941613) (lf 107758515421240) (lf 1941613) (lf 1941613)) (node (lf 3359023) (lf 882786895388770324) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9740205138888510980100) (lf 3162467) (lf 118760409694244) (lf 9740205138888510980100)) (node (lf 1400875) (lf 7600878292670588829712) (lf 1400875) (lf 1400875)) (node (lf 46734814781461) (lf 1008926169741606984) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798647) (lf 14967046260) (lf 7986798647) (lf 7986798647))) (node (node (lf 1319057) (lf 107212048072720) (lf 8560172049193664806954) (lf 1319057)) (node (lf 65424633258023) (lf 100066027552796) (lf 65424633258023) (lf 65424633258023)) (node (lf 12839492374438441861204) (lf 76972189581324) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 140754468946108) (lf 107756703383560) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 10330320810210796666888) (lf 589891) (lf 115456506216504) (lf 10330320810210796666888)) (node (lf 532543) (lf 102266795671606) (lf 532543) (lf 532543)) (node (lf 7449927719) (lf 14497079332) (lf 7449927719) (lf 7449927719)) (node (lf 3178765) (lf 972868788372684812) (lf 3178765) (lf 3178765))) (node (node (lf 778255) (lf 119859854393416) (lf 118760544108614) (lf 778255)) (node (lf 12175328519692063694914) (lf 819750795330633774) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1957999) (lf 945863680263340100) (lf 1957999) (lf 1957999)) (node (lf 3473723) (lf 882786895388934164) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204359) (lf 3375433) (lf 891794096254402580) (lf 1204359)) (node (lf 6509830173) (lf 981902379597906006) (lf 118761349414994) (lf 6509830173)) (node (lf 15906414733) (lf 9298023804341949300790) (lf 15906414733) (lf 15906414733)) (node (lf 13577380161132323242088) (lf 1004418178912763974) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1155085) (lf 3178869) (lf 127550328897572) (lf 1155085)) (node (lf 11745452199) (lf 6715317487938654404632) (lf 11745452199) (lf 11745452199)) (node (lf 118211661586583) (lf 1135039055815114836) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872528070710259515496) (lf 118756651139080) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 15944596496403) (lf 107212584943640) (lf 7305793456577180106802) (lf 15944596496403)) (node (lf 1405189058262908952) (lf 819740899725983772) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1153045214564909216) (lf 122604942491660) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2056383) (lf 945863679390810120) (lf 2056383) (lf 2056383))) (node (node (lf 12550643867) (lf 16913031292) (lf 8560181066288524214332) (lf 12550643867)) (node (lf 581699) (lf 113262583201856) (lf 581699) (lf 581699)) (node (lf 13282160193960349040712) (lf 1062954526560845862) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3375389) (lf 8707709956493916209164) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630618117) (lf 3227987) (lf 81371645837332) (lf 4630618117)) (node (lf 15101075617) (lf 83572547584016) (lf 129750157590620) (lf 15101075617)) (node (lf 16175079631) (lf 927847081992372288) (lf 16175079631) (lf 16175079631)) (node (lf 7852679251) (lf 1044946177043005514) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140973575) (lf 3441021) (lf 7305793449980110340134) (lf 1140973575)) (node (lf 1974417) (lf 138548666662936) (lf 1974417) (lf 1974417)) (node (lf 136354476007576) (lf 12818087944) (lf 136354476007576) (lf 136354476007576)) (node (lf 8389615675) (lf 3758391304) (lf 8389615675) (lf 8389615675))) (node (node (lf 86321931657349) (lf 107212853280796) (lf 1044932977870307378) (lf 86321931657349)) (node (lf 103916399583387) (lf 927827290783072284) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892547) (lf 1004411578487455764) (lf 1892547) (lf 1892547)) (node (lf 8657969217) (lf 115454895603720) (lf 8657969217) (lf 8657969217))) (node (node (lf 51131384569877) (lf 927841589735833654) (lf 8560181070686570725444) (lf 51131384569877)) (node (lf 1630279) (lf 13825114190) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 882810542271004722) (lf 7181262891) (lf 7181262891)) (node (lf 3162407) (lf 945832895347048460) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355835527) (lf 3178845) (lf 129749620293668) (lf 13355835527)) (node (lf 56628540203047) (lf 102264245534736) (lf 56628540203047) (lf 56628540203047)) (node (lf 102158438002440724053245970) (lf 9298167925027583557696) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676557187077582389332) (lf 115461539659858) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 7600842263877932630150) (lf 878287698908119056) (lf 7748434245155675324458) (lf 7600842263877932630150)) (node (lf 12617924756) (lf 83568521445400) (lf 12617924756) (lf 12617924756)) (node (lf 1126021967331803290) (lf 12818546696) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68727329366109) (lf 882798990016725000) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429659287) (lf 12215148598) (lf 118760543928376) (lf 14429659287)) (node (lf 12953559227) (lf 9298275991627431346204) (lf 12953559227) (lf 12953559227)) (node (lf 7852564549) (lf 122606955348004) (lf 7852564549) (lf 7852564549)) (node (lf 3227907) (lf 7231790286609372577804) (lf 3227907) (lf 3227907))) (node (node (lf 720662262378037388) (lf 1135014320964337722) (lf 1044942872669552708) (lf 720662262378037388)) (node (lf 57729259987013) (lf 138552827412566) (lf 57729259987013) (lf 57729259987013)) (node (lf 1639371844329750628) (lf 129755190755384) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3522863) (lf 81370034765844) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1138699) (lf 3178857) (lf 107759924707364) (lf 1138699)) (node (lf 10994736881380117200906) (lf 864770298124697616) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327672045589) (lf 1135030259721961544) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130775) (lf 7785381951) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570207763) (lf 1080953530431176720) (lf 972886382572257322) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 113260167282716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778331) (lf 860285394758287372) (lf 778331) (lf 778331)) (node (lf 1056891) (lf 14495973384) (lf 1056891) (lf 1056891))) (node (node (lf 119307817394325) (lf 688195) (lf 14496464952) (lf 119307817394325)) (node (lf 1581247) (lf 12214501430) (lf 1581247) (lf 1581247)) (node (lf 16577798375) (lf 127556167467044) (lf 16577798375) (lf 16577798375)) (node (lf 3326221) (lf 972870987395973132) (lf 3326221) (lf 3326221))) (node (node (lf 1319055) (lf 138551552344136) (lf 1044943972181180486) (lf 1319055)) (node (lf 99740291233317385788735498) (lf 7600923345159537033262) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584210991) (lf 122610043617348) (lf 7584210991) (lf 7584210991)) (node (lf 3375425) (lf 1044916484390191124) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p35244 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c761d5931ca6070934981528b8a124a2a94bc383252d4dd60bc937390da1e564578794a6e31e7c0e3536f89de4d12428c87310a11fa645787e8a6d74dac332536d876e4dae40a88a4a6d30a8404a828aa6cf1e3c452458b8b16160c35653658bce17b42a6536380ca16341ee5361849e1b2c36282da81b3036406a802e876f0e741db535f87061a040ae830ca6bb13f43a08514a6b71d04278812726664b2c9a9535986ae4d529abc6c90ded11a61d58468a6ab13c49a25353843a0d5c9a8c191038d4d3e23c91cea69b120423c91d0a6971ce42809343089a215442b88c9117a21a4425851503d6123a9a4c73909e24ccc9a3c21f10ea071c3d3c80b0f4d4d16115932aa687065c361844d099d4d0611a8180a67f1b2c1a6451989fa146299ec5090a0a12d299dc38302ba0c2299cc21f09e24cde27e87390a2a1a7c99ac86d115b22bc456533389fa087c2788514a6630a7c144532fa07e478c23b9226a65b1c4438c86f288d3193c2345329a6522c2a234c11b08d14cae27e87410a2a4aa41c744cd83261134266532997560d5c5cc5327808e49fa1a7c381069d4c960fd820503011f562da80830a5e09f443e87fd0fa94c8e98c822d040a0782990c11108d54c7e16d802f0502069c1a8531d8a0e1424232531b8b16161c39542cd84920b3298cc22d03014c5e1d5811108d14c56365834ea6271d241cc5311875611a2987c57100ae168403c888391061dce4338772a61b0dfc11b836d073149ce31287d7a4e61f5a985c0c10539190e2bc864305ee14bc132876d10f94c26117836926090d461c08350a60f0e043658350a60b067c0f153038ba6026c14653018aaa168213dc247010609ea97fc6130c1e15321d9c39d07654bf6123808304fd47e68fc91d907c646ea8fcc3e507c247e27b1cf8f02e63d8a97dc3e50aaa0eda97cc7310dd54bde01f92f2830707ec1028182a5eb091c045827ea5e7156c1dc481590ce2052978c1fb040a0622977c0ff008211e4946928502651e3e433878e8f231ff43c852ed9e7e3d4423a8f22a5d74bac23f84731e854bae79f84791ea14ba629d853d0dad4b9e1bf8753047e0e6243cc501106620dc46488990f02213c07481eb09211f3e3a486f88f0b08a439e84fd0bfe0df4060832310d221bc46488990f521f5c4638785112e4b9414e80e901d6188c31282770ae6015404180330b6a154413f87d30f9e219c454876710f21f0c008852f04ca054c33a81f90e1a063435b8350a5cb17fc1be80c105354b8e45d88bd11254b8639a838c8a2f13f439e8516a5bf156437085e2a5bb15742da82470106096413e87cb0f654b6e96087430e554b66045827c8fc322d43f0418b831615842ae91e8831741f42ac907e830f061c0fe818aa5af046c23642ff86f60bfa96ac761101d4a961bb92a4a5a700e41da52d18a12058c017819b04294b3e46487d6a59b13f428b81c5259721ac3d0c8bd0f414b2611b92c782be0622962c625258749cc41952c18d8e1b142a652bf8b96185a95ec1f301d14ad636486f8a55b17fc31252a9900e21c64398870a54b08ac1c8529982ba08dc0c441e78d86065c19a41e583ca07ec0f352958a5e4ab42f142578aae095a444d2490ee301dc3b4c7b50ec322dc3b846b58ec21eec3b488150d6a45ec2b39153073a4164022917f0a9e4a541dc47618d6a45ec2b3929922a51ad677f9059257a153c35a856922fa49243db876111124ad48b4917f255249ea35aceff22a60f9482c8243257a4ad48b483a10a9e4a941da46b18d6a1c4435852bd806e416295dc7450de54ad695a92b9881e454a95bd29f0f6d4ad61d6858f082215aa959c84911921e4a958c75910194abe29792ad910e22d443b52ab8dbe11fc33342538486094a12cc243007a0962954c6df22f14a9e2d985dea5334a6482c52a5902a1da43dd8256a54716d42ef52a190224a7e4548888a533011494c529d902a1da494dc7bb24911d963b288a30ccd4a662a79248a52f1a2c0b4830ca52b11ec8bc4827904e22d44065293904e22d43d94255807e091c2b18254a523157c021848107714a3e23c80ff02694a362b08258a5171a2c0b484a6a513087c0fc85150f5223244345287826a4a163dc878d911e1e32941c827116a1dda940c6a511631e6443988b0a4ff024405c527d8b5a179635486ab0e5517862f285230bc149ee2d985e2a4f3024414f828aa4ef043408582148dfb142c30a84368df71bec38786fc8f9305740c0476d8eda1f2240ec867103949d63868625118e49ce4648890903322d441347598eb22062938c5b50b66412a3e5c8b50f9549be36f85e2a4db057c10a48818b6a16cc87848418eca21023aec75d11011f8e3b287e290371d7440d526b905622a441f43bd874a0ef2934c5e324cf209c45a8886a4cb1cc431247c1916e1f02417c769105d1f363e088b70f991efe45a87bea4c722a43e7526181da497e437925d91321e120b1c16302ce00ba92dc16502c200ba92cc15b02b200ba92bc0c101d549563f988c911710e3e1bb838e8557092c1558286a4a707f410281e2a4a31c5438983a7075210da927c1ff040e078a926c47b08de45da925c3df07ca3cba924c24304a9491e38b870f033e0d3a922c05d00c208527acd245248e00cc01b8f58a48f4914754803d1d25491601a803b00823a52921c22b0719) (ReplayFast.packedGroup 6 0x503e1ad940ea86f053c0bd54358342078aa19d25d0f5550c6419942f9122188aa16c2290a3150ae38894298e321be2a13c77f1119509639a835927b51a0e341872aa847181c21446498c921caaa10c6070535507e1189304a83b1684a0dc75d0f69506601f80aca82f1b4c1a853cb86ba4f2a33bc21b25560d6c33b5415818203a2a09c73326f550461ae93eaa81f1afc19b540d8b920a22936c50924d9502e39a838f0dda50264518800a80f04fc09c802ea80b21342485403895e4b1aa00c07301d51de63ae8778a7234e4431153ff845201cc9fec51926e605ea9fdc5ff27b31cfc9ec53f98f2a1e0a9fbc7bd102d4fd692f8518a7e74b3c3c053f1841a06029f7c2390a3d4fb6065842aa7d70874279932aa7d31b5427053e7824e05e29f2c3c127c719e49f0c157092119de35f819106f213cc399821f09fa21a443587f30f42228c19b8335038e072437686eb24f2020c2da864101fa177c44387cb0fc214bc13e82cd0cee18143d853df82ba0c329cfc5fd273d4f76061842b07c618929edc38f275a03a29ecd3b12726188a9ebc1ab09bd1e9e3d388c4a7ab065c3618336a7a7057418753d18802136a9e7c28b06a54f360a8817aa7971cd41c753c98342137a9e3c5fd08514f162c683daa7871af426853c18802137a9dfc55d277b4de49ddd2b70bc54ee6202809ca76f4b3c14d53b588024ece0d586d509bd189e09381c68c43189c3818620a76308749d7c73f071d4eb63c38806a75708ac3a0838f2753201c9d3c8710a314e963a0838ea74721c43ee53a1803a0a329cfc0c308514e7692e80eaa737225c31253998d92137a9cbc5fd272b0f042155393901222729c8d3850a314e3e3cc8806a71b0f0431292c308554e2e0c986bd271311342675387a6f64e16438889aa5a74b4c075538390661e029c0c60705394dfe07592d30c494df64208812a6971af42675343841a0622998d37b0dda4c7e451886aa61f145c985d25f01d54bee05a81dea5e71ec443452ef8ece1eb2930d2610a2d4b860fc887aa5b303a431192d38f122272966c0c301d54aae39984f326f54a363fd8874a51309dc19b52798dd61564376478587021e12937c24f263d1f5612387d4a48713f494448d38ce24d2a321c2450c8523461f1930e919f087c9664889806e2222266c4ff0999145639c8514919b156495548cb8ab249ba464c4ff2685231e01c92fa917b092c99848bb86fa4c2a45bc37725c122d612192ee915f0e7497948a9873a4b4a44cc5bf25b121ce020928c84af090c12b4867849a49e2128c24304a10e461bb839085370df414d427f848e09fa13ec24704f90ffe1d083fe90b7089c92b43c7873e0f1a1e6c39f07990c061bd830084cb09141324263848a098a130c24504c10a761be829c852f0df414b43fb87420fea181c37b06050bf61bd82fc86670de4199429986fa0a62167c249059d0b2e12482ca90170ddc921438d86ee0e321c5c37707150ed61ce83b487730e741dc445f8746117a1e4c39f07910f2e1cf83ca879f0e7c1e7445d87461172268c4ff09a110a62818428899713fc26547a990161ea2404c80b10111fee40587fa8fdb202c3f647df90161f7a3cdc80b0f351e26405878883f321cc0fc47a590e61e9241cc8731071208e439885a8f0f21cc3c347fd90e6208a3ccc8730f3100463fe80108f7b1ff43de477f8ffa1dfa3bac7fd0ee91f963fe87e48ecf219c3b3477d90ce1df244bc899112d20de44c88368fb722643ed4847915e211a426c8af109920864578820914722f445d4857917a215a422c8bd10891fd645e87f48f6323243d8476b91921daa42ac8c910a9212646488489067232441947f391921fca3f3c8c90fcd223e44788a290c7223c43147f1911e1fc20ccc8a9033121864548860905722a4415477b91521dea3f7c8b70fdd14be45a852e8eaf22d43ab483d916a20f2386c8cf0e192216469870c90fb232c386487b91a21c3243bc8cd0e191ec6463870c8b8322142e0452f90ee14ba3d7c87d0a5d1eb643d852e83f31ebc0fc47ab8f5a07e23d4c7b103f11e763d581f88ed71ea40fc41998f3a0662008c76b00211d9e3b380108ec71d8c008475f8ebe00423adc75b00211d5e3ab8010866b0de419a433786f20cda267c4ff099d122e280848a891f1404247448d8a021232248c501092110ae281842a87f30e841fc43fd87420ff21fbc3a107ed11861d18460a6f713f428a451189fa1442289c4fd0a254da61269368a6bb08ac9ae533f87024cfa989c37f26254c561c09314a61302d4984532187564c8228bc2290a2d4a963a092a4a5eb16fc97a52d78c9e4b5a948c39d25214de62ae825883cf0de40f353778ace0ef2157c385055d10de2858436850f0934143428b849a0a2a144c24d0511136628384d8881b0ea4206430b87060c2a187c383061d0c461c1831088cb0eac232435387020d4a1a6c38106990d2e1c0834a84e3092c138428d849a0a32155c095055511b61d5846c88cf0eac23343db874e0f6a255c509095512a628484a8894f1424253430987060c22186c38306190b6e12782da851f093414743dd874e0f721ecc3a707b10f561d383d487af0e9c1eb446b875611aa251c5090945129628484a487330dfc1cc451f8a0a147a270c50709c1137628384dc89b7141c26d44df8a0e137a9b1c3a726c5)) (q (ReplayFast.packedGroup 6 0x55aa713d41d1a423a243b78ce5006e4924a0e87bb102a35fc20c8e069b7302141fd4d7f8ede00dc7134d21a83a34843b78ce5006e15746bf8db91c7e0214abd87b30f761edc40c877d253e0ff405685e309da39e2713ce27076955ee3b7855d24e700dc9244db9a83a35fc3b78d210aba339401b95471b72492404187b30f761edc3e5877d253e09f405485df0bc617fc3989273117535fe2da85b31b72551c71f476f9afe1dbc65f803319e935fe3b7957b1afd53c6a7880390066341aa78cccf007e32e23b7c76f29e235fe20d8d66983715c42cf476faafe33d46c094f11ace50746bf8cf91b3635b4ac18d5d0b6a103c6b782090e3e137c6bc8083048e15442b8838306fe32fc6b1805707c656143b7877710fe221caab95030b4249ec18c831709da306aac2c39f0eb214bc3ab83cd0c7a116407c848908da35d2ac1d56d19f1560666780571bd555fea7884191acd55c666783e31bd553c6a0e8d7f0aaa33e46cd8cd3076a203c3ae88170eea0e0c1bf8d6d197e358c02b857129e2555cab883191829389ea0e8cf91b360f941f08e26aafb0c4c52e53f7a4924fdc1da557b808a00e465f557981fa03fc6b0951f1ae955de04180851b4e551c6f7557580720edc96a8076aae718c42d655718072205c40787750eba01e418b9300aadf0c5c18c8b78aadb0e041c183851ab70a246ad8286aad755ac2ab85551acd55ae70385631afd55a63f4879caacf05b4190556587ca4c02ab1c2e72abe0b82ab0c1090ead557e1c083832abb043c16d555b916205e2aacd4df0fae22eaaabc05700f1555602081732995554eaa59248aaa3015c0b9807899a70f7c1f28cd2aa9f0244147554d810602a2aa5c3e30f7620544545549806e1ecc12b554787020e14aa2c5d301360a3aaa1c8172a831ef412b553f90a221eaa7cc03704ad5396a7288cca83b09cc67c53a78b7e0fea735d3a70fd534f66858d3d037a38826d0c557283a095a520ca41062a290a6cfc7670f75366e1c183851b2b163403282709b23376c739869b1cd53636020817329f1356e29d801d04e133e66d08d911b36356ca9f8cf9007a55043d987bb0f6e20643be929f0832103c6cf8d950aba363493d949b810a526c05655419ab654fc67c8da11b224de420c8d9eaa7f368420d8d90aa7b03d41614da19b3654f423d8da0aa7b356ca9dc0450ac64a7694e83b8aa731ef492455378bbe2234a9ac7bd04a55106a2081c6aa670214a98c7bb0efa02b2a97c141097d54b604585bf07f954ae04280acaa5320541dc552786b62e2aa92c7eb0f3205e25f9c7b9111e1982561cbf3062e2b0aa91c7dd0f0e03aaa90c37115f5547e1c083832a3b046c32782daaa371bcc1b9551980964ddaa80d29f0bc536362da95011b19545e1289515a9fa02a2a89d3790f6e4a7c2ae85deaa230e141bf950f8c720b0aa86c8910c49542e1c0838529f554265d58313170d541e1c0838528194d9e09993670cc95416a1380acaa07020c056550187020e142d785b3051e026c6ca54ff8b6a4bf2a7ec77b0f6d53ee0488286a9f304cc9428256a9ef0f8c2b88057079953d6020813329e74a1492454e18ace083c10094e0a9e30f7c2b89300a9df0e141bf82c2a9db124c98b54eb892653a62c083daa9cf492433294e5911e1ee2a71c6410cc953861de804b0301537e2ff8622a9bb0de435f87b0a9b71f9c3ff54d98e7e4f6e11393da8c93193432454d78d7e1bb2a6ac04104a1534e11c815f0a3e1c4425454d18ce21a7aa11c0cb284551de11480c328ee1462a67c0b5045e078aa66c0c3109e212441b886908561c0ca1654cb80f21da63b492488767015401c807925aa0ecaa64c22502f21e544368518a98f06ac36a84dca8db1ccca3654c58e9a1abaa61c74d29794eb69d68390a9830644a5fc6bf066952f6119851ea9771d04a16543f845250faa5cc67902ae0c02a5bc1510ce2123aa5ac2c505c952ce92d802f05a60c32a58c5fd0c451e8e44b87a2a7fb0c5c9fe54af862e053c3398300a95b52ac5f284e7161952ae27284f3160952a60b484aaa94f1af499854a5844a05eaa51c6710d4152860a7815117014ff60a793fca93f046408a8214a93b064419b53fd8e7208949fe549b89da0ff2a4cc19f06ca0772a4bc381033e0852a4ac19f06a1101e0d0840709bd50de0399436a92708c4989549184ce0abaa47c19d2773035c9dc548d8b5a09d2a45c7f51001522604894878b920a2a9d2c22b274952161199304a85f1ec4a175483a4be03a2a40d43301d14fd611493f501d551fe02a8264a8fb01cc0bd547b8ba20a32955c21f2555517ea2f81c6a8f305841845477885251d641b886ea8e7226c311547182d212a2a37c15f095151b69bd931fa63e1baa998c733266151ae1d583a909b551a620494678352137aa02d405106951963d4883aa8c7055c33c92e0a7074e0c07554618f4e0722a2fc7a50ff151763fa87d8a8b7096c45d54598f2a1e72a2bc04701715156162830ca8a7081c26f545184fe0154a27c7670fa551363ae880ea897026c14554498f2a200c1c854478b120f6a9e0c6c927814f5e14582870ba64f5aa22c84d10d9071609381c4a887215c43544cb889a132aa20c7a5100d50fe06180e8a87b4fdc1db543b8956128c0af84be8ec705340a582cd0fc61d8aa07c191281d50e60cd819d005d) (q (ReplayFast.packedGroup 6 0x32c44508105020203d41ba8383070a0dfc5fb8c1914f203041139480914333d407a808905d60e041c1838506fe361c32082cd0fc2227c3338bf714f2306460980c1044e50922eec76d102d116622c8d8708b2359c2ee8cf51142557c696804307020e0c16d80f92a3e35d423a863f19aa199494888170f2204cc6e08d629143547c6ba84750c7e150c6728d5d1142360445284171af235bc04585bf0986118493583fc914b547c6ba84750c7e0014abc8d2d05ba35944528813111e199c3718d78914b35d423a83b89143150c6728d5d0b6a547c6ba84750c7e229469682dd1aca1b8433388a1253e4b7a452d51f1aea11d431f8d4f114a199c36f8d7899ab353c452476f8f7e098a2eec4590bba157c6b345dd9b0e116622c85630ac2384a22cd51f08b2177469e80451b361dbc68a8cf101fe11dc68192490f761e3c099817319711dbe3b78cd49b87205c3de8cd3808a49223b7d51f19a611dc3b74d4f902a4a4266acd4f19aa35441c2837f2a160b0c69886190b6a54da6cdc5dd1b3603d46784d9b8112366c0708d3d008a547c92487bb0ee63484669847719b537061c1837f062e0c6460c4d9b81ea340a6bfc581199135062b295729a7b177422c8e071a6e544407080410112375492487bb0ee6333c690c05502e601d266ac38506fe18cc16145dd88b2547caaf863d0a860b7466a8e071a0e37d47098dd51bc633941d18da704a61ecc3dd87b90f6e1dcc447929f199e00dc6908de31c260e141bf82c30c3218cc2ee8e0c9a43022402a87bf07020e0c07080751a4234f4189831916ee0d643304d3d811209141c0838306fe2de45c5825f84be09e42974d2181120e141bf826106262d922eec6e10b6a177267cd539114d2b0618a8319158133961c083852a9d3356a8f8cd319aa11d423d8e5299ab334c72f846f1d01334e022929c999318e42d64bf58b1e095212bc2572a521eea3b7c47d1ca511662c7841f8112095612d827481131dbc20f8557199200dc669825504ae1eec40a8d7f0112341a12accd319922fd43b7841f0aae33e46cd8cd519ca551c22c8dc11b7e368caa5825488b3335467284112a8e334c3b78cc9006e107c2ab824319f2366ca8f82570f661eec3ac88151afe37acac095712aee38346fa8da7073e15c41e687670b6a1162672ccd30ede332401b841f0aae37bc1f2954311513356669876f199200dc5fa841f0aae33e46cd808519aa33946e095531b7d33961d08cd30ede332401b841f0aae090c67c8d9b2a3e095c3d987bb0eb220546bf8deb2b0255c47068df50ae20f343ab85b308b311642974cd5810a0e84669876f199200dc5fa841f0aae090c67c8d9b06ea175c12b87b30f761ed43ac8773102a1d746bf8dbf1bd632ccac095712a3e15c41e683cb2aae1d5c03b859f0b4237d40aa85fd084e0884083873703f251ca669c76f199200dc5fa841f0aae106420d840f19a6372c67f8dc31b8e16cc04292490f661eec3db88190efa4a7c71f4cd3881e106c20c876f199200dc20f824319f2366c1c08383070a547c12b87b30f7620643be8cd52abe0b6c07c8025003e09c429d828f19a633941d080850ece02b402b8d3c99cb1dbc20c841b081e547c6648037083e33e412b87b310320e041c18cd505b600941c2801f04e214ec1478cd32abe1eec3be8daf1c7234846a04cd58ede332401b841f19f2095c3db929f0f662064a8f840f083610641c08383070a14f431e854304e200741478cd319ca33546d78e391c9234962da88ca99cb39647218e7b1b7602142df8e7899ab1dbc3db929f0f761df43d98819199200dc20f8557048633e46cd83a10b6602141fe85e30a5e02b427685711c41334e6928d151a1e346c67d85b3011639e2664cce51992547c20f876f04ae1ecc40c8cd30836103c70c8e2719b632e466a8cdf1d13021473cc4c307f9389e2d98cd49c33334c20c8ce69a4306f4a814cc999922fd6690841b17e938062ef8d0baa7222325facbf51a4233943b7841f0aae33e46cd840f249238043d987bb0f6e342c70c8e2110321df494f8e269c7f0ff405684ed24f538065fa8ce50ede107c2ab92491c0238fc65c4e018ede339420f855724921ed43ae87bb0ee615c41f180570b3e186470080769c7f1edc94f87bb0efa1ecc40c8d21081e33943b7841f0aae337c66a8e27a4f616cca4d4e0181c253ba5face0119ca1dbc20f855719f2366c1c1838506fe38a42b88ce707c6015caa492490eb21eec3da83cb0ee61d7403b85a10b3e1cdc2fe955917ea2ff418a8dde9c031064690cd2119ca1dbc20f8557048633e46cd83751c0249243d987bb0f6a1d643b988150eba35fc6598deb1a0e5604ab8839f0ae2555cabb83cd00ee168411081510eae038c08281090f52214ca5b4e0199ca334e3b7841f0aae4924672876f083e155c67c8d9b0f7620546698cce9a4333946908ccf0113107c67c8d9b1bd615c4659809f0ede155c1ba83e300ae49243d987bb0eb220643b983cd0796555c03b822102a2030c20e84131c1a37bc70094810b66132404483fc9a4333943b7841f0aae49243b7841f0aae33e46cd87bb102a334e66983b499cb1dbc01b803d008a333c20d8cb8883f50746728d21083e389c7038d7f102e1ef4939876e9c4f106c690441f8ede5074ab5855d083e3a22690d41d1a423a24713941d0832) (ReplayFast.packedGroup 6 0xf7c02c83ca836b1414284850b191a139c5a041078a12142c2b985711a5e4d8c69f41039ab239b42a9931d1a8e18fc23881071a7e15c408141078a12142c1ea856d0207003c20c85b31aa9031e73480c70206552c99e8e770e3a1c542838e5108e2130c20c86f3193239c2081d33d1c6d031e7348e6d2a96325c1ce8555007e031c0818e331c9a11bc31f83b9101a041c29782431ae5041e284850b0ae615c46cb93631c39040e01f8e6d0aaa0e74aa5850909f6142c0428257196e398c083847b07ca231c081880d102e203c3ac87bf10321dd43bf875d07fa0fec26284c7036a387c9b18d990ae601543d78263076616842cf86730bfe053c34b95a0836b15c402b84250369095e01f846f1d12209c1dc4107aa963372063ce69192e39b4aa58527018e38cc73180850b6616dc2dd8e5d19ba552c282850b020e038431b8448836b0f342d080790d221a5ca9f94b6820f11ec081803f0aaa0ee440b877f098a0f94407875d196e13ec05381b52aca55d4348869700a64b82081c3e50aaa014436040c78a5639a464b803f1cda155427d846f0772203440b883d0efe095c65a8e4d19b20f940638461001a0024081810708ae180426285c10d83038caba45c1a8ca10a2262c03f0372039405344578a0e142c63240c787ca32d401f855508de0ee4407875d101a1efc3ac85270a1213ec28586c1098a031ca408e1d26c6365c02a87af04c60ecc2d095750b3e19cc2ff814f0d2e038c07292e0818f1b041f28cb5007e155423783b9101a205c296839d09f6569463a84571986031c04185c098eb14142848c749987142428584571986004470e805526c6365a2e0c09f0b81569630086c1007e155423783b91026223c29584e50cbe1a4434b87b110f621a4ad281ed0a31170630084210bae1702ad2c8390851568e3cd88849987115c1e2875684af39a464b846f007e39b4661855504ad376606193f4998739a464b846f1cda130c2838cc307ca31aa64bce6d1be6385c64b869b1bb1003e26183a11d1220b441788410f5a003c2304c979c2e552c6fc847109861c5439186ad0a0e325aad0c4c9098e4b82734ce69267b1c5439186ad267936766ce93631c49567e2e485f4a7231cf49c845c1885220e42e0559d898614142838bcf160a13c45f0559b8aae0962accc69f115a21da99ad3350d494dae9b583b88f3b21343ce5597904e22ba415c5b3107e2104415881307fa000c4574c998dbe326298ec5090a0e119c98e80172b2b14d41de559380960ef2736c7150a0a14243918e6d0d5a12d2236c54308d949a69348816969f14142838b4f1932139c64e55918a0e142cac7c09b0ba61032ac6c7bd26f1032600e80b8818f031c0648756ab1714242839546ab131424283850b07aa0f5c29d801d0819561e186830f05aa5616137854ca843032ca1055838be21122ac0c21f2aff55ac9bd557b8e7e17f41139573a7360e42ab8c73d0a2e55ae9c28624aaa71dec3af539ba7362012aa7c0e10891552e28485072a930444233554787564b5aa5ec74729794f1633881510e760c641c888030f2a2134456817b09220f8c352529b89ca2d22943c6d503560d42466c0652789105627e84ef0cb6145499a86a087bb0d9c98a43c380b6098a097c52b08c100c622583c325d604bc76983c301fe00c420a83dd1e75105609783c3082a06f47a847918b020f6220ac085025e00c420a852b015a1ddc40c83fd09863d4220ac12f082a3cec04283c301fe00c47a881bd098602b4230883d0eed10560978ed3078603fc01883dd882a3d5c7a881bd07b91e363be929a88bf0ce498143dda50e4de2097c419078600c40978ed10ac20f743dc924887bb11e431f80ff111e1e34420845f02661994244816d0d1e12ec7a4412f878611e431f8559025e39ec9bc87b9111e23347a2412f8ab20f0c018840f1d8e3b3404285b3037a1b7c26183fd08f218fc07f8831105a1e444478841025e197c22f816d0d1e122425d8eca8787012c75d8eb508e2106475c804b1d5218fc2b0824300260e8c2078eb11d6a02142d986df1196130c94a88870ada0e8c40c883d0a5e0ffc22e8423078612241ee8eaeaa7b1b2426c55398b920d9c1465529810a02a2a79c3a3020e02043ab54a9897e19fc25b549b853e0a2aa42c57300aa098aa39c08528e552062b883e300ae0f2aa39c5b307f550961f191faa83b1b2c37a47af8ae651fa3b6c76d0f5d4a762b883e30b4149ae3e092489cf304cc332845f02da39e2934c791026539ee31f80ff048622d4439816d0f661ee441e888f08be199473cc4890d1e12ea72fc68b2951392604285b324d20fea71fc369290938e601e80371d35389e92482650f831f043da4e218e760e3467286a09a97228422c8d4b1b7e34dc02080fd1c32384c2b0864124920b343f087b29c331164703cdbf01120bac6ea4d4b9a9622826e3d3cb0ed61ffa6a5d53b1a9611f423d8d569b8716d46e0d3bb2491352ea9d8d4b09023a026dac43b0585366e1c2837f0c7254f26a7c5631b8534f6a7981349a2b158c669431f85d60c7a678c47d1b69339640488b299ab223c44547e5859e1f943d74cb18e761a844598c1390120e425cdc73b072129e61ae8b9a914311646b38d6314f222825fbc5b50bc529e66c3847b1af12286450855f1b0d229626184609143358404482eb19ea)))) (q (q (ReplayFast.packedGroup 6 0x5a418855f982ae123aafbcbe9062e2e0a9a3d34726f557d61af95f385b60b8a9c5c59d271557c638987210d5957be39984ef26f55016a02842aabdb113424752b3a56605eaaf5c4f306ba202aaf4c14f078219e4248884f10a620dc3cd939703da05eaaf3c1512bbd579616883dcabc70b441ee820506211d860a78d6a8eb71d843ad55e189be13640d293109cd71ce473555df878219c42484e6b844a39aaaeec73d0a31576e0a78178abb31cf428855d78b3a5722925c1f5085539ae73594aea3f347e4925507387ca0f8c83955d58ae23682ae9c0450771574617182d706e5573e93b816aab9b131488c55cb8ce60c5c35255c98e7a4cf428c55c7a8b205e2ae2c6e50dc24612ae1c6db0f61229629c8537114957065b28319154d56fe0d581a308d556f623584a68ee300dca7c83e300ae1dc2addc169061d56e62158833103d56de25686b28edf1dbc3d947fd87de1ff444d55b59f9e3a941f18fb4a40b3d4c8f283e124090f0e2bd83c2ab6700f43c6954cab6300f43c68002a047408c1f19040ab5f3d248ed83e123f556b686383e1219d4a4e94983fc839b0ce417141cb839607a40e655ab83e2071aad4c4812a75569e19c8372aaa3023caa853358e724cd2ad2c1ab06a54a0633992811cb9568e1c68ce50d49492e7a3924b1e411d7e79a8f5507be3ca20ccc1990ebd5686031849907b5567680b8ceb20855626339814f25c155d639c9565844a1462064c0130191548682a95211d7d55663b987d2aaa3074c05c42638f9a098aa37c4af28dd422e76983e12115553e765907707c2420aa9fc2dd252d54de5dd8319173954861f09056a9a70c5455454c18e261c842d486aca7171cdc9c54301806a3b0a0f5c8ab11661f9c404830103d60e32a53c33f05195136111944ca9270f04248547184565132a32c3e307ca4702405d35d2552202aa26c7412752202aa1bc69b247150ce36192f2a82b009405c5335a66a1462a01c267061d02be13393d2815719cc3524003815e000c05553f7807201dc96ad2d511514f760cf834ea79701fc054538b8ce6187c3529363915a225299ec86f112e187a995c2ad0c2d4c3632080fd059d4bde2ee83b4a5af22ac35052a1812e0a2a930ca4f14be0d6c5394769806e1da273bc55d2a6d2076271881c882b1cbc20a4e7189ca529a734c5ff2ab1397611094369a6b15f469a4923843e248a657c229195d1b0623986c09ca300fc1dc4e478ab649ea71cc36d2a4138de11394149c6708a49954e2d89d64e2a266c4eb0999145627e851488b7158c22d4d0b82ca342a70fc0451c71387625794d29c230d6ca604dbd86d6524a6d9c21d279536c611994349b5708e4a014d99873a4bda463c39d118d2266123889890e7090c439480b8e82202a6cbc749261906d62aa81b49b1b020c6c5c5b504f9361634594709ae715f42bf872a9ad719cc17f4d5fa6f651d42154d55834213726a6d1f723de130c8f54d458a7e14dc2d644638d9a118a69fc06307ad34f610281fd03bd118e0d0846309b934d62e185650a9934ce2c283d89a5f017c10a4d0b84da0c3a675c47b090240ea66ed1c123861b7c8de47698ed201d266cc22302f1248e273937a92432484491854c998708741138223147932f622684eb205932de2fe80c3100e20143c38839112e4f740754cb58c1a1532657c0c12906145a64cc0c30bfa10aa64bc23f0ea6147a63ac09105193196389871b0de52d0636582d106ce0d3c102830895e708c41cc48a5a4b2060240ec8c92886144a3bac31506262bca360c0ff11491a5e1aa81dc8b83010469e412f898604bc74445bb903a1eea2dbc0352aa115b607a93268a5b155c6c680092aa9143e0209248898b0244145445b808a0ed222bc04527ed0f2e02483bc876708a493041b99c8e130c72e405980b210441d981b900b256446af8d7d0796103c6b543cb8796362a213c4ed09e6324a1e6d44d26010f2e1ce847b1a4a4a8497b43b39b0a06e602c8e6d076606e42ab83cb007a49243dd8815076a103c70843cbab1238b41f18cea878b015444441b9837239b42da803d0aae141428583c50bbe186492487bb0efa553caa643c5807a155c68541b980b256441d98e6d1a6656442078db71b7a00f42ab8dab03721eec40a83b908de552c6d941b9807a06e21d9c41100b1095e03f8155010a020c6d841b98aa249220dac3e5115105562e4828c820f08ac3a0839125524d72081d43301d5031e3ab845b0a5d016604f8e6d0a12080c10584fb0a16031c6a68d45195e077c6ac83a1010a154c0818d3b007e11ec1dc880d102e203c3df88190eea1dfc3ae810700b20ff429685b70b76055469f93631a5e32f402a83e5098a1d5c980807904ca054c348869b0d2e568c0bc41559ab2353469d847b0aa600fc1dc880d1032021404f82030416077c02c83fd0b7616dc29683f9020e1d641d083df084e06d40aa83cd00ae32f20aac3df08f6154c01f83b9101a0f140aa8756836b353404f82030416077cace415582aa041c23d8553007e0ee4407875d1026218c657850909f6141c6a383ab25ae34d408281b50ce24c020dac48f10a621343d488770372143c27c4059820e11ec2a9803f0772204c447880d0eb20e84657850909f6141c26184c71a8e0eac96b8d3504921904a7186910d2e14bc2db83f310f621440da848b091e) (ReplayFast.packedGroup 6 0x5c4e5128a2f089a286ab88d18f2d2e41a2b87c57d0c2d31266248b2b09ce311ab86c17b271e0e2ab85c4f7102321844085709a45611dc821538793ba0d5c4a9533f8e7a4e1c3114c138e7e088c609889ca6570b4499f45878b0e4caab83c5b30b6a43a2ad5c1272b555c1696e8ee4ae0716142198616ad735ae45d35393a7264eba751c47b07713a7674e83df1d45481e1f283e1240d4f1611193c4a7274e4cb5b53a781164e9ab80d6bb17515bfe5d08b0106ae2e427a1c47b08de3d0ab7ec23b06da4c4ab7dc05b25dd5be68498fdf08f2428aa1ecd150ac60114a1e50038abe429a7fdcff7200611d47fd56f785ce5b0c17056f58aae4902b79c55b0aaa4292b78c5570aba158c8f25177ade2120423b9176ade3456c23c9150addf5bbc7568eb308ea3aeab77d6ef090211dc7a156ef9e5211e478f56ed8c7e199ab75c0550ed15ba625f84b502be12aa567c315159d5b9e156966cadcb1c4c39086ae9fbb3f740b99058adc7404c0b99152adc349640c450cf80ae015486747278e4e3192b51c64f2d45545e0419516adbf010475656dd8aba4922b6dc5632b655b662ad818aaa8700e4aa181b4ada30c54083567fada22e72551caa32cfd5b5ea848aacadab1cf4ab5557f8e7a55fa9cdc73f27364ec2b69d47528455b4657e835717195b3e25a92f0ad9b06040c3815f0969305e18b8c16a9a75424a698abc954b0d9c1a84a9f953e2a92b46c22306325b22b3fd68d2cfd5b2ea4f8466ad775aec5844a9f86322a7a616d5dd0b3a55aa568c59d0c491dd63ba8c2d06322b42a9bd537155d5b2639f8390ad2f158c22b47e7ad2e0c643f3407180e205eab63d5d9270b4e1431056c5844605da615cc2b06262bc2b61c10f028d5afe1f08fb2ad27092c13a41c584320712393c2bf0566170c394871b0e4e1c4c21e96512c8e5a4c30b8d352d7d5b063a093a9a7524a92b5cd6b9160d5afe98d8274ad7b4e4c9d756bb86ae2e5ab5cc3571729561eb1e9586ab0b58f40b495bb2c2e5612b5bc73f0c455ad6557812717612a8eb468223043a2a8a552cb2306262a92946d2ab251a503a616c77518595a76390969c9abf032c6af56b387c23e92b58c205041a027492c56af8a6a0b6ab56c65b09de51b2b55c05b04c9189e27a8626ad5307f428f4a53844608645294c2f8d7a30ba597c4e5165d5a9e1158518ad4b228c37356a3823611aab31cf0707c2456aad1c14126312a2e08e82e294fb0b44b31834e949b19cc18a95a2948329345208319062e29d2526ca8b149a0c4c53e4d5f8e66357ab50c3d300cd5a7e1f091fcad3b10cca37569b83fa0c3ab4cc2d50ca12a7e5508315153d5a5e3f38315121d5a563cd889cad2715042a38616ad231cec1c642fd829e0bf2ad1c73b2b45033e06780669113015c444568f80ae0154865568d8456087c1128aa0ad17342ca595689a3ae3d141f091f6a35746ac8c783e51e215a1e27384f118d55a162c283d4847b08f428f4165819e0594033568380420074009826d24b6019a59acb3509ce3162841d0831d960f8c84c4ae195c20c6463e4c69863231a2b40d1f7245e0f8c7a2567f95b20864598567d8e521c6c39387131ae632d42998616acf7156c9fb56478a7e591ab3cd1e3247a0f7c90156778b3a3d34b3ad1ff07c2477ab39c08f011a0852b38c049017159be02f83d8a49719c41e0924b092159b62e6828aacd7025c10a5669a70a5762b33c4f11015339692c8ce5005d59960a0932287bb0b441ee9663840a0c327a3c69b1e8d59861f28e9eacbf00940a34d6b862e35aab2ec69b246526deb1e89b6acb700741ec543389fa50cc491555b89ce064c92153e78b9a0a226b5c72f0432049c4dcc65b2ab5245610c93e68fd7049c9a447e7922a0c5c4dc47999ad61fac3f388710f3222ac28a817908fe1a821f4c22100e60fa2b2cc97912ea15321f4c3c102a24fb441a8795104221340bb83e908ee1232b2bc3c10a3251d49f6565580420f62672c13b030122de10e835d116e3394b1a565381822da2b28c53d0a86185aad5c2192b560e32b27c12704460d7427a88b72b57200c40387950f4a56aaaadc14f0ce6556ab26c3ab074e397c4c252a1869a4a841a75645ac8a0c42b25c7f906691e9e27a87a6ac9312b46c256478a8a185ab22c20506a5590e1128414ac83170c2fa563f833e0d94168834eac7b092c127830aab5756ac0bc487d90ae21f2b1dc4f528bf38441ad819128bd32d62be85ac8c23184465a563985b20d3ab1bcb0906ba2fbab1ac72f0cb61a82b19c4f1024e144cb18d37302ed58be1898b88ac5b22c466c562b84d2019ab11c2672c4558a62ce80aaac4f0eac1d389851cbe258ab12c047028d588e16a830a8947129c251816707b158865ce831316f5587e1d583a709455426ab79508ac3b093c1d5864f0a9901460288076ac37241c485854cac3326644cd854c931f262c4c7854cac2f0b5418640ab862a02aab0ac2d527bd4dd6112812726ea4cca843d08707c241ea353c0c328091a8e35387010d45584e0d0846aac230d6435f960f8cb61baab06c0df0429582e10f8a52ac13025414555ff844a053caff5607819650160ab94048f4f1bac3d381c6a89b0c64a265405878219e4a025605844a357ab01c35d160d554eaa980acaab7556c35056018e721462affd3750a2557f61689296abf7)) (q (ReplayFast.packedGroup 6 0xe846ce803d0486141428592490f661eec3ab877d1b92016405480e11cd93676284850b00aa015c6ce4e6d8c72112222bc56308ae3896284850b07ca0f8473688c51c4933e62b08cf92dd95ede04897b583b65ece07a9456ab17159431985f49b9303fc07e8dc92b16395a8fed1fd08ea47ba291c0ff08f218fc23045218106098ebd985230a42098c13e57b3a4921dbc3d985270f9609f2a0dc55729f2506c94e476f8ede4922bd8c4f3043e51b2954c19925525b22bd7c4e911915eb60398176a62b0d8c98a57ab8e021bfc226848f099e215e42b884a918b16041ea41a583520692374c8c50dd15186a3086eaa8131baca049690916f0c5445b57a98b3a1a7a62dc237073123164628809071d30ae6158c5a834b069401757a78e861aba940c31725015e9610384e0af471b2427057a1824e58ea9f4c1ab27d1324e27f84fd19255e7e1b68398af3b1b34368854caf37158423886e32dd95e6600c802b028d597e00a965e990b140c27e8c849ccf11ec7335797837a20b4bcac86309f15e4e2e285c709b118ae315872aaf23140c27f808b0b7e0ffa42fd78910be5e2abc7c01f028d5e36a768e5aa77716d49dd57878a0613fcbc3578b89fe13f4bc5445d89fe140431f845c9b270f3c2bd82731b254df600f9310915f13fc28084750c7e4df4457578b8dbe13da9bed37d08b95e2628184ff0b660fdabc3c08507f15e160de84f8af070fe442fc81910bd5e063e5808704fe06543ab577f8c8a0b32bbec5b307f95dee258807aa88b5774a228490826f032c09b577987061a04395577580ca5dd2bbbc3710df55dce33f86aca48b49141385087a1de43dc1f18edea0e75dcc8399086aeeb16341ec57739d9e3b0c1ef8ec4aee31a1c254547b868251eaa73c56129cd5dbe32586470e5541d62389074aedb11d484952558e5e1afca0792550dd54e0635e84e90dcd4c7e98f85109bbb032c9c04ddb9bba376c10a47ad8e821eb2bb5c87128595da638486a4aecf15942d657658e7e1eb2bb1c67d0cf61532bb0c39103ea200c3ca947caebf089c18994491cb95d763a793a8a6cb1d2c9b2867b0d594eb611393aca6c74d8c568575ba2e245fc23a9152aeb31a04a625757844e030c39f85fd26fd5d5633886a4a50754a49419472a75b4eb407557538d0202baba8c1510ce21cec1c888030f2a21344568cd9296e11e4350547d844251f2ba7d38f2d915d363a486ac83331cf4a16408181020662ba5c7430de55d2639b942d10da21bc45688970d3e5d1e3848624a54b0c64952407d893e018c1ed407b8cfe12a2000c07d000201ea024c04926ed5d160a280b703c95d061ea96852e431624395569f81965362b31cd730b5958ae2b483bcabe74774b4f8f4aa2cf598c8b3522b8e9a12cc28f413f88de11ec9154139827e04e41c280d9042a0674a03499b84960aba381d303055d060e0c184af096657cc1c28703088608cc28284392e82266cba1813902fa04fc9c680d9042a0674b90962b005d5d0e69e95a2ae831c0c0a0837103c95cfe1139392830708cc3818141030557ceaf98443192e1114161573d80be0f5ab9dc5ff15a1060e0c181deabe71114af95739844e0e3ab9bc59d255957ce22195f305855c962ce85ff2e4a5342b9ac2270e7e5cce65b838eae6317fc14e87d715a1591e90e923d098648aaaf9c51b275153662ff86230fae0a72568c73715a152365dd8bdd280a2e1a09bc607284604dc14e53db89d21134913499b87520e942a285370bea1082381c4430466141405b80b3016a57cc25984af0e060dfc3a982b108720e641b0836f03b6074c4cd853f0a8a008c2a4964728d61b5c06f872b042a05743464ca18bfa1cdc2ce8625112a226c4268ca0933706049c6925890f30104924928502591c0e2828443016e02cc05a95f309660b0c0a08385095e027c11987032cca0d540e9821502b205740ad972910f24e3492c897111ca266c4b182270b3a29329c6c24b27b521e64cb899324b11c0e05d820701ba07841aa887914de2ea45e38703177121e643c8a6114c629c45348a650e7e16742fe938c90f353645d58ba3173a2e7c3388878a7b7150429c948ca72b2144650c83924951c0e061822727b603a4381873b0f0232844199394ae5b1cfc39d8bec90f30f0443c5709ae12479aaf9c4430466325caf9851eacab1504b2a55f38e2602d405980b702825cb40c281e1041a05640ae83652be64964126824b055e0b0aaf9c5492be521e643c9396ae5f17f49c9572d840a073c0c2572b81865362b94c97512f200bab93c5310a7617d2b92d3630c495c8e2fe86a6ae435a1446683d51a7e0f5c29d805f292e0a341574e278626389ab8fc5c50be94ea61b58af29b3f0db49734c2d8e6e30b23d6c22b275107a63ec92cf0fea1ffc19b81e9275d04de41c87dc826304dc002813088ab090c02a8d9f04a100461d183fb106220bc00884550f59560639e9580ae3b48dc1f191fcae371cf43998c60ae33317c2768c549a4300d469048d389c6234a2c3c5cd0b0d5bce2b196f2adb3175cb6c4aa58d962a92529c22114a5585e3429616ac471a14b114761862e1d829f6c60727d958563429614ae2f1b249e455bb8d1656ea203c6d1080d031e1d180c69cf711e473d47e584921f923b1c14f0ec55b56b6a95dc9a6710cc6995631844a58c2b8ac03d2a2d) (q (ReplayFast.packedGroup 6 0x5f5e15d8970af470ea41d597a2afab08a407457d3a90621eabddc5ab0d59520e4388510a88708a4a41937a894b057c2524e2d89e6087c3998e2d28864deabcdd79b2f762552be8c4b7295212aabe7c3a5075202d421057cd84524cfa252c3a7075612bc25257cb924a4fa448857c987520eac4e893e913ed5f1e4e48e5f14415f164758e5f11f15f0e0fd8398a6c71ce428848df91be23da70ec90111e2167447a85fd074e0eac51c83c111f2397c9b18e1d08914d8e47588f10b3a1cdc46e93632b9528e61d283a7075647fc8df846f23e5237e27884e311be583447d4a35af8628d439e8a38af871cdc39c8a32af830884ac457bf856225c2bddd7bb146d5ef649c8e5f128d5eee2738a30aa7b0ea41d5953ca8931afca2457b98bfa4e42bcdd79b09da13cc515579b929e13944a5577faefe13d42798a16aeff2514277894eac5b2514b16893eaeab0b44170522b847248aaba3c22901d65bee92e886f0331587e33f84ad2c3d535e1ad94d6ade71854b7954cd878253349f256f3874e0ea406e8436addb07fc157503b874e0eac81d83df23e211dc80f503ba44611dc81d56d7874e0ea43048436acd7487c8eb8475246558e62a485370a8a14fc4c7562d920a0e9446f80731d6658b479184771d6958b6239846f1d593ace1d283ab1d663cfc23e8f1eac1b0684a355607874a0e9c8ef8f232c030f8c8de55fba33a0f8478955cf874e0ea42fb85fd086e2802ac8d43f27e65082ab4c3a707520304061956893cf36f44f3557786b24d1237ec0dd0df955be116814103c1097e168825eaad7270c72f8a0eaad3280437e89a8aa6b0ad414554fd833604f40f054e18c9611920e6c1cd05cd534e1169496a787065c9e154a586b25ab2269c72b09a6395aa3ac22504562b6aa24c4f3043e4cc2a1bc743096e1acaa13c099081950762e185c50e554f860a7831729494ef6b39960ca56719e40a892b327c14e2e08d928aa70b5bc4b79907d0aa241ea9c1d0990d3642729b6d43724694d9e1c280d50132085295ac7492839499e9b68666a3fb057c33f84b1094d400e061939728ea06627fdd2b108b53a1611496009ce71a2cafd43cd87ca0f340da4e6d846e1f22732c58d252e09c22e9c42d2ee9026e04d85d30515395ebb7846a9c9f14cc6644e258a7a14d42d64de9885a0f626edc68127a53716933977c9b2313c40834d77829e55a43b04d4986ae4ec262dc317271507260c8835b03911e7e3a78c5a8b8336446e2951f1c9e39942e08de91aee39ccbcd85612a6a229a2e0c2091b223714a8f871f09ba399410087170a3e393c107821307061c941bf82dd1aee39cc6a48ddb0d5e1584020847101fe33e4a7a85c10db213b4279879f1945364604482010412083c1098ddb05d6389400487250e2e1abc1c1837f170e1554a708d909c7f11ec728479f86321e7a712ce731c4a11ec7324e3d8a8611aa712d53b1aed1a0e28486829c33192416d4e138c7e03fc9b34e0d86760b6a0f6c5631ca1039e07381ed01d9381e39b8803100a22b444b97470d4937ee1bd814f0f51196632c85db0dcd37d6102834e908b4dec243884510d537be36587471c7e0da46f5c41d0df1378e11380c327063262268d37b288613426eac7050669372636796389b7f4e1428b4da783da4edc4484d6783425c5c95a841703c534de14380952cd5341e2ff8ccf8e7a55ac0cc4cb3a2ee3fea60cd6a31cbd2dde111944882130424bbf499b8aae094a4b3c5a50b5215324b0d5cf042921de2a085390b591e7e18b8c190cb6307a330d6a305c115566e496d688ab155480140a5807a4924a7e80a4871347f48dd43758a7614cc2d642d3849a266a12fc68106190976169830883d31cec0a8962d2ea9065639a872f0639002612e8d67196602241ba8383070a0dfc12f8dbf0cc22d845bc80091a0e352ca85811d1b4e0c9419782931bc6076c7098af70ac2190410e825303861ecc3cf87e10ed6040416640099ace00f4128957706fe0e0c3308b79070a2d8412f8dbf04ba359c1c087b30f6e1efc40c929f08aa00240ca810102120e246d393032a0e0a246f78e0d0b5e1574a3993bd2efa177ca1083590d7a07a21c4cdf506fe0e0c3308b7912c20e145b0825f1b7e09746b38cb301120dd41988295052609e46ea8e130ac20994321857b1bd637ec2498b81091e214c42687a9071221da22acd67007a55dc1c1866112c21152330c25f1c0d115622a808884bf09746b38089048a0e041c1838506fe547422c8df5007a0e8c4b38d3705ba557c6ea8de30c7a150c70982890ac209446d387b30f72223c5bb866104be2d92330c359062a19825bbc38306fe2de41ab835915ee19840a0956f1551259e1c183812a3a37d41d18d6708b200f4abb808901fe115622a8cce84bb359c70c803d2aee02245bb838507022d8c12e837f1716259c122871707061c9412887b30eae37541758313062a36fc5558b992a3a1abc6fa8b910962113c5c94e199c322dde1c0838316ed38161898aba9b930e1ca694db78446089c5244d9d8c0e581a6bed4272a05347e12380830ead115e22b8d7c99c70914b7d44579a3e115c20d8e0488af115c6714d1f99c6347c01e82430a12141c6ce8e850ac2372471e95911b6e020c92487b30f7620542078e05073a38941db875708ea03e42338e569b933a142b08d1f010a) (ReplayFast.packedGroup 6 0x286c4e18e1d8e6e287e2ce9280940727f447889bd0e6e17f406197c093cf108c1bc8e1d0186088403989ab139a053c18b94591cb926ae1d283a707561674b3b8f2508de3d02487c4ff2fc624ac487891912831cdc2fe859d24e924961608445124a10e449bd7e3128223d40c194bd088612ec48e89f11416122439b859d2502601a492c3cd05825f8c1d283a7124a2804275844314163514b3b89f0924b10e4160490d84465b2246cc44d1405234639d83192b551146bf183a7075626aa1e6d7e3079a28bc39b8a1305820e9c1d58445087223ec6a289f7140a167451c83c1143e397c25289c7250224921e6c443058326241e69639130217c4bbb84e32fc6234c39c843b0d8613fc1bc83a707560b04bde8941128e397c49c96d12f7e24dc30397d285830b049ac97be85835f8c469843b0712234410f97e30e72065c36184ff06f22364160845091b35f8cc098875043e065c27f88d9134e600c0618dfb12192366bf1873906f20e9c1d580c12ab6052446c98070c0e50cc33584ab1b2e12e246cd81310ea087c39c819709fe0de43398dfb2866181c6cb891c88a323d447397c51b2e032c303958911b90f364cb898906f21b0c1e684ff146a5fc4bf197c70f622244228481d889a57e2228d7f115a227e21e6ca352fc6114440e843d079a17f42ff8a01134e234c27197bf2da2601a1e6ca352fc60e9c1d583cd11b226ae33886732ad5236636184ff06f21ec4a198869128a5a9c4f343cd946a1b0c27f837909c614441e68868903b1b0c27f83792fc623dc46984e32f8a19cc26887b110d24d8a268c5fd0bfe23d4b7988e688a3065c36184ff06f25f8c114819910d21144338881d09a111460cc886909fe5f8c1d383ab08a2283c72f89c30ce613463d885fd0bfe5f9c5004451833221a442a822909fe1b6427184d1099e1144b5b88d9300219cc3d885fd0bfe280cb7989aab0030664437889710d20e6cc0b87b10c4655c433785b30b2e4a52b5bc19910ea21a411483a707565adcc0b87b10cd612ac0a487a90182030cc0058178bfa17fcc00d8072de6600ab5bc19910d208a433987b10bee17f42ff96b72f7e0c5495456b7833221b4456887504520e9c1d489a7086e269405d96291bf625c4486cd97121923469ac8970890717f430389b087eb0e9c1d586710ce660021f9cfa71f7611d47e643cd8f6219ac1d383ab2dd20e22063c22b09c65b24b5b943f01863264a3b957101d615c41f983f50aa200cc1f180570b4223441e6887f02e6031c2414f4d874a0eac976960707ca0f8451c4f319e463cc41ef8f4cb02b26f403988ea81a70e9c1d480d2b0271ce44915373a6e61452c08c37906fa268ac07c0c301822504b798936ae4b1cdcb925805874e0eac3389804b01b26f42ce89cc92430ea41d587b129ba1af4bfa490f8a9214dc2a2853f074e0eac33886731242397c48756578c0e595abe3c3a7075619c433997c6b017140427f8a1eb01324740a88a0289870e9c1d58f3109863cb2bf7c0c301825fbabe5c3a907565f2a9a8c35b26a1601e1d383ab1382397c50157c5874e0eacbe25627843e4dec43a84fd12ba0df406092431bf60544b1357e1874e0eac0a8814f2fc1601633997e0b0070e9c1d589a11cbe26aabdec3a7075619c433997bcb003287c72f89c6ad4b5a9443557ff8e9a147abfec7410e6a28da069c0d3086d5fee39a93ac935f0ddc1be97bf135d5fe605d9568afef0f049f657f594564fa44ed57f38e7e1892bf8c5fd0bfe5fbe50396f3135d5f9eb7989a8a8835104b9c548b8bfe282a935c9d727d2287a8fbd48b1c2147ae105872aa38b1ef468a4f2f8d020c2a76dc19f06953806399955a9bff108c2244521807a1482415c03708c315747004389874a0e9c1d597ed2a9e118479791bb006e158c92487bb102a0e241dc446188c20ba41d283a72fda47e431c82731a8a20acad791c51dfe3b6c1758dff1ddd471617483a507c2454c86082eb224237fe016854905b61514ac5874326c235361b386f690570e941d397ed23f2553c121827307360ea41d5855d105600dc1f091c5239a43042d9857b2dba1ecc297863f23b920ae1d283a72fda47e4aa7855d048609cc1cd83a907563c8479e8f371db65f9c2d9857b2dba1ecc297863f1e95118623083a7074a5fb48fc863904e63514014854507520eac41595af1a9a0f848e291cd1bfe430445491d70f8e130c417952d21e60a2c14682a32b164fa436587432ef2271a6a6c3a72fda0e9423091f92a9e09cc7908edb2fce158c93588a8905711841d283a72fda47e4aa782731a9a3c8476d97e7105535361d2803707c24304415c8a90f7e1eccb6e4461874a0e9cbf691f92a9e09cc79791bb2196158cbf791fb074e0ea48f585b3074a46ec01c83ab23de47dc6a6846f10560ee440687bf103251fc1fe8529001a1182bf7c3a721960eac8f783a523760ea48f5841d23ee3ebc2378e51101a1efc40c947f0a4e3a226fac2d106160c2438c8df4a8532024a1457ed805a008c014801b2e515fae3a693eeafd327d4be4844d13e55f9e01c80451d954b5696a8078ad571c6438786ae915315ecb5545dd915217741e157e58282061aa14d73906aa5f8c4cf94290d595f8e2a285490a6e14fcb0c57e1939e397c51357dfa59a2832beec37b06fa2682bedc50d2fae1124becc2bd12e1))))) (q (q (q (ReplayFast.packedGroup 6 0x12944e7892d06f6053c18b8219024e571c061890e8653120c1fa8a372fc60e9c1d583290306110c72f892d088a28ec4e789030e6e287c4ff43f59302072c50184f5143a109436e8a030886260427a83f5124a072cbf183a70756252c5178329030617f472f97cb138e316cbe44425afc62494281872f0d7a260432d86dd09d239fc1fa93811172281c3f384250f6219cc4118a168dbb0fd44c097e30cb61cbc24189250a06072c1d383a90756276c4d797c727d228ac2749381240622e449084250fd50fd6241898103960ea41d58a0309d25fd4501898109d21b7427a97e30cb61cbc49285030396110c6a297c9143a0fd451785fd0b3a3a34acc4a1d87520eac9f4960d1275285ebf183a90756110c6a2980d2c8d284e1d483ab24d5281e1d392029407280c241963894072604bf1865b074a0e9c22191e31a8a59e4b4b90a290472604bf1865b074e0eac72f8a031302072c1d283a70756110c9138d452cf2208a501c3a70756397c4c097e30cb6120c0e583a913b628849f493db1455120e1d383ab0906397c28689f3896a0e224ebc36505160d2a4a0c58f04e9120e0e589692fc626044cf84ef26c621b445688710e72249428183a907564fa44b1837b0ce658d418a97bf12e2120c43d86bd1311120e15e8482924b2604bf189251282196c50689f3146d250649281cb2fc60ea41d5894113ae276c4d797c7146e10ec9f4872f146627e451597f10b3a13fc35e927493af25044eb89f3ade65f8c4d9843d0876240c51d89ff13cf167468349d7afc61ce44a096f31302072c1d483ab09de4d8c436886f115a225c4eb843b2f92279c9f483f52f5228ba4f3c1cb2fc62774b9b89a293af5f8c4c084ef26c621ac451886d115a1ce44a089250d7a1bac1aa8389130210ecbf183a707520eacb7484b50cd61c443908e5f0d3e58d421b980d062a07fc1cc8970928324944c081cb2fc60ea41d58a0d13a6281c39793e909fa13bc9b18a0510da21a443588710d7a2134456885511464e044a098070ce2113424781f126952506397837b0ce61a7c43d96350c360c54bec8a0a924b21f44c081cb2fc60ea41d584430872282c6a28a0d13a6167432d93e92c8e281243ec43913e11ade33986b6904727d422697c88fd70e941d483ab238e482c23a92188fcf0ea490c475b85162a92361c673062a1a821b4c19f06d255ba196c3a70756275c72f89b485831c6437b41cb83960cb41d383ab0652060c2218e5f088a0b0448f838d9e8227ca160c32d039611141d383ab0652397c0c1960d2fc60b041c6897108a31d4c9d4438d8d7e0e1c1ac87e7071a089c11188dc871b196c397838d2812200c27488ad07ea58d2196c32d0397072c49a432dac722604b0697e305821cbc35f8549064600b401485450cb613bc228832d2f7e0b6c147913b222e0c9498f46b7862e590a270c4832916269a228c6bf04565292196d7e305821cbc35f8379074e0eac72f980b065a114450b84e11402520c43d8607135255dcbdf44e1ade610f421d89a911ee286c0cc85ff25e50cb61d383ab1cbe602cbf182c10e5e1afc1bc83a90cb60cb451097c714565ebc2268823241a47d443d84252fe2281c21d8a32865b0e9c1d58e5f130a5f8c46989888653060c94042c18582267a0e5c54905820c8c1bc97e3005a00a42a28191039628743ad887d146e1ce410f937b10d221ac43a87a1101224944a097bf051e138416d83291516071a194c3a507560cb419490d921c611d486f44e183960b044a097bf136625c4bf1887d146e087c39c8379143a1d6c9bd886910ea202449286b707520eac3618a3109c2081c0fd92cf0fd60d54196839924a2508450647eb928225c40e582c12fc60de450e875b10fa28dc10f873926f621ac3d08191038e1fac08e8e6d12592506bf182c1039621f451b821f0e720de450e875b26f621a443a8809124a1adc1d483ab0d8628c4270886b0f424d6c9a9892d023a4c92492c21f0e7213f4c0283790f6224944d997bf06ae0e3a492c6070bfe283421d8a3a90fb5f8c16081cb128221f439b892492830ea41d586b70d861364518487d8582072c43e8439141921f616081cb10fa24962218a3a90fb0b040e5887d121f1114481487d8a065f8c16081cb300a0de42fe887b1072064410d80c325c25f8449684a5144e4e5c4ff475bb00a0e9c1d483ab09d613c45188a3728d6136421c8443040a1c6435b8a0d147612ac28185fd0e6e289c43d939513fd072e0d783792fc60e9c1d483ab0d7e1cbc0e5977f09da13d422284431426114447b8a1b28d6136421c8205040e1c6450095692b9e12ac281887b141e20e49cb89f2839726041ad97e30e5e1afc0c8865b24aa1bac46187a5074a0eac91391e308ee1e9c0e5821b007e545c85143cd8eb601e2160d53d06f25f8c16083cd09fe1b0c492844310fa11444f98941143521f616083cd124a5f8c1bc86c3088a279c221819709d6243c50186c309fe0de44fe89f50e6e17f4338887d1191280e16083cd088a279c22184eb1a8a3d32487c4eb1a8a06bc27f97e3005a0e9400d83a70756397c252890f028e049c501903b2029279e49282c12fc6110c6a289e72502060c4a28953127e251c2ce83c114714a0625d838893cf0b041bc83cd0d8624942218d45032e13fcbf183a70756397c252890f1406279c7a0d7e311ee) (ReplayFast.packedGroup 6 0xec62af838902da0e941d383ab2dde11d41d884b705ba3b647968ec925ce016c2bd8e2712e121f644f88a70f7e1ef46698ebd11523b1242ec3a702da072c19486810756397c1c481cb0d5a1d3425b485990b64fcc45d47ef8fde1ed241ac71b0ded208e1f291028fd7065c0c889f72c1a24fa3ccc0290046006c01688e500e65ca21b4c74f0e960b0a194c8e512ba0884063832912e2258c0a780230a7e09c4016854905b60da4039897886d3072c3a79811275225a4060893503220da4662810286d303041758ccb02050ca60639811062626d4c0a88eb13420da442d82998446072c3c0925d10de52ec4e4961f138a14040a8876b032e06444e3960d1271031e1d483ab27d20ca418987eb138e0a6447580c713421e644e48741302a50b43e6d25f10b51e6619483130fd6072cb0f89c5053260541d583a927d2271c06380230a7e09c41d283a7137a270c2268ed91e5a3c7c02d857b07620ebc7138ec8818f5bcc4e080c7056a2732063c8eb11ae072c347873f0bfa1e644e4942d10da21a44378875108e20cc92e88971012031c4e1479991d6072cb0f89c5302a378c1e089bc85330ca418987eb07560ea49f489c706460a6415989a10f320afc4e64799887a270411181cb0f9a2724b0f89c5137a05441e09397106a21343cc848c8f9b577443492cf10663774a1093ed284622a43e692f48fd70ca414c87eb03961a043a682d11e5e09cc35647eb83960b44797826704be081434083dd07560ea49f487eb146228ac411979b12960d749a247eb83961a041ee82d11e5e099c12f820502920eac1d493e9074e397cc0582230fd628dc4118447129d208e014854513ad1fae0e5868107ba5ff4b5381cb05a23cbc133825f040a21d440480290a8a0a2c1a5835527491f9e0c682050f56120c3ed84e184b60a72223c3770326371a14cc32904460c4c0e582992de61384061844713811386194831304460a6427082b311d51e6622689c28eb70d9411780b526091386194831304460a640e5844785a2099c797429983960da4340844707ba0a62223c0bb039600a42a283a70752030406189a704be0b443ad429986d202ec22382992dae0afc268c8e7019623d214cc3690176072c0148545074e0ea427088e71202134412f82d105321d6e10284370e364f3a270c36907560ea49f483a7087a138414c89a7135a600c4d289a9078213a422691f085331cd40e581f307560ea49f480cb140a601c12f82d1040a3cbc500825b09d211349a5885910ba1f6c4048299071e09dc1aa834a888f072c01489b31206032c12f82d1141a081479780d30e365b9c1a943699342030406588eb087a2702194c3ab07524fa40e597bf12e21d3c1b483f50652111c97383992f3608ec4a287990eb623940f992e701825fbc4d987332c4d1e660e5874f073207f412f475baf7e25c41b481cb0e9e0fd4194844725ce25142a485370a8a14fcbee89c3029e263c1d583a927d21d6c518955b057a1cf451d475b9c022622241c681061d111e1af897087eb0d84579432992e20eac1d493e902da00b41d2801b028e0d7c973832907ea049c212d02d202a11d499743f582da25c41af81cb0e9e0e6411d8424871b089439c8673029e1e621b4c97106c61d24bdf86cb005215141cc81fb05160d42194c32909c613c44a54329929e13ac51541cb86d20fd41c4838d074e0eacb7481cb0e220ca43658d4c839710f4194953d071a072cbf189db127627644e889d3302621b4434884d115a20ccbed8447057e2772223c1cb071a276cbf187390bfa58a4925832c87eb0da41c6832903965f8c1d49717087a4c24be7844713aa276c4ec89d113ba274c2eb8a3509c657642ce85fd26790da61fa84830652072c1b4896889070e3424189f28dbb5bcc22444a586c60b0a241c32900520e9400d83a9090617c405c842089070e9c1d583f502be12ac390838d07521124b798437040e120c1c681cb2fc6276c4e889dd11da279c4d14483871a1124b798329005215143ad43f5871a12fc1c4438d8652072c016801b07ea12941c6891f12225f2c6f78443028e24146a284eb123240ecb03438d888a00b4011802900365ca422183f5094a006c1c683a70756397c194953d2fc600b46a28f41090637bc0a38425024e1b74517890109d601cc75a46dd874a0e9c2ce967708de405a241c1cb2fc6277424188ec871b0fd4252832903965f8c22284431a8a0e346f789d513a227744768911090701cc4d5438d87ea129400d8445088635141d383ab1cbe072cbf1802d074a051c212838d123e5f2c495848312311096016801b028e58b21c6c1cb071a0e941d383ab1d66049c80e9011205a0f8427597c887eb0fd42128329088a54f4bf183ab087221f42218a01126e28145058d4509d61674911442587ea0ca4a9e84391402236450243f5865254f4bf183f508864a04b898d45084a060c36e8ca1141d1b76bf1859d03960e941d38a390782284c4a3848389d659da212c1cb2fd10fd6bf683f5078226121fac3a7075647bc25d83ab074e47c4194953d2fc6110c0c18d4523e6167450d8a2f09d6254a194c1cb2fc60e9c1d483ab1302249424183f513be28dc9f48a310652289c2268443147635144ff859d078247ca194c3f507560ea40e589df27d228c419489550326120c51b89250a062604bf183a71cbe)) (q (ReplayFast.packedGroup 6 0x5f0c1a74513878220cc424842b0e12524a270c7cd2975134608e94b488ef099429482ca887f0f842af803905d64bdc45443b1892623321d5d2b107690ea663f8b3b09da31da1c4c57b19c5072e27584f509e2329202dc21f043a086c543402d849e093436a835280531cfcab940239daa42f41f090ba8037006c78483e32325006e1f083df1e29004600d84450021006e01496388023008c00d873f005200442a485370a8a14fc4c7805b12f22394039802d275a5bcc060895c820732dcb64402d8712072c259961f0046006c39f8011044e5b244018cb70f2a6024a3e891c80375f5c4b88029071200440e58549005a14dc2a2853f0036263c02d897911ca5d742598073126a26040a381271d5500a60148979020610fcbdf43a784465d3c66c43a598265fca149c73d2991091639f975e8207008c00883a5074e257447280c11a0e0664114858f10de497407583b100df0f8c8a74029887e5f5a011c02d004600a400d9729132e01bc12283b102050916bf683a500220e9c8a7806f22ae0f8c77b406f839616ac50d83a5039600441d5824522a20e9c8a7838922b6375c03785ab139a0dec4fe80230052151429f83a9196645dc238847723fa12cc0a08a252e2628cc4a9815707824fa410f8a0b13ba144cb79819110d226c4138828f0ed642dc14990e488ef072c016801b1256051c2688a332c3e5834b894245839616ac4fe847700220e941d3916708ea0912268c06f139a0044aff4477839616ac50d443f80221eb2081c011074a0e9c77b8ef907be18e4781406f80de040c23b82bf09c2072c1bb88dd04460ad41d383ab1cbe23e40a885010b3223f421f84d111ce23d430387e711ee23c4122844d28d623ea2ccc01111be041a270c011044e5b040e586810b560e9c1d58e5f088600440e589272fde27e4a1b80732ffa4eb223bc06f020624ac111801108ee5b04519447789c224041d383ab1cbe28940818011005a0e9400d844113fa286c505824507825c4c23b914e89c3040c49583a70756397c008802d074a006c4fe8a1b048a01ccb898ef708ef583423b846f028e3ff2261cef907be3c0a1d8c011074e0e6e1f083e522c5040e0e5935f02ba0e6c08181cb0d02065a1cdc1cb12e20cb63cf823705ba060214cc4b32eb1040e0ae81cb00220e242598a331436568c081966712a5091600883a5074e0eac8ae915107c23bf2081c15d0396097cad1938681a719e440e405b8396152429b85450a7e0e24b0d84b3131d0046081832d01a6004402d81cb0a9214dc2a2853f07520eac4cb961b1302263c4cf91fd09de08ac4c295d9268a21a4437835506b20d7442a925d12d224d49f4819f045a05044c481dd089a027c05a934b257a2392081c32d01a600442a485370a8a14fc08182bf11ca26044c7899f044e13bcaf7934510de0d541ac835d24ba25a449a819f045a05040ee843b013e50fc4be40d38532091414c80d3039600444bc805b07560e6c46e890111fa47f421d822b0e8223e447a9657056a239a1cdc0d300b60e6c15f892a87370afc0e583ab23fa10f4069801112f228cc50582b3144a08ac3a0965713610a6606989970532072c2d585f10022072c3a186d90d1e58e43a094bb285221d214cc0d300b6072c1c484b3088624aa069c0d305320cb602d81cb071212cc4854329886e112214cc0e10c3200441c386dd0585034e12280110e7e25e402d81cb0a9214dc2a2853f07562394b0d898f23fa0acc115898512ba595c4be872701a5091602d81cb088a48ac46e401192e20aec00888e480df5f644cb40118396040c1d591fd2fb25efc4bc85490a6e15141d2853f074e0ea41c4895d132e23544c284b30bfe03044c0898f1a0e08a40cc93912006164c2cc886910de4b3c92e88bb25ca03ac07480550b6a020c03783e507c646e400891b68207242c02dc05b088a016c12282bb020509161c4816d074e0eac72f84b6832f1d2cbdd410392e20c4c4b140ed8bfe1382063c7430d59016e063805b2f7e0c4c3cc97bf04460ddcb7983a7075603b4be28103065a601c72f8196820759344e240ed82065efcb7980ed11da274c15a83c11bc62772076c1032f7e088c1bb96f301da2704475819781860a6407540edade6072c13382b509063cbc10281fd058a03b41d383a911ea0f04795946b098623ea076c1510a025efc11183772de60914419884901da1e0c92e8795100a05dc08e83290ed6065c1cd838f275e1c04a498a0a87370d641cd8a0d272e28ea1cdd7a313110ca61d283ab2dde5fe2076c2450fe65efc11196f301d603b4061809f14160ca40bb8795100635249d7980f06aa078a194c09f018607ccbdf82232de60474194980f024e2802194c1dd06aa0dc419a86bf2fbd0916bdf82232de61e4c3c087ff02ee03ac076811d0186027c5058d49275e1a5cc074103af7e088c1bb96f3074e0eac4e889bd11e227c472f8503018627d43f5810280b7031c1d383ab30220ca472f879900b6274447889a513ea1fac11080c10a02040e0a8810280b71e641d383ab0652397c1748029018e151414781cb07360e941d4885d04e63cbc1d88ed71e3e3c6c78e8edf1d863ca4122805b0af6099431f85bf0ac21db21d8c3a707623cd47698edd0f8222a21d8c1cb0d1e0e9c1d5855f10fa0ec433285290c7e3b647968ec900b609943e0c7c11a29) (q (ReplayFast.packedGroup 6 0x13ec3918623285e224433c87f3163e515419a44278372095c5a785f10bae141c285842709ce087c64197b91929109e2828bd080b31c7438a81b904ae2d3c37b85051c9a01645e8425783721414283825725362d2a12bc5050a0e109a02cc5f10bae141c285825709ce087c6418c950bfa107468981bd00b2163cae4425786aa17c42eb81b90a0a141c2858b4d167e107420c8d131be623c401f88170efe1f34053825706c64eac62447cd8bfa1cf4a18939e879b014c1e646359ab211c423d8d47263a34ea0dcc1b90a0a18d43f587cd09d20dc45f547cd8f9a1fae31a81b90a0e13bc27187eb17ca0dbc5d247eb92c606e231ac507179e18d45eb8371037118d628284e517a1079e0f3945d1bb906e628386350372080c105cbd709ca2f3a101c4ef09c62f920dcc1b90a0a14242838bd917c211345e841b98c6a080c10581e12a96078c2828de70f9a104c20e81b90dca2faa3e6c5050a0e2f823d5ca8f09de2a6231ac2030416078c38e87151bd518ae39993fe8bdf19e4afc45378a6e29f4186870f0fd517a631a862a8a9717a42f7854c8a8f17ac2f989388a8305cc709402b8ac6011423a92668043008440e836d005500864ce8021087610e447085410452262a2a0c9930e6209142ff80c1103a0d541be854b0a72151c2a08975131e30b427e961910fa257cbb587dd0ff2201c972829d275e25b41b5835f126225940c882f51c211dde36486f28e1b1ddca8144a58cfe1aba19bd3bb26f10bee2ce974885f31cf4312402d8182252a010c02b004220741b589308057091417d8619066d0086470802105f600b44bd899d0e62140c4b286bf0322086c12280c10bfe0df4127824b0f9a1fdc3d5870d1c22052417c88a680430bec010896d06da2072010c81d06aa00ac0108027003225ecb9a9728805b091417d802d0c32207414884a5133900b647086d9035e20741af802c85f70bec15e899285f70bec4ae496386aa4eaa4aec98b103a0d544acd3ab12d90bee2218992805b20741b9802d048a03041be85390a8e261c498899d12f625b427f86bd0326086c6d986070e6a111c3ff81490f6219ac17d892d12bd25460d0895092ab15942fa495380c634ba4a8c22f25f50776116932503b9253e02b92ee929b036c017494b84524c3a4a4cdbd0585251e033802e83d71cec05583150ce607aa4a2c22100e6250e9698ad08b0b1614b90494184e60aba36ec6dd01a500460088966927f0044bce41a58022069249ec011287124ee008936492730044bb14139802204e249bc0112dc124d600896b0925b0044ac3492b80225612494c0112d05249e008968a924b0044672461180221842490c0111a69247e00894b2923b0044a03491b80224bfa48cc01124dd245e00892da92270044968491180224b02487c01124b5242e008925882c700440b1402f802200ba2a6c0110a991a7e2ce94d08c3f167430f87090d3d152640187ff0fd21fcc2a449058dbe1782481c67f09621aba480c24f04964cea47fc2232e1923f610491ea8723089c1c8476d8e6a1db247dc5ff2fe523e60328e6491ef08ac95448f58e825a9a479c1171c1923c62af8e3e88ab158c22a48ef8aae143a476c74f2f3d09761158db682c3058412e48eb8e825c6a474c3672655239e048947a81b30044148824501b123962b08e7a91bf087c9a348dd843258ca3b1c2490ec5236e1c38a9e8c4f086431348d98e6a584246bc3171cb9235633d94c481571cec05548b986321eb2453c30912bd227e2ff9392866f0a4416142fb8ffe4b3c403837d0182089c45d82fb03f109e619a8279066d21f6127824b1e5d217640388392845215e01f9502903b093c17047eb83fa0e623f3c231286909e613c864285ef08dc9894245848a0bdc4c547019ce612e2198c15f2ef50bde198870104565774437873d12b20bdc3e6c897049617f43ccc9410c491c064ac82b112d90cc64ac82b513250bde380897a85eb0cc417a82f725c10b4e3cc8a2905a625323ccc7991292138c4a1479989ce13c450842d389d62852122c959056625641588959056a0b4c0c187990496091413a4103844e1cfc08142458e02093c29c824b0a82163c2d694c31e5e12b4354824513de27ec4f0891713760c4cabd42458e02091450489ed1252272c511822700e60c4c1e092b2848b1c043e689e3123609144df47cd818617f43e689b7280a27a23e6c24f2e6a0d5417047998e02093c12588f311fe236c2fe82b111de088c13a938d0b1e3cbc014831311d10b4e4ac82b112b21c0415a879905a6152c29c85470a8223844bd899312da59644cc82270e6e5cca169c2b50e02152c29c85470a820b4c25684b312da23844bd89932cb2260c48383c100e6378a3ccc3550f3225b4498835712c90b4e3a68019004e02e429c83bd0e02595415a854b049e00ac2a387cd2622147cbf5821703f607fcbcc82d30bee1c6c26e840d0842175c3f387eb27260d5416f47ebaf32152c015931112a228644948a230d2e28b23f3d7990a9600ac988893d13ca244c4f4869713d51f36b54807a8f83089cb644799849e09341a5834d040e1c6c1694793844e5cba3b6c3592e711c0606e861505a51b7642b88c88d2f049c65e459984564e4a2bdc0f5017115266ea82fe805b06ac01645458c1e0aba29fc2191c2213cc3fc8871282514de38c871106be) (ReplayFast.packedGroup 6 0x14ecb2d4c698c9a0b8256ecc6915b9356622484ad082214749cc89689a9b053ca9294ae9a8f012cb154d45812e529a69dc47f1e45072e24081ca9a6f080410781809a6b100c2ea4d2f812e0a32689c56518511a9639b86a499cb1ce43978ca899c73bcc89683e12249334e2af85632db242a253dc3530d9e29ea665c143124933162e4959f12721bc43574cb39d3e5acc7d74ca58aca5d9cb9386f10dde259a62ec2d106e5316e33f97a68da71b3c369801098b34e2c94b4c4b8b025dc2624c3e121fd310e8ac8f0507c2459250fca1f12e92cbe2798b2e985325f42fa458b8b161ab43408270868317441a04c258daa56920b5c01d02d50d061a082889827258c9884c0b86a60dca5fdc531122d2f3e7e1869b1f8d2d6e3a7898896af01641ed4b538786431a5a7c22f03bd22de33988b6963f2c7c74e83e52d7d2d2e29e931096933d248ed83e524692d1e34080c6964b1d0c4704b1f9f423ea41f18e9a959711f42124ac5884a120499746838d061a1c2a64aa5897e5dcc25b4a9f87ca0f8c8dc91c308e246f250acc1d142a317254cc4e309de31623d5c7ab09c6139454a4a89844a290a53dc6d30a9928ee7db8fad07c23a9a4f8c9f11e9128e67b18e9e946f258c3f59310946b312c5768313185128ce519847d08fe456a519d15509024612518c48108fe475a517ca2f202e3adc1f09020945f28bc1f283df1d5d28be75683e3201d28b680f901507c23ad2344cffd230a11e48b946858d121a142a64a2b852209141c28281067e242c10a4a29834a137a513c28d0a860b6a2e7c5cf0e292896b1895649447120423f91e094433b2c84c83e520ed1a362e4854c82d700940b546498e2a0d4c324868c943f0cfc10a4a1d852209141c286f10bd617cc4b1854c9437126c0b54a198dde1bc438a4a17aeea281250ac31715b1284e0ff820d135e0602508c81d122227aa507ce971f120f847c5459b80c6166a506c97d0bea1c9c4f94a0b97f60c4c5654a098d36465a503c3e51dc928169028a03a8ca3c9c1ef8f329047421c50188231dc1280e1ef83e11dd1280649c86ac93c705f40bf82148037006c4f1918a93ff3f0cb308fa493fb48a423a924093f729ec1898a8893f327ac38c80c693ef023c05c49f588f646d24f9c9e10be927c60b9903693df3b940b98fee860b096c0448649060a25f42a649ed84b6022410a890f122d27ae3a186f493d346248c1847f2001279638c870f0d590ab62b285c90559278e8cf83e51e150ab62fa8385055a160c2d689e192721caa4efc7bd29f11236b28892089172ff45628319181503ce087802e81df03cc077821483e321b4434884d10aa122c246870503e2133a4eec22f2931276e48886f293b324fc4dd49d795522a9c5578ab11b3a2ad24eaca6114ba0c5453849d3ab4e0b8a4e8c1630955273e393872a939b027401749cb927e13623f2c7e52a392726a988250938f310c1898c24938b120c187857f0b5924169bc92b71209270e2ae856120891e3601e878d138300f4a9449bf8b664a4a4dec35915f126ee2e7840c89af135c47e49b797be2ef45e58b751b3a2e22455c93f09bd04be07f81bd007604bc3c581349093021427d47e5a766551a204c1a5081202723cecf6b20b606f47e946038812136a300c4f309ca2ce20d1c1a7034600ba2cdc4a1288d0c9e78883e123350bfe338873b280a1e749f2831502ae180c300885310921fb440488ab05fe5a44a5186a50c820414193859b0fc926d60ff93f093670e0c0ae8214819b035c066844893634a1cb51413982be08b409c8180935f04ec0a180d88da3144ca86440b88161b44bd284368a6f0b441af8536935b0a0494349ab8e8e147a3cec50306f6055c3ce93e4935313d431a49a786be4b9a4d2c5632ba5268e48d89a181b20aba4cfc29f01350186030805d0429267699d8999ab7611a24cbc1cf042910962128997206211ec808499788de11c480d49938d960d8c37b498f812e08524c4c6810d59261e35f835b2f6126167ee8eca92a71574129405980b2254a2c2c0590b0917a602c85e8930701649b3498180b24ef24bec0592839134e02c84d292f7016472b497980b2534a4b0c05912c1179602c85e492eb016469b497180b238624b4c0592d95259e02c96628273016409c496580b259ca4b1c0592edd257602c9740922f016492248e180b25de2453c0591ae5192602c86488fef0164a4b47eb80b2527a3e6c05926351cae02c89168e47016493e471d80b249da38ac0590e55085602c82148c6b1cbcb0745998e8a16ac06387190cfa24ec37a450b92721aba284d04f05d6411a283c05912a60f62002c00d000a02a2282d5152b3513ee9bc803d2a2900ae31f802a88af00dc6d0405980b2115a264c0250519131e1f0969688db0bac454412f903220f40974427806e33e212bc2eb02110846236840c83974a44021926883730f7ca1e40598e2a1c740dc86f3082201620dcc1b90396095c5a741cb8a0a141c0e5821109c613a45ad42118a0e14140e58b5709de2d4a02cc059098e0844aa5842708fe18d2213cd5908fa109a263c47108de109e20c8e168423398c23d84191bf101662eb81b90e3a1c5428285070a16095c5a786f70be20d5402c842716962cfc5a48b4d098e13242fe859918920d8c59283790a162cfc2fe850516961cf42848b470422)))) (q (q (ReplayFast.packedGroup 6 0x3772997c2d11c1a1c641a652d597962e7c1ac8b8ea05f5c249a6902f08ea405a903c35f0f3d1d7e7558e7289931d7c90391c307c6479a1a2c5d1068a13244b8525f8072015496a4f4d96ca4fb45cf46699e9a007400f866888c7497c7424407880e118c2a64507886a141a36ad51d0daa5a8a995cba717d20c545c1531f84721f2298ec9110de94c6e3d68b06a61f02ac57b490b9216019a985c68527a54c2615a84c4984b0dcc16e8c24a5ff2dfc5ea8315174107760a081dc931f242c98c4095812a263a97dca13055d4ade2f092b712a54bde00b9414a5e7582450f52ef816e02cc48552db82fa2594a2b52d381364fa28f7c67f2b6d15069608afa89871a6c2a9854087372e745c68359177901be037839b098531d677f8c7522a519f633e91eea5a32afcb178baca58701cc114930b2ac94b0654e831315ed4a6e94d8a3ea57b2eb43d68bea8dc757148c486e323051ba639a86e8a5534aa455c52b3a59a594c07552b195724eac55652a9974e0c4c5c1529baafa2982949d621155d4a0657e835b17192cce0b38b3298d331a492a527dab7612da6ebc5b508c131d61f0915e9667036cb504b19aa16375c63a4ae195c230da46dc8db16322a8418b8b32a4ef31c456f8319186549be53087ad14d901be8ab806f1ded49ae31c827498a70834629526994c229c418c8a3ea4cf0ad404d4a498436292251ec229043e28f2651c4ed1945496e8aa969720b53bce77982e6940f444c50390f2a4b3258c23251a7a35a463c23a91a6a4ab0b84aae82e6864f0c9c8c74947813a24d44a35251a2a65a5c82c524b81be1c727a3cf471e951fbe19087ef249147cebba91f28ea308dc3a883988b37166c21b52458b0210da90cc5b52a2548361ca83410e29482e0ff9342a40b16045ab4285850a0aba8fdc715114e185a381c6150dfa037438144d789ae08528fac685061d47ceadd83d51a7e162418751e38c2a478a8f7c67f07b50c2e185859b061147ae91a94251e91478e06e82aea3b310ec1ea51c780265e3a8dcc685061526664cc951c998b093466240efac4a597c086810b01de515a4f5c9eb0e325e9a8dac207055d0aae1ca83930682356c9f382ab0e2a0c1c50f519f82260b6a334c1ad00b1198e33485250cc5466ea5892c3193146563f88320a2ef1a6c8ec5163854659b28aec5ff272144b63a78af2a20708ec3a78398a043150c8104f4d9e9a0f6a63cc4e309de31e287fcb0703222e5286fc469084942f65f58ebd174d24660898918a1772f5c5d0835d1601327639e87311939405685386df213d3d369748584822f07640e982148227044c08b497ba32a465c36f9190884b25ec212847f1e991fae39287170d59135e26b87ea99d703849e545cfab3a33ac80a45cb8b96173a71ece3d0819421e3958a191039413e3a784a499d75674675847d2479411e383940a94031d0c5004eab9d562e7281dc7430ded273649e89cc98bb0b9c62e82e2a06f13c42778b3c9dbb3b7455650318e421c6c3288610a05b11bc91050218a6a17d280fd1d72d2e425a80ec47119f140568f3847f23bd404e3938a188a8311e42a043e98c0e0fa21c6c3170719111e10e844693731cbc4dc462984465d42246c62909193cd62ae8bf68d871cec36149418c2a250234fc7370d3d07a618c81e892571a2c49546cf8d9e3cd2672c73719c9102e306840a8c0706a4301501182ba568a326c749132517b639c93328a9717b42a543478c9a0d1a2f6c2bf0041179e2f685e7057e00842a647cd84b61f32801c50128c53fbe10d9440888f13fc22349b9862e26e2709c4791c2535de1bd8d769fbb091cbc046598e6e19627d7c35b24a9247eb1e891e9dc33b845d54eb79d6e2e8a7c5c6410fa93d8e8eb91dd08fe404a487c2e311e60b9a186c30d2c7a243a7a6c473159647527a0d1e3142b480c1f08f508373416c8aa9161037246023bac7751429309e1898c26822f045c10a4f3585b20d320c2c13b03093cce04b828e92f74cbc562934f08491fae3f5897a9e5b1cccb52937a9e2b2eec5ce831516f53c4655c8be906322e9a341c6830e293b5676a8aac9e170d6ca244f03977a2edcaf58b9c8df31d1437c4ec59d8a2e9a77ccbb70f5a2e72779c2e306ce0b6a774d53b231d3abe7578aac9d3b3a745ea4ee196160d745f84a7986ae29e276fc7ad17d13b763d68ab89db31c6c37c493b927627e276acabf06b22aaa762d60317d53af61ac8b949d6f2c0c1ae8bde9d6704f40a2802e9d5f2afc1ae8a9c9d572ef41ae8afc9d3b2af40938b0a9d1b050c09d802e9cf7020c27d4e0181963802282c03d0a0937ce49e8df29ce72e74732d3ab176d24ee49d867d018d398ea63846918491f3604487cc9cbb2dbc5c18bd91b3a2f1272bcba316f22d946ce8b9e9c9b08945564e3f89d22f82097c473025d389e1a2940c98a7081404e890e92c324f44b04347868e045c16d4c1f89e62cda603cc3d188a307c6298d9d180d23fe0a788fe9c3311fc3444e178e3a051a706c2d127bd302e04e893d034e0dca300c1db18150ea61d486012d0e2cf26fcc37305a20d4a605c2dd181537ce0d183728a8300d42a04deb88ea54ea6f3c5d105110e261cf83889baf174438a4dd59e9248d484d877123f5371e1a08d73070216146b9833f0a0d0c460b4868b05a20c426dbc23519964d026b9c289050e) (ReplayFast.packedGroup 6 0x1c5c772c3810e3e546a3b4c355023a05b4070818d108e46dc77e90750ed210f402783d8890f12d4223817d05660aec0789281090d395e78a8ef8964f4eac5934847a5fe4cac9d58ee51755121e0a1813b057e4e3411a82e104ea096c0448215090e09b40d2866128aa397a243c18d04b6022408e82bf01c236544d8834709561c4439086f512e24a1c72b8eab1d8a23ac8b094ad25fe144443688471dc239ec1d6840f090e1a6c7e44e579cae4eac4758b2f28af237c57d5281823a0aec0788235057e0d5416e8275252e096c0448215031a395c9d58bab17423b969a48afa9caf2e0c5d38be903d62edc69bcbe70b3a2fa2223c2e7046a5b340c0815f029234dc3e482b305760d5472b85a90b4a1aa4171824f08d2273c1b982d9067a1794a638611088d395e11a96cd06aa06040af815b02921f2413a82e30b1611a43a18373298e10f4223c447136e3974a5593451cad289e04b81130686289a36ecb8d17622dec5d986dd1769380639284aa9a7f3b9444c8f3698cf10f469f4c35a5022ef260ac7ad15f5301e8398b1f2b66208a223c447275630546038c3117fa30d4593837b1c01111e61b8c6718122cec63b844718fd39ee8398823163e39ec502545580ca51262c6843d07b1511e50395b31441460646682af23c65a126cec6e11409019e0338df28423046410844d59b3a2e8a108c09909aa08427ffd1811ffe06f47c94bfb97f609d29b3c53d0a6a16b49b35441a40a50e64668274a2c350e485444478196111a854d1811e020f8c8b050a7a15242942ac90a6a153155c2a9855121513f267e4909f2476212490b4e078b3a381aa1cc7ad165d2d7ea568b5e9513186cae1425d84ba2a22543c25d287208845434a4984322922a1cc25d15122b6259ac7330a312cbe5978b34a86f2c1c5f5835b172943e687c80831f5550d65d18b79174a1b745c554338446089c5234a8984522a22a18c191200550a606080cb14c950965ba8af516c63c2c5b740df811a037a548ca830f5a2a42a0fca67149e29745398a711ad628fa8dbcba128e22f42661c39d073e46da550ccc315412b3e5678ad4a83b4bc4905809ca82f40cc919909723ae28c4a1e494d92fa2532646c4fd0a02140c646518f8f9a09c2373c72f0dcd04fe09f918ea49f104426d524b8c661ac2602d65f2496051a4e6c1e5249e04f44e64acb80965bda525c083010a44224fdc9fb1495271e60289c6958b2b2c56254158ac249ca2ccc81d0b3118a618c8628a72b02cca4752b586c2507a656c50d195947be3a691ee850b0354142516386c64ad24a0c0dd128103ce12780f28d1b09343464c0b803a302a506c2bf141909e6382827885eb0de417a464987021922368c5fd0da10cde2ae833693db092c4f64305849e0c12801c37b200523fe18988fe9277207449d4ac5875a2b12565c3ad1595305e2fc85fb0a5d2d7e5f58be109da2c1a5acd16327292d56a06864d2b3d2a6e9d986c928d20552272ca9b16b22d7c2728b54980b0c6460b4a0b94163012a05c5fd181950262798bd0a80f2fa47858b98a80b4574bdc8b68969b08141068b4ca7ff20d4b204fbb9f0e07040df8f5a9ecb3d947e684791f75268e16c89a2939300f44e453f396ca1eb45b753db927a078a9e7c26b055d4f2ea01820d29214ef613389a0994f458c38a4a9b953613cc2738ca69feb171c4aa4f879fea45240de8f86a77749348ad53a38546185a47bcafb160e2c2447b8a4e941328248c944a1894208529cac3450e2928f651e9390919f233c0f99442947b089451e538b84ea4e1e13382c2a703099cadd52eda0c25a5c8ad47258e221c928b8c2292c153d0e7a192ec9dfb3c1c77b84751df900ae82c917f22a600ac8b8536784e209d2496c15d0d0b1a144964f739f623f247b9941b1d414d9613995baa6c709bc18751b5a36a505a911c19d0139487e819923308f2487a54bd71d1e951eae3d58a96a0f7146c3aa4455a446115483f855320f5135e24b849509ad4d4e87783c3215546ee8dd83c321811c663888719288d44a63208bf397e6094a777ceef22420f848944f3988f654ea776c3df1dd93cae7958f3907be3c729a7c4eb2a594d3623d95faa347465c8d183e11e3101ee625807b2ecd3cf684e969723b932ae7a584751e79242e485802e99471c1c99f4a97952e2a4254dcca319552a5e54d84e9152d25860a28960a3531cdc31146a18e721a82799c1e3260a3cca672c03900863aa2635cc6b18e53256234896305c9036e06d8270990723349458d94951f320c5478c470f26325243dc5ff10f532b667287330e7a32b24a6d1a90e29035e06b894ca69725f4b818714906b1c4c41a5347822625c2160c711058146a63e68616969b02740b14b3f8ac22fcc924434d869a46a2595c9110ded29565a68b2b14aa1e4c59f53418d92538299ece071219488e22a85610aae479a64fcc4f193e322c3c98a94a0eb488c9a0907492c7258c98b413f827e4cf2816d02d2cd541d683a907ea67b474423891e693eb27d48c95223a1465db483c518fa47a477c23a92229e873d0c78f84711e5140b6816847b267940b681691dc98d71394635434da35a11ec8c7434ba50e5a8c1a6834b0c9656fa9a1c4110651268e16b89a28e331c643908682a68311ec23790948e4b1c6439087250d054cf623891cc936326c4a8e5333a746)) (q (ReplayFast.packedGroup 6 0x225c312858f10fe2c2c15d8afb18721eb41aa92c113f229f44de8b0c90ff22e43bcc2bb15f515ce112873d0bee24cc4978199272221a44378875259e20cc92e88970c4a15440a98af50c2a2bfc6ec9477193250fc0368085253a1de405641538aa2089427e837d018222ec97297d501d601542b985b50066020c03985a110fe1efc3ab8fdd28fe054c3d451cd95ea185457f51b78e42065a35ec8b9057a2bea265c3f108022c1435e84caa32b0af4584516186be2be28a2c2b115e944362ff8af4a02708949b981789f83172c8fd4ca7a8f6329a13fc5b504fd3cfe49e81469dcb47dc6d94edfad7a23ea76cc7430a8e1aba750c809275d30ae01182bf18553a067028ba897e715845f94da58012340c6b196db1b49381601182bf1c0a2e124e8c67f13a139eeafb8ab89cbb454ca9d90589caf416ca9d915489ab2e7c5ce8b6509aa2de2729c1bd1391389ea74943893c315944f097669bd316046f44de188de269218fc0891bc20c7c6e74c6f806e532a5aac61518de0d9c9f347198c6e2d54a838c6f0b92093450c8e270dfa1c6400e95389c4f172412694872c12007438c843696ab18545aa843d058531be21d959e80633cfc0188ea098c701cc76e4a8d98de30cc6318793151936de3a385f3165533166629328984338745c44a9f9e862a7c09f488388aa308203bc07711064a72659c7391965337e01180ee99a70a2c14385d127b933362e8828a99972f4c2ce8bd4998b1674b804cb38e7a2fb2638c70926691246335849098cf1bc437785eb0d0518d631a87052c6930e658393ab15f52fee76f8baa941f2e7c6508ba293d7427c1f19084926b58dc5d44849a12e3f04424920e91574e64b9388aa8ed3549c5d64235810a020c88641858eee26ec379402381ea008c0a08023264a2d3a0acc7131db100ae0ac8184804700ac01185c0805703d40118187141e546411a92c725e251042228a0f00460aec11a82b3031205749638187057e050c3b4881d05c211a44f58565082240b449a959f1c4e1b6481d802b2a9e57cc70f953b19f247324f5c023030e050c11a881d126e01fc15d818902ba038461c8bfb13d51da601181870286111450782bb046a062415f8355187215946528411198a1da449a4c3980460aec11a80e10ed224dc03f8e7317f7553c5fd95ae93d7395c4f58eaa97f713ec6594a0f8046061c11a818902ba4b1c97882b317f6319c5074bfb846a2fecac94a0f888a30e2015ca0f005530e601182bb046a06240ae86b123f2395a2c2c58507b53086a2389fe983315748534c0781961b42593d1e91eae0f849044b1988d20b8a508cc19252d251e97f91b691fb251c27884ef1619008e07a8022869323f41a48b18941f30cc610831518e122de5d88b7b173a2eec57e88b7177928368ca87b8939f57d4173418b99a6062a4dbc5f30fd5262e8a2914d08ea450a4acc24b00ca00ba4a3cbeb09ea2c1a1a1c617210d008e22283430046093407889470b92541c21e898b091a25624c5c0230686251c2e4843d2a0e093411a96cd091b159415f82b30b4a12344f9494780460d0c4a395190566026c2104959857e0dd4159828905160e0404b89e2928f0d0c01182352d9a1aac15d8235030205643e482e713a61bcc3628ef2924b17f45cf484798724eac63d450598fe4eac61e434380460acc0788275046a55b4282817d13c625d450f834305c114163e481cd1ab5008e2228022888f096c04487c9264a245a213c5fd27b10d5e5cf8aff06ae2e3a169d5bb1bb612d2067c6c92bc1026618a8b9e80470aec07882bf088e008c04c84b1019e546413985650b4a1aa435582d3103a0b84506955f0fd64082169c565057e0b4c1b9838118510b4e0a1813b0db2404c10480090a0a10449cc89472a920b4c7298d791d02337c23a84268fd72074488903a8d0f2f44243d3ab174110365938b3a819f111c04c89e50962008c15d80e104ea23340a1962b08aa033c81d8c070ebd033e0a1962b04ea233415d80e106aa1fac73940998046111c0be82bf271a12d404c82732ece389434385812e4e5ba406793210d9251a46db4099846a008c25a8419057e4e34223817d05660aec078827504b6022410a818d02861034243809901c2395c3f5d07310465c5458f4487a8aa09d2206c11d06aa0b7494b88f9108e01bc72b409984da397c0d286608047111c0be82bb01e208d40b680e1081a12c4243951904e616a42d287eb103a0b8450884690ebe008c28280cf199602641c0808900125bfc1d790752dd63d0a011c75f103a08d40b680e10a0a033c01191a3199602640048d65199a157cb754099846a085404c84208fd7050c35586a9096205f411a83550a0a033c3b48ee5042a273c6f9476992b2262a282c43d1189121e206844702fa0acc15d80f1046a1fac10a818d13ca12c434780e104ea233424389f905c21d7c2348e7b081e13645af8f731f92292c282908507c63b32243c9e509620d5473982dd26be047415f843d2e9626dc72e8c2511d652ac9d59456881b111c0be82bb01e208d415f938d096a121ca8c827306ea3894add81430ed2558c92a8215250e069c49280cf07a610342104769896a56eca8c817d023a08d407083550ed2033c6658e5722c201fc0c68847141e310c27d95208ed30afc71283752a3212d42c084930a9a153c3b4916193c6) (q (ReplayFast.packedGroup 6 0x21d4404808715ee21b44268b0d07da2be435f83e887db040c9038a9c87d3040c54e8b0d0e9e0dec42a873d09fa2be44818b030cf24f8c3d883bf0bfe17f457a8aff0dfa0fc42008b05295a4f0a043c103153a4d7c340808702a608dc3cf82dd0f91021e0818a9d26be021c59286cb0d922c0457c8b052d46138c46491fd1605054e57d8103153a008c5278b0d0eda383457c410395fa040c5838153161a1ccc1f48b092aca21d4404851315f60fb448645138576144a1f6c103160e054c58687332aca21d4404816d12622bec61c83ed25820d541ac8b0b0d022be42b9ca7d0e1e0ae2289c103160e054c58687332aca21d4404886f24ba08940b68a4f00e61104158849115f630e4960876d06aa099c6fa8af889231ccc289862a87d3040c58383e9057a30521f4c103160e054c5868733044a146443a880909222c2c3a582bf149e054c586816d057a2bec1f492c089230af457d831902064c6a1c6c86f03ea4e720a9c103160e05b404389310922054c57d88f510ea20241c68b0911ee5a349608b0b07df0fbc592438d8206054c1c68b0b0b5630e42a0c35512750e360818b0702a622e457d4153857a12445278103160e1b641128b090e7a0664434886f259e497444b815305622bd422085ff29be22ec68392e50aa21ebc2da95010f85054e0818b070922293c580819910de225c92e8869259e21d439e8387044a13f4499892f06f6053c71c82b115ea17fca6f87850182341c9728af90ed6054c197838c8a2707d49fa44918576040c58382bf16121cf4ab28875101205b4043893115f60fb458587432eca4b0447083ef8d8a1b1c0088b4687db2bec08192a5160d0fa604388e112621db457c82b98da62622081c10307d2293a081c2b916162c0408186bc85730fa45278afd057e2c243a681031606021c15c83ef13ca238457b84912bd20fb2248c16d09210fbe15c83e9149e05b41f786810d523bfc248c2bb0a810fbe1f48a4f05721d3408182bf16122c0c0b682bb15f6088c1f792c1121a4e3c9e643ef95f616942d48b011606021c498838311c21cac369893f161a2be41b98b0524b20d642268f0e85730fa452782bf16121d3415c8af502da021c49882bb15f6088c1f792c107061a0447086ad0b1e16a42d2872b161a1b4c57c83591dbd0fbe1f48a4f15fa0aec57d822305722bd415f8b090bfe1d340818b0302a22434401884d0052163c1f184910d590fa658082b915ea040c5818afd07d210e457f43af818217fc4a242b985622bec1c2816d010e24c415c831925822c2c13386810e9a588c38a93cb0ba2004413a42b982062c0c57e82b3149e0ac457d815128fa1e5440187c1056f0ad4584410395fa17a40b682b71616110c110807308722c242568aff018617f40818afb047e26ac586873123de163c9bf41039bc6040c1df964925810ade57e82b9056e293c0558afb232a17fc8a242b7857e2c242ce85ff15ea0ebc15b8afa875f0c6499e42b98572293c15f8b090b3a0eba15cc073044202ac57d83ef15ee387446b8b090f2e0ae492e8441a4ae2bd21f7c44101562bec1f780c122890fbe0558afb044201cc4a280eb16121e0415c92cf137902ae11080730e760c64bb093ac810f17dc57e8087161602ac58482bf0c12182c5278aff15ea0fbc54e807304424b343c187810f2a213496788d72bce22ec57b8b030883096cadd43ef81562c243058af50c122bfc15f8a4f15fa17dc39083ef160e36ac58197f70d4e20ec57b87df10fd0fbe0558b090c162bd43048aff057e293c0438b0b15fa17dc3908739285a37644368869115a4b3c41988bb27da0af412d83e315f64f4c98740ab810e2c2c57e85f70e422b4444d887110720fbc5278441153a02ac6508c9916060efca378199160d11061f78a4f010e2c2c2fb8afd15a2226c3c380730442251496680c123990fbe0438b0b15fa16742fb8023153a0ebe15d8afb04460c6401440878ae62c1c9158573160e021c1d783ed88822bfa1d7c087153a15cc5838779095a2c0c0a895f10b1e18bc5848afd0bee24c42d482bb15f61cfc111802925821b440658af52c46246a043ca9d0ae62c1c3bc84ad1606054457e8a4f00e608840438aff0713030c96685130f01021e54e8a4f04422bf40398573160e1de42568b0302a2140458095f10b1e18bc58485f7126218543068af506fa030407587830f021e1c3ca8821259e1dac44d817707de0fb414e829b010e1884008812102520ebc2da863d07111de6af8858f153a18bc2b98b0715fa1de452780730872293c5848aff2eae325c57d47798ae6111458345e9888a293a2b9c50d13f215cc58491b70e521c6c39085e92e9515ce2868573153a008c52782290e2617dc39087792da946de47e8b0093f314342b98a9d0046293c38985f70e4246dc58495710ef3163c35646bd8ef22c0a2b9cb070d7a15cc58546bd960e27e435e8b0893f308942fb89f88ef318a43bc40ab95fe185457a80c1153a02ac8fb8b0688c7118cbea40ab8c2a2bd41be860916121cdc2fb87212d3a2bf45818ad10b3a5cc42808671112a49d412d88ad27a62bdc0558afb134e365c57c86bf161947de57f8609161217dc11489f9985a2bf24dec8bb15e921fea2d93d28ae715cc8db8b088ae71a3c2b98a4f057e2c24112816d0e7a143438d85f70e4257749c8886f0bae) (ReplayFast.packedGroup 6 0x1dec94f94ff015a0d6c5fb411783b2141c08b45bb9e9647741f292368a7f52042dd94f8869317fcb6a419b8886066a0d2d1810df9066e29f81a5297a14743a3837103ca0784a158159033617a405b83490c1626844a4460ba97a069428e81e1103a079405b893d1b7a182613482c28bd306941b885e781ea07922d3c2c30b370a9413a440d8de61034227453f86e214fa2b4c91b058514fe0d2841d03c9144e21c958e899720441dc444f93ca1bca206c6c70d8a0042204d1f31cbd06960d281db083a1bea1f4c03d2a6609621a6d10f08e2441a0dccbaf173a298c3c98bb8834b06e41a681a487235dd413a434d83a2111401086fb033a37bc103844312920554157826b1b6d06e6a5e851d089e074441a41a5a97a1474227415394962722086c20d0b3500ae0868c970aca1ac420683910c6e15a429a85310bae0b0c2f984110872069428f87110e1e054c01580af1b560f5422095e1217629545478c9f09da4bfc0dc4153821a18dc2068c970aca0b0c358815304e906960868637081a325c16185650d6208e40d2815384ce054a0d2c56504e9043631b840d0892159420e810d05861ac429c827504d2099c14f815325e2061c9dc8e8c821b18dc2f985650d620e4420e85690a6a14c42eb82b107d204341c9827504b6069417385372dee0b84a068017058a0d340409425110646ac14c80c12e62144ca1b41a584e2004cb7b410d87d20ac431b840d29de17cc2248565072210742d38275034a04340a38015290e10249da825b0aca1ac42b485350bae0d342658883119a23e40409425058a0a64060973117ce144e5cb8abb0a7e2fba1a6cc3517620d34a9f84408813159413a86b10ad214d4990902d19062f542658512875354ec8eb410d8ad214c40868c5902222d5c81684cb176106962b2827504da18dc20685f308920e4420e8569009a102462c88cd0996505c0d283a8881315a402685f30a7200bc06b85e7276a503420445e78ad214d42358c8309960ea4a0b45a787d20ac431b840d082211241c894ef0aca1ac42b485310bae09d448b8d95040e132c21b85f70a26320451e8c7c87d30ac431b840d29de1594298823704ea4a641f445a384ce09d2289c6b527063cf4b4b9176834b104429c81a5249e28a417186d51b0a11a2206c5f30aca09d415986b10576008c1c886370bae10f422297751546132c75586b5108e103424593fb22ba30da265c5650ad247e2220d31120590fb60e08080872315a42b2839107da1104299875b0d6a1ac401180e105660a244419536889f0dc40f1444181ea0e421f6c2bb07210fa69788916872314cc2b283e9056218dc3588dbd083a4ad41448231192e09d42b4853929de11249ca839123f22ec45dd8bbd0cb63cf21f4c56504ea18dc35882c304ce5f940a94391919a10d41e989130697051402642b78e060b0a14cd40717e1054e2aa86b48207064c9c4408182062a740408b0702a636ac581415382a62c2457e82991616020415b8b0685332bf45848081160e040c54e8023149e0a6457b8dab160610e4b918afe856f10e46508afe82a702042218b06810f09cc935408182062a740118a4f045213f4499892f010e2c240a98b0d0e662cd4436886910de21d4426925d10120d2c57b82b715ea030415e8afb10b60e4471b876d062a2c2c3a585ab16020204581867f09621aca040c03306f6055c2f793e301a61dac227805701010ade04382b686970d2c57d8103153a008c527822902a62c3459a8875101221a49678087161214341f482b515ea03043b68af9265e37d413b825b052d0fa61aa8c388697021c8ca4153810e2c2428682bd18720d540a985991615054e0818a9d010e2c2415e8afb11ea0ad457a87ad0a1a30e41aa8869259e24c418a8af72c2a054c13a825b1bba10ec57f41538e8a168c2d385e72639021e0a980871616040c54e8023149e08a4aee886f112e1864286834b15f623dc61c831506aa2bdc0ae83e911f6188457a85d72856500a1f4c59d15f90d2e0a986d9010e2c2c0818a9d0046293c11495dd10de225c92e8869259e1cf41588af508824b940608d0729be16d407485970bc600cc6be415386962bdc5868103153a008c52782292bba21d44048869259e1cf427e83ed16061a2cadd815304b60fa4057870913790fb60438b0b0ce20d2c57b8b0d010e2c2c0818a9d0046293c11495dd10d6228c434873d0a1a13f458088fd07d22bec61c88d915f20d540818a9d0046293c499892f0f0a37d41338af487d314dc1588af9221a53721a5c103153a2c340438b0b0046293c11495dd10da22b41a58b0106aa040c54e8023149e08a432d96ad0d861afc8b08afa869719cc586886910da22b439e84fd07d22be4a6e85ff06950fa60818a9d161a21b44568023149e24cc497878506972bd4580865b0d860ac457d408782062a740118a4f0452577443a880910d22154419886d109a1cf42868933125e24c40438af707d22becb9c835507da2c343b68af90f0a2bd42658b03096247f41a582830d6200449788dc889972c0447e8b0d02062a740118a4f0bde034c2258b0527d20fc49cf84cb15fd0fb60818a9d0046293c11495dd10ea202439e83e915f65ce41aa886910aa021c57b8b0110da21343a189031606034c58286c920750fa60818a9d1b2e040c54e8023149e08a4aee886910aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10e428e8931055a24cc69781550b72005406a816b0d8a1bbc92a82e72616385a0b5c4390e8e17cc46c8967114e48ac35484ad1ab21a34b4c816a8d9b24bc0fe89130e8e1b3412685f32a0e17243428933127625263778c68927717cc76c8966926717cc365836712ce229c4db4931aa0e1724126940d2e1e1b2c45389e08d9b325c46c86cc925f26ac489c02b2b3d2446159828891b30acc2e4828b281a2364011965f039923de7dd8f871f2206ec7fe48d9856608bc2e494891e660d94a0646178b92541c97945c38b86185a46bc08111fa50245eb488398c649ba43fc4ef186520ae5d38beb1dca2e5238cc88328e5177617181cd2a390fb681c83ed1fc9156e1f085dc87db1c64415902911ae406c75d803907da41141f283e1208640942c0903f0b66156c924953b0f661edc40c929f1c8e1094274849307ee108c1ea482b9d76235c80d887f208620ac1f090250b0210b41ea8493158a54ea415c8d720360fb4822855b08b6205c3de841304b23da238cc8d72d2e406a1f6cebb07da236482143ed8e3203d47b480e111ae406c7f285631056355c81c8723087a17acad983ed1fe23294377862b0bc91c6620e8f69082240a4042903f1fca1c6480681c113911c6675d8fe511b2410c2b2841d1ed2104481480850042235c80d80451056355c1398fe900aa40e43918ca50bd61bc437785e512721c647f882632d2e0a441f0934b20491c662b287190c5523667f2887f91ae21fa1f6d03f1ed240340f283ec91af3f942079029207e1064822841b1ed2270c464c08526f226fc2d983e909da4efa441d541106120ae415808720863aec43f8fe49057106c7b4882b1fe218dc8228619056a026c81485b32a263f92415c637208a16d475d861910563f9243fd54320351a7634e92d8860b4a5c18295ba90a323348f1973d2301211e8808ee707c243d2408d031086d16ae2d586ab0b4a2cac3914249849255822d6ccb5248a16b23e1c74b0b151e5e3cb93bb23091e5e3cb917308ea45523cbd24d08e245423c1c0f52a22107a371c6e3229a452436f914a8407080c71f8bea8ef30afc74047238aca5c9c35985ac8e13008c55746d1a54e0214a8246cd85861af614f82748d671aac3548d128c970504011819f045a00840ef92ef136a25e2315c2a32e1d16f61028209143d128625087148b73172404a828c8b4328248a1423b84760e622cfc03d2a9914862da92af2545131e10c821d15590dde1bd837716f10a060d1930683cf079c14082d10e421c6cb2241f1889a138c0f8935c878b00444f2427d8e8a03ba0f3c025002a0a044d04075a0960f14874827d1fda01040f390af01c223bc3dd87731dc605cc3b8807521fa013ca24427d9dc609f488581e7215e03843b890fd056636540f390af00ca131c878804b0496008c6d780f501e203dc62982150e3a3cfa263c4c721fa14841f08ee28a433b8c26390fd00ae158c07093f6898f079ca2a90ae878b442c13ec1e704e642ba0f3c25b1dc6443c01180e121d250543dd87730f661efc2b090af1a420f147f681e722161ebc1f282e905d643c486e804b021e5b0c1de875b2d5d079e87480e1282a1eec3b990af1a423fb440a951921e203d47be88f1221102968288dcf04fa1eec40a80a5224e269422d8ef5036a0f8489f9139225e18e40f38433226a11bc89d44338b020444a76849308ce14d436688c508661c8a0f3c27d0f76205482880a5224e26947f9847d22750296052841b1f090296052914120a2157413e87b7253e1ecc40c840f226244ec042927b07d213b4bbe40a588321acc0f380e10149079e04f827d0f761df420881e6814b449c01080a5216a167c87190510b4244fc77a80550a420a442b286371b9e131c89785812ece44e435586a9269625f4488958a898f131c82845a184fa1eec40a85a08b3f09f43dd88150b3e44fc2d0c1b51de9167e2e4824d0c6e41446e785652b1610444d2913b153611bc23e91351fe64c8429e864b1c4a27842d0903a84fb41442cf8f8526f2450420c827c8b432d549d1459fa0a2106c13ecd15224d079e7c29051138244c2052c0a504e644fa052c0a5053e438c14890511ba237342ab8ef5223a079c7c2870904b21ecc3da87cb0eba1b4444c827d2262149c2de85b90c56167c2d087370d2a50ba0f3cef50d7a3fcc12d81e705c11af682888ef0f7620540da86bc8e8b05fc3bc462b87ca103c89345df90a207e4a79848e84ff155c1f1805718dd029613f82e10e8a3e14384905104e644fc2ab81af06d6029477a80e10bbe0b0a13fcef504e644fc82882e10bbe09fc07087710eda44ba13fc27f0585177e139913f20a253e43db929f0aae18642ef86372281177e2ef92a7254616bc898944b21c509fe1aa8273227e4144a7c87b7253e1eec40a87b30f961d147c28709007a096c6e7835f01020aac871862b228216d479a846104fe13ec96e861b03221afc19a945d117518ae0da862a8ef70f8c60d47458e8a0b823bcc02325b51d163a282e28edb163403288f907b51d16139913f04b63bd40f3c04703b60d5482894f90f661f2c40c874501724c9c04990e3226254b49d3889903ce4bd23a2c1db1b9e337a368c291053e1b42384c085010644c44cf90e28da3363487146bd8836449a359c41d1f0918ae20c91268c174a1409845e9837a0fa2283c08324c6) (ReplayFast.packedGroup 6 0x1c7e00488a68e3b0024395471780121c7238ac0090e29085600482148dbb002451b46a588021bf20eac009039e3acc0ea80588cc713cc10f92ab259607221ffc47d07fd185e55e859d157518166658bb0847f08fc47645c197622ecc65e8bb48b7b1b742758bb4865b0884a00419782ba4d7c19686811bb6008c0cb93868b73020453c87688b0f13246ce801a8ae719cc23c88b10d4911e610c95da88b330b42ce8c70883f52d43b04383880210da1c0cfd5070240141c1900b0836103c7ae90070c5640221ffc47b07d90e161f088888707106480283819faa0fb4a9d847b20110dfe40e86810ae50dd621e8db4860f002414f839306820e543e685bd122e0aac19c9297057a287c4d9830712f2161c21c84bc8517002414543378c7e11e407f8e7886530884ba7947c864b2484af8431f86fa21ea147c8ef0f72223c34d847f0dbe198a109c69b07d90026004841e841f564c29a94ec84132ddc66c420181421d5a004c0092a2208246cd8201169e1c7c1c0871706fe1064379837305cd0806a8c8008826305cc0de81308397271c5678ae6811316e45298aa0810f158c01f92490f7620546cc87b7253e1df43d987cb2b66185c42b4009883e002404382131ac60a3c0e587831c4a3594044820f070208041048383070a0dfc0f18d790382236c01181812abe35841758b1b16422c5c5288b0f16460c9497287d72e75002610981cb00120a3c01f868f1b0e0b84ab1855f2a3e18f46ba847526d50a3e45082138396084c22c82e08427072c109800919da54ec23a8cdb2a3e0b82109c1cb2ac6022412d926b0012150c1c08d150f761df418f838504260a3c1948083010a36ec2088dae8653002468a87bb0efa011454e80a88427558c2e08e2505ce011403f801d0152506407081af2cbe084c259840508910c7e044825b24d6002402281cb07020e149bc96970f761ee43db85c10efa1fc494f83372a8a0b9cab183ff0a860384039828f063e0074a0c8213035e597a109c7290426558c29e8e25096212cc1ed8328863f0e141c0954500fe02141478de50b5e150c1ba92df2abe1a3c18f43ff87020e14054807f051e150cab14337a6f21eec3be80092d2e0f842eb8563008a544407080232a5256ccad88a871b5e36b40d78287a38e37a20e5c7830b1e00241c0838506aa072c08e82dd153601142b183ff24921ecc3dd87b90f7e1f843be888f2a22038401187792d2e56cc054807f050e369419b8605198d185e10d8616866f158c02292490f761df46d1833710ae086caa64605811201541c1837f05d651fc13085270a521814a8982cd001a00144e4807327362b323bcc2dd001234a467f864113f2346a30bd2a31b1a53fc42b8bf709ea1cc49a887a325590cde2b1804524921eec40a8d990efa1ecc3e58da3066e53fcb1d885687ff00243c181cb15365a5c2b1804524921ecc40c87e10f7e1f2c16e83550b1e0224107820107060e141bf83ff0c2e54440708411138232e467f8cfb1a06343cb7582eb0ef222640ba8edf16f127060708563008a49243dd877d2b66270403a43ff8112372c6738ddf07c20bac2e08e2928fe042429385291cb20b34088849308ce003446284c1084610b41ff8e42953700243c18cf515362a7607095109537022465f8055007e0e041c28a9b2a0e55146c08d6f2cf64a0c1f084231ae635b254dc03f1aba361caa6877f102e23c46bc4a8f892623120e5ca8f001234b465f95791ac605cc0e58d86951f352c004820f04020e142b182590f761df454786172a22038420895b3138236ba547c0090ac6352c12c87bb0efa1e0ca788201041e06041aa858f07020e145478a87050e33aca884a8faa76158c12c87b7253e1eec3be87b30f960e741bf95b310ae2a6c90c8d8d29fe3cd42ff873109ea2a3c31295a911361e9407085b926a12a6e54d8088951f158c12c87b7253e1eec3be87b30f960e74044953b10ae2a3c54dcce71aa201540918d1e951f48646c694ff1e6a17fc35f873109ea189497192f8950f00242b182590f7620546dd8d3119e2366253ec69b2539295652a900b1ece070481e480f837a3d3a1dbc3b7101e1d74409888f0cca14a49804a5594aa06fc0dd8fca94ab3e7c0de91b0949f46bc91e86e1247529267cd8fc70dc23f12521d21f08fe11cc9104a3d843a2e6a518cf63146211f4919407787c6015c03b49f98ab211ec36f866692eb0894b6a4185830a1082496c09b12ea379c9f3810d0e29244e2ff829c91f30a4447c48c990fa244a140c81d050109261d182488c57157446445bd840e16f22e6c5cd0c551d163c1874492032404496410389d6040a0d2c0dd03490d163878344938733349eb49bf8e8e1dda346c4ef0d190436390810c84bb2a1c286825c937b087c524460f8b924da21d0c3a119850a1630782848173011c05c899783aa1e0c4cb49b784561434551802322e125860a0896092330e1448c432f802a302a17ac32f05e9268e12789a292f30dfc9064967903a4f6a319c561225101ee319807a92770c5c6a643458e360d12499c81d263903be3c180ee92633dacb4b8f88925f47cc6c249138d02249a346c22528250a2e04a828a8b73086410d821d14850ab67b282ad07da11cc7df42ad88e211fc7b0416badf205ac7f28473212905ae238847f1fb503563a385f303361b34a8385c9049a)) (q (ReplayFast.packedGroup 6 0x1b7c2ac83f71ad21b7c01e870b0a0607bc0fb850126f24efc3d987b70a4e14ac3ac929f167e0f1c1e785e1000e015c4a184fa87ef103c28183f707f339246a143f78a0654641fb8e491ae10fde2818e491c8214fc66b43c9818e07b428184ff0a020f247078e6f07ee39f4238847f1cb6354cac9840f2a3214d47228e8b29da02141fc84f91c550fde0638e6f0792383c27b8e2b081e391473e8085018e07b428184ff07ee0fe46a9882d009621041de845d0a6a5e3227bc0c709ee3a2c1e48e0f09fa103c72244fd818e140c27f8501010a0fe427cc829103653dc67443f7810a140c27f83f689ef031c1e48e0f0a0613fca8c8d531cfa103c722808507ef5e0c58243c9818e39bc0f6855f018e0fdc71584f71cb6016472283c9104d0166249842d07ae3234108851d00b113de06381ed08ea1174420881311e239f21fbc0c703da39f4478880d0eb22bfc67443c988f639f2063c41907ee2bf40f68af9083a342427c8d391c065e1c41688291082206c0638df708e21172063c0c71bda140c28084f709fa0f2227bc0c709ee37b227ec05719a113de66885030a020f8c02b8d931c110fde57c81ed0a0613fc2af83f7010a209c1fc847b10621ef427b40c7a9da124c57b853d0c8e0f542f884390866031c25a44f79a2a35ea1fbcafd15f213e420e81ed19e60fdc23d8d1c87ef347428184ff0a0213f4580880d10261d6440c883d10c60fe41fb845d09ee001c2938d170db20f3c57b8d0c9603269467b4afd95f2106420e81ed1bfa157c73388271a3118c631888a695f310440f6841d1a2210646f884f91a8638ec478880d0eb22be470d8aff19ad2be657c847b11e2203441e845d1c621b6471a8af7a9da124c29e91d9204113e620c8411083a07b427f84fd09f22bdc6f8848116012bde0f6841d0822106457b855309f22bf45838af70aa613e457e8b02960b13fc27e978489f3140c27f84fd1a12344424092911a3a203440987e11032218cbc883f907ee13e467e807f0b5e06fc1468d0506460ce49868d0095ef2c245828d091a22348c2b286312522347440688131032218cbc88af719fa1b64acf4b05961213fc27e8b051be22c069488e3b1602204a584c481160f11fc7014b059606157c4134b0389fe13f4bc397971c052c060de979495fb12044134af989fe13f4478847b2e15209ebc388271ca10ede2af83b690cb1ef443244a5895a1d342524af789fe13f427b41ed9b122bdc7488cef083238542088e4b083a34acbc38819101a06d474786311052206c57f8e2f1d0607b46f083ff1cc210cc73a4af79b1233bc57e8e1515ee38bc1f08ffb15fd2bde57e8e152d2e2bdc695850316022be47254b0199de2bf470a83e51d1e160473a842d07aa3a0c249953b08de398257fc5030a02015c1f083c895fb2bf420d8d2a95fb103c741862b1c952bee2818af9a8e656344184af795ee106c70a4af795ee104c7254af78a0613fc2d983f7238a20c223bc2eb08ed133e419885508561c1c2674af580e60cb49fc8176959f1afc61745d18ba2179203ac083010a01d21b0d08b20fd07860cf836103c12b1655083d50ed2067c9744aa180b20f5a0bdc073044221b4437879524ba05ec54ec1f506592a6e50884b6950f0acc5b54a7996fe0c4c5594a51984e2baa526c4bb192d290e2ae8dc083d70a9c16140d981b211146cf874708861064ac983bd0df61bcc9968c65002a005c362947b03d63bca3cec79d1d2928de7548eb11d723a4c3158eb4944f4cb4063492d8b7a0b0a407c10b1f251e760de8ecc8c273ae44078ea4866b064419a45bd8c264f3a06cc567088611146cf938b01b107ae9e582c281b3367c2f9874701b24cb43bb83bb0ace1114221841b081e031c0f5434597562ab45d48e1d16f107ae37d87470de6066c1aa85350db20b8c77996a3068a009422780810b7a1e740f58b7f0c0a2f545268ba08b7b155411c88a4889f020410e821b14c10f66521921f07da11c481541eb925a0ab2085d16b20ba18ac8c340d983360eec2f986fb05ba1d1c3bb853526424cb42b385311b3e113c06c965f028e471c186810b0aaa1ad425d83d9095503663a386fb1b3e1bcc365819b089e0b7408e8355265a1ddc222823902764f7c22184390a3e0b0c6d580d904ea0f54458825b031a02040f585bd146e289a0f5cb7f0c0a2f540f58ba0946f13aca1a90a913aa5cb47f74a2797862e945f1973514d5287e5d88a67177e2e84b9a8bd2925b27a4b8393be87b310e41ec4009801224b250cc009233d1ace00486b28943002425049f98012385a391c0090e4516ae00485aa88670024219427d801209f208bc009022d025600480948557002415549f380123f024f1c009194d27860048c66938f00244f04585801216124a6c00912991236004848c93830024513434380120d0a4c0c009180925f60048b5889af002426b49638012258a4b0c00912c125e60048c9492e300249a34669801219a21a2c009068925a60048c1292cb002490241138012044a4aec0091851172e00485ca922f002484348ef80122862341c0090d05236e0048b56916300244f148a780123292450c00913e50186004806080b3002402c48898012260243dc00912f9134e00484d28bcb00242f247d7801225c23c1c00912d11de600489648ed300244ae472b8012245a394c00924d9) (q (ReplayFast.packedGroup 6 0x103c7fc41e188363fdc7e980451ffa0fb46a7855e807f08c40f04039807e00e40228e949063274c6fc460f97922ac418c8b9e860b56ec13783048b33089c1108aac822f568408b454b86e21662246c1512bd90b0616097770bd617cc2468021140216941b887ea891b5ddc2f985eb0582152c500843d0919152e1b8881c8583183c6de8371103a5d141608d0b127a247ca6780b324a6585c1879363270e152c37d460f9b7a15521cbca0b15822b0a1c4c151044201cc1c4434f84ee0a5a183c58f00dd035645889f8812f0354a438097003a236431b82c30b920a24a44860f106217d44aa802b256a0e5c1a7885f04ea162c183485fa5424b9c1cc89e5046e12fa1a7c70f072a0d3a1cbd487012e005446c82c30b920a24307833925ce217c3a78397097e1ca425a485f873208dcb7b4831a90e025c46c863705861724144874910624c5206ac0d50d7921066238e71189d035615188d90b92093431b958b06de035420886fd2b0520c619c86cb0ded209e20784368ba3174400842f9acd20be2409c3c12b720f9a0acc159057e10f415996e52cf901d607080750151170e5d38edf16dd056621e82bf0576111440982b32ca215f42e182730b9a163c41881591082209c41f48418bee5b545d38b6f104e3b7a418c44510260aec2fb858f057e0d54418883f2daa3b7c5d3483f97ce4eac5d4483186aa0afc21e82bb088a204c159967d0bee163c41f96d518024e6c4188b12907f30449d58c02904f1c6c2fb8023057e49f492a9495250e2d7c413893490270aec1398023154603d407880f7087a210441f95190566204a41fc721107e34f4487821490830afc4188e24907f34f41874831887a09cc15f80f5056616a4b2888132a3234f45a78829938a243a24bc497096d209e0408aa32afe2e9c55c939b2d7200a41898ec516822e0a40dcbb72b022ee2409c0f50afa0afc95f85c30841203647081bfa31e09d205cc0b924d5037e02e80de817318e431d8443057e008435881bf154a004c00e80c90172263a405c43b2eea49aa0bcca7114ba05e453647c387fe54ea3b2c7b90a561d92291c0372dbd13b602088730f761e3c3d9883d19f2148c276928e8f6324f444447a9955e2eec5bd8e6b176d1dae844907d07c23b4205cc17d02fe1de401087450172017448e470b9d3e3cdc7658f490c563d12323c239136517c649589010975157e2af8ea28bc3250498186fc8bbf5c1c5214375a3c60dd228ad05922f245f47c7862b22d10c7e25f928a848b0a44122891a800f001c18f4503800e177a280c00715110bd600382f489ff001c97044fd800e50ba27cc0071aed13de00392748997001c6fd445d800e566220fc00729b907e600381f8882b001c3b5440d800e1ea21fcc00711090fde00387b0879f1554bad430d86e20b9a079c0f306190f263a1840c86df17ac2f88581138d0b967b18a3107fe40ca0dfc2b50f8505e639c8a3f044a053c18b81bf02f221b428a82e514e60dbc040937514cd0dbe3a4836f0462359c53584e314cd0b9633983c882f3001c0df8673062e053c39c82250f2a1fa40bc8761023a0b14172836d06d60d7c15e82b114e6020452f8a6f14b64aac35f8871063d06fe18b814f044a29841e78a7307ee10543ca83f902f202040df944c882b298440192a487f30c5c0a787950fd205e408e8371083d0fde18b814f10164d74809835510da04743f4841e879f19cc18b82250793105453343c7878e31fc59d84f518d90f1e81b8c1f18e50eae0378ef8822f074c08b41f7977a29cc0398abe83df0f9407541ed8ba609d2063c1a10466077a02cc439175d001e00381ef1a3a001c0f781f719e6031c693805903da11fc42f840f1a2107de00381ef19ee32ec00381ef00b2546469180c71a4e103c688978913be20c20f7c41b00b3001c06381ed03de01646848e0f1ad207dc3d9941483ef206420997891be101660fb81ef018e07b423d84751cce39f472a8d7b282a1ecc3ac881915fe5e2471180591c7507de0f781ed0756157c01c81f70772205c3de941483ef031c0f68d7b03ee360a1d5c1ed018e383c701885f1be2001c2098d0883df33440f681ef08f633820f7c3ab018e0f2473e8d7b008a07bc1e343c99982031c0f6804503ee33a21d5c1ed000e347423d83ab008a33da1e3c4131c7507de2af81f6875707b42af8007018e349c68e81f789965e2a0f7d5972f11001e0f7800703da0f2401f85590772204c431978b102e1ef49bc8d7a800f07bc1e481ed03ee0eac2078007023a0f3a003c1f70756103c71d83c7000e38d21e7cd711c76350cbc5886510e50f1e0fb81ef079207b41e38e3108ba20fc430978b1c750f1e20783ab83ee37c40f783c9018e07b42818e030dbe5e2c431888b1a4a36a41d58513137e100464543ab9926100464241f783de07b41e4850328e620b4431978b15f635ea0f7c3c903da140c0f783ab1cce07dc70143ab878e07bc0f683c90ab2027c0638e03007e22bc72a8e03084201647118ce107c20eac57f43c783de0f2428181f79af64de43d9881928e6103c71d41ef83da0f242ac85030dbe11ec238847f03de001c6fb840f1c9238c20f7c47b0dbe15642818dfd081e392471a4007879207b436f8559013e140c00381ef03ee103c1fc41f78a06103cac9853529da392470d41ef818e37b402c8420800f) (ReplayFast.packedGroup 6 0x11e618b8478863f130494b96a3063d1336040868b0cfe2e145f6814f062e13345d48a3d10061e5448a8bd2899b1a2c5c2867f01020db426692e717cd13365f68317029e32cc9ba8bd2843b02045f784f5175208745cb837326a21344708425f858a0b447088b9683e326544c8867706be2e5a069d701126a0d5406941ab863207c2069cba901022ee40d5820501a62aec9e281f186262fb412f8b8483571b2c5d495e5170a0c5481d8bec81a72ea43a08bb9040e06ac5f184e71246041c4368869109a21544e08bdb17a607c426680d3077e0fc45c283dd0e420f0421b8bc6938357f45c2831517da1d0c481498987260b0a4c0c41f1121191e978920b0c8d252e45d94510535237646e81f51295040e08187050919248649085e48f6300843d8493b82825d0a01ac035214102ee05d81f325120aba444d2f10e552216999942c90c710b42104829a6da0122409cb6316ea0d645b2462da05a351c1ec45538aba4a8a291c55314f90aae14f82aa80fb045403e4045808a148a2e6c62d0b9916ae10388128a4315942d54247848e1482413d1c713010cbe40e89cc804f009c19745018c3a140240dc5f313c11b7640e8db689af135c36e481383f627023ccc6d318d21792184c2d10611127e1b9833d05c501f624f8b4b00f91e168239392865301ccbfd81f506511d5e21c97748ea30d54973472f897e1c7611b96cc8e33012c4fc46b5812259c2076c0c11a0e06642c780ed10d11a9606082270e7e5ce476f87ff0b1e03b696780ed04e91a5e2ff87810f0e4b3c44d891304b61e6222ec65b0d7e19c422e46898e9a2622329c6810b521c722e0ca73157e2ef45f78c2117e115a63a685a90a1500e601c8e1f1d8600cc7b74403880610da2a3c7430a8e1c522b1c3a7174d0f2e01083cb089112ae255852e8a2b2e0c49d8be8899f1cec39b8ba888a72f7455e8a7117760e245e441898c5641b20a3c147046e0e64389875125ce008c40e818724160624964815b08a653a474683fd87fa1122229c23725921c4ca1c920b030e008c8fc804b089224dc1fec405086d0f2e06b8826828f08dc1cc870f0ea24b9c3cf80230562482c97881892532056c9b3814706a228641704147879609d40b5814705110f2e6ad814792e625dc5318bb71772051c5b343858d3657521b7c5812b410d3698981ff25ce008441a836f26850a1e0fe820d24a627e2131c9b700b62cc20a3c7850331012677f8147079645ec024915320b2158c93987bb102a00dc8bc855f22fd051e1e5917b0c7241647c7803304e642e402a8147012e43ac0418263052210642089169012e43ac82c91530ac63454ad987b301c22064a8793a7192e37fa0a3d059069a454cb4b8f8f079645ec13990b9050e038c070905922fa4de43db929f0f6620642ae80550c72090c01991531cba0e741f0915f028e45a42d9808510c618aca3992a71c8e0ff43ab818f0bfa499422984cf1121051e35a8581199210b46f484490026007c91594c3028e45e404081bd03c10a1e82c8f8f22fa4de43dd877d0aba00cc1e5917b2dd654a40b69169081e454c72e83852b62049c8af81af050e07821e5c3cb20b215a4b4b834d22a50f2e5fa90b920b200dc2b4917d0d6a0f8c1f2851522be454c8b497750796108c38c8f8e8ad310648a983e524a114561f292b8895719b435c86530e5e0fdc96b434d881e106c28a43498d4a11220e8c1d103ae0852180c4ad298506c60228ce48087010c020830082d714ec72740318c7254642b382e705c6093c018835f067a0b642f281590ad100c6a8c82e305ce1aac3548639081e106420d8567075a163c13983bd0026005400b89e3133220a434b87d705b617dc0ac8d3302d612c425684ab089234f44a08b5f006202043ce881b137a01cc1a4416b8c7a0d540d884b7087259442e082b1035e287c156816b1392020c042834d149506c67ac868f02da48acba1820b03620dcc344816b070e2834128469785c626649e995bb061e12dc69e84450872170604085c114ce28fc534869714d5170604085c1110a2f4c5df8bb1179a030c409488581020ab497581271562038c55d8aaf156a204e2fe88128b8328dc2e0807315662adc65e8ab490530b8c12789cb09b614f410288288693296c536834914dd1e7655d8a3f154e341c55c41b19eb202045af888903621e74851909320b605cc4428e128363539c91f9117244e39fc0d88fcc9367179438fc71f1991253e9a28ac91dbe2bc2494d5c116e5247e1be85ff09ed24760c18080840300ec09182009237539443941df9d66077a480c5e5199113b67c88f8d1f2e13b47b5486190c245d208cc1192c250e8e3958274806b3b347ef80352126428c84f908f209a49c484283a301fe18fc2b8808b048e253a430d00110c24622470d40b272522beb4f8c0091170b0c13985448417080c1058bd091130fb4a738fde910b15842ac90a0816302c4048808d12591b4e36985e48a0f4bdc93f89a088c30cf41b941b7a3e624a20d8c0ff074616d42ae8083007a492496e93bf08c213ec3d987bb0f6e030439887cb1a3e1df428394ff2a061afc0de81b703621bac461878703f2014c07548658e1e3552431c55d07d121868c184ed20bd217e830918508363e5c207916f083218ac8c441e19ffa07847fb87c31fa507860f08f5b1fa63ff420c90010c56)))) (q (q (ReplayFast.packedGroup 6 0x2f12083c493020d139e2e784c9145e120423f9601099234ec51744cd8ace35fa247c021078a0dc481d448d8e0611221e2c6c70d8a0f1223cc4791dda3bc223cc3e107ca44aa228caad147e1e4c558444d8d2a15bc6d04319863230fa1eeca93148e0c6454143d788722efa1eac35d0d490c7e33d865085ff29e45d042b9974e36cc5f5409996fa02645e4425f950229141898a76848f266c68a94d5202d08ee4b6895f0626241a10ec1910d7e13fa0f8c74f2ee507be2ae96f483574d149988c452f7231820afc81d1655055600e815510a1041e1ea83d70a7a4df2081c5811a81033e1b8979881570d94168963f248e0ae201fc03f157602ac5ed80cf17ce0344338810317de2f4c34686290cb61adc4368ba9170a213429b94b7091a2e5c2258be3130e020443293a882072f4c068803f157602ac5ed862917521d241b69357007e2aec06880ab17b618a45d480cf17ce2f8c469864d172d03465f680d30e9e041c5f780d113262e5a068c10717de2fb4081808101a61d3c0558bdb007e2aec0678be702a20644068836d03562f4cbd5815e81a32fb4081808103220de40838bef01a61d3c0558bdb007e2aec0678be7044a0544b7e88ed06da29bc0fd81ab26f6490c43688690186213442a8bc7278203445f141ab89ce057e37b86c917c5041e5f681030102034c01f8abb019e2f9c39992ab09e621a443587f30f42228c083819106b61afc70889871e16503c31392790c82199466a92a2820f02ac5ed92ab10da2134399874f172e0d7c29b823b170a29bc1bd85ef08960ac40558bdb007e2aec0a88b710182556c5f192d3250d040ebae80d3807e2aec0678be71752034c41f87ad06aa0b041898bef170a0d641bf8b9681a7033c5f3808101a613c45e940d3975202ac5ed934501a6041a067c0cf177103460818bd2819f00fc55d80ab17b6111421c8a6f07122f1a01fc0cf0102060c0a0803f107e0d54991403f819e02041b580cf01021e7c5f6818317ce05045e980ab17b600fcab78b970342234c5f140cf804629bc10d8bd301562f6c4ca80d117de057c6cf874724562ea421c8bb917da2f1c06183c105fe2e14b0a91f3019e2f8c232844d09d647c2067c0cf08221dda0afcbd31b2e02ac5ed8be7035e2ea441f80d31b2103460558bdb01a22f9c955886d10ea21344048db3175206ac5f6815f02ae2e1425a929883574aac43a88091b662ea40118a6f03e21e7a0afc0ab17b62f4c5f38e2d17c619c432d848f130e112ca638b9681a302ac5ed80d102be2ea46d98803109a10e49158bc717da577c5dc415f977248ac5f6875117a602ac5ed80d1004629bc3388439178e524c06183c11096213c451883713521c1c21540d197a613d40558bdb02ae2e140cb8bed0cb62ee421c8bc723e60f0490140ab81a22f9c0558dab157503460af8bd301a2020427881ab03de2ea410e8bed2da24d645c283dd172d08760558abb09625e9a0f7c15f0156365c55d41ab89e2057c0558abb0d1619fc5c28bed2da2365c5d4415f97de057c2778bd282bf2f4c5f780d101021ccc0558abb004629bc114815f17721464434886f10ea1fcc92e88091b662ea411b81f104be1e7c5c28bed0ce6196c99c8181056204745b88845018207ba068c0ab157605040af9318815706ac53780ab17ce03446598bed044a2ee4039942d27fa21bc5c2925d270203ac0608b70835706ac15d8ba8835702ac5f380d111722fb2068c16d043a02ac5f380d105762ea412382c11c0a2fbc0b481ab172e0d649b78bd2848f1eb45f340d1977229bc03980ab17ce087406887ad09222ea46de8bee81a302ac5378be71772089410e816d05822fbc3998b3510de4974bae832d17520304baf8b8527022dc2055c21d08a22ea4111821d03362fbc5e980ab06b22e5c0688bed0632196c658867308f10346180821c815708740cd8bef0e6a088c1c78803100222b445180ab048e0344a618bec848f02ac10e819b17de1cd4111838f1002228c40188ad095a2fb4068c3190c6902ae10e819b17de1cd4111838f0ffe4b3c40188ad046626542748be3034210e41808bc717da0c6432d96350d461b0c382866d0cde2e1437481690aa20854123942116e203440558a6e843b020418f8bef099a2ea410e8b850626593c5e9421d863e2fbc04084cd175236cc3ff87f3100e1e945e995fd04391336266831f17de0204973835506be2e5c0c885ed170a097c3fc87a50c4e2f4a2f6c4cd0bda12945f645ed863e2fbc0408d6b17a513365f384cd17a5097e12f9296899b020418f8bef09e60864346812710da21ac3ca87a126a22e5c0408127063e2fbc10c853706be2e140a789b902ee2fb48818a6f00e62ee218fc081099a0c7c2f68ba92e9a0db4b7e834d0df517b62528be717a636449ad8313172e11e6afe8b84863f0c7c5e940ab81562ee218fc31f17ce2fb404081270cee2e1418b84790f2a200c51e85ec8cef0c7c5f3874717da133404087cf1b3e2ea446884eb0cee2f8a468d6bb11a11f3e36595e52bc623a438a81a72dcd19de0b48bed01020c7c5f38747099a1b2438a85f70e4e29bc9c0830f16e2096c45d92cf0ffe367c5d48319147917b66cf8ba8863f2fb4266808102da14345e981270bda21b443a879510124a945d4874906da11e45c295bb073207ec18f82b117c61b249e0894d0f9d) (ReplayFast.packedGroup 6 0x640408d3d169e034c15f84190ace09cc4e29777121e00c47124019888a0b9c1aa82bb05660afc01f843d0046131c00c858f006b170c9d589252da900660d7844501a60b9c15d84190046006401a837306760b8a01aca27097d006601182bb098e06bc22280d301ee03c415f803f083210f410a84970032289c2ab84bd081206aa00cc40f0046034c22280f701e2085424b84db05ce0aec13a8061087a5dd420c80191832106c1598f59057e274c24f883116be06fc01a907b24921a3c3dd8f730efa01d20b2c6711c41034e02480190836103c20c816505760acc0d596ab2e96160c00c843d088a008c15f80d32552001c9684583a42a48cc7e3862b213905962c181652a321064340963d0ace0f242d2843d125e006420d840f088a038458c89cb041621222c1c6b102cb0aec0118445087a47cc497841b081e0afc35b858f0ace21dc0b58583056647d48dc8165029208140fe820d2a6e008c15f82d105120274788803f0c1e24a40ef873d180e17f455186128d6f008c21e892f056654dc13a825b106d184e6168bdc8ac70afc01f41ab8046155200cc1ab0032106421e84450046038425f85628357006435886b70c2600642228023096e27941dd85390a6a14cc20d840f087a03c407b81ab0e2e1c649e4875b08d6102492a81d112222d3235bc0190832289a309d5930357106c21e8023057606ac0f2895106aa0acc30993ab0d6e39348ae97b917fd1ade01182bf28ea31847388c568c27106c0f28355087a111401182bf007e13665d3842704462ae2213c89f11c106ae04082bb0046111455188650836103c20c843d057e184c52a835505660dcc9d9842727562cbc0d5903d0e0e05cc9c88ada884f106c20c8613057621942228023084e5c6435b8ad8884f106c20c8a5506aa111415f842718f64fec60444278836106452a835505760064432843d088a13648f98c2b27f6109c60646b782e640f226cd5b50c2620fc0de902280330aec20d840f0832111401180e1117a006425e923924263f1484d85610f19006645e82b301ee03c4432841b0832111401193772a3212dc00c89f109825aac26c81e512a20d5435b88af15d513662228023096e54642078eaf11a22c6426c48d18046111455180f701e2163c15f8b5f0d6e253c5d048bd84e654644328445004656ec1738355255222be01182bf007e163c310873d1136227443888092aca4e9455648658836103c20c88650ace3c148b68f950066564c7ca80e1115d2196432868f0832111401184bf1051219620d840f083210f40708f0522da3e5401988af2a32564c8c3854f00ee219413a48af810a460c8c481e1037a029c3be87bb10e6417a432d77522c921564578c40909717f42ff8c0e907f48ec1f19200906f008c15f803f1252183c0658ddd2e621f745ee88392fed20be703890c899f1cfc2678baa8ac709d4bba8dd485270afc01f8edd0526158a400c1db25cd0e36039838c86030aec18047f9a93622f41b2965e8f9f0a94138479383b609f22c1c5670b0633223c0c56719911c162bc84f68afb15fc2be88ef2e4d1bfe4a0966e8d271a4c34c869b09ed1446041944f1b190bc676d8080800f1cf436d86df0dc214449d5886910e22e7c5bc8b65259e001c1788ddc8aaf2fec77c84590aae2e9a374cbbd171a3c2c5db4557ad92381c5fd45038a06226a294c55708ae14a433246c785ce0b8c1af951c89831d0c26046c5a496567a361c63b0ea919f623482e08807100c173450b808a4922201c63925ce440c224879f225a0b843a7839903fe07f48e3965f103a09cc2d4848308061aa425b879912fa183469989b11c01100eb7286af0a1619f420146b78f060f62033c205040e019a352c55500911a8639e85ff0c4a369cb6a40b5845608bc21e80b50d421a8e1aa93051da91a8639a838f100a225c76f92650bfa2b1a346cecb1e925c1474f467b9122499233bd0532a76450a337c5fd258a4f1a021c0431fad19b65738127168906b6458813b035918d69b284b88c5317fc39b86248c4f54ec75f4441888240b408882e488571b2c1b3903a860308fc5e8803f08562acc53382b116d603040cc886f24ba0cb45d841c381c6070a11fc23f08562acc533830108722ec45e68389177d08fe5338bb108562acc040821925ce0d7c11f803f00e610e45eb873117222efc1bc81910bfa030c1c492cd179a1e04256892f083e105402482f316fd10ae215891d007e189c3258dbd193a299c5eb8b9117a21afc11482b116d617fcbf2819716fe0dec2588b35179a21a433c83f68c4f0204215c42b1b2e2f5a260d6e50d5e5aac2a3932c885748ac01f874f05622dac2159207172110ae2ff81970e62064435f890317a2087c5bf8a67179a030480144298ce60c5c350438d845255941c68a24847b5304122415985da1052014ca8700462e8431c858f00522b7c5768ae311f6032c44d8871107223d49cb8aeb047a2ba2014cbb1174218e40148c8702b2111464d415984462a1c01187410f5a595c51a9365192100a65d0822302b22a1c011858f11f617fc76f889b112200a4b6a8839259e0c4c31380cb085210ac9cb94211bba0efc45487c7105e54b422284c114a22844647462786aa207461183ef06fe4b5211ec74d095a08f22f6c6ff0e0e18922e7c999084913ee03984fa8adf5ad404044ffa7da)) (q (ReplayFast.packedGroup 6 0x57c41fe88a481e31aec27e40e18ac207ba069c14b029a1d9a067c19103f102d699d8f2f0e01029e388849512d101deadd84691e5d01d6add846928f24c4201acca31e5900a625e80488033163c4ba40078aca169435483428007001c01a82770006008c22282bb15460afc01f802900322eac5ce859d05661a845b24029857e00fc22280231e22155a00cc8f510d24b3c00182bf007e001c011844505762a8c2ab8007006a09dc15d8023056624a4a10843d0c1d001e01a88d904ee09340018023088a0aec55180070e4e0afc03a802900325e9c2d48c5b08561bec335893906aa01dc01f92a92526034ca5093ab2bba21a43f9886d109a2e2c5bc8ba327aa51149f285ef174a0efc5cf844b081501de0038075009100d60018023088a0aec55182bf056600d42eb803f00ee155c788915d125101de011800705761c9c03a802900925aac11d854680e35af43104035800e00d403a932d2f4d00d601a80030046111415d8aa3057e00fc2aa8556806b0aec0038727000623a4014843d0046111455182bf007e02042ab95370c1e3c44aee85fd10ea30b44048b991a922eaa014c87d07dd006600380750d61001e15d82bf007e10f4222800300323b140038023154600a45988c5f186e310456c87310bfa188c44d889d10720acc01a8c0110aa032ca1197f704b60fc46288311183a132c0c993b318a900a622282b3084d00660038003004611145518563003210f40388029010101c6bdc8bca805313cc1ae87848033008c2228aa3087a5ee45cf40078ac600a40018023088a001c5d68abf11724af49d5807717e1001e001808100e20afc01488eb0566008c2228aa300324aac279886910ea4b3c41988091b662ab45b285ff087a5b545cf8f4d2cae37741df83df1746096c18395bb000e2e84093884480e300a400180811d5601c49f58b9c80ef0d542dc837f25a101c60148003088a3aac61e83c7268900a62228bb70ac6111421e80030566008c5518019005247cc762808116de0ae45e285c3100e163c41c801b2fee0dccafe8bd88053158c222843d00063b14159802315460384125808116de0ae45d38ab917062fac5e285c31006201c0a785db0b3a1e5441c88ff00e201dc9f64003845e03d40018023014e0b0415f8119087a175c15d82b3005200fc01a8225280900d62228023174e06dc26c402981ea000c01180a70582175c15d80f68007008c05382c100060aec01480d303563b52014c2b3019e000c01180a705821c2415d8019088a0afc01f8aad15722afc06980b50dc2163c2dd4003819e03d401180a7058206bc00c80e1045610f4014803500061dfc3be88170f76254c01c909d20ee157c84b4035857e00fc15980f50032111401a858f14922fac4258974806b3e944ff96971ee100a6115843d103a0aec01180a70582111425f802905661a1c01a80ab01e100d62228e73057e00fc00c802304964b444758225275613bc01a8b9f16ca06fc2c780cb050e006a078c0290046111411580f52952033c15d80a7058208bc0f1974512ce0684685824f0566082c1014029888a008c11580f5097e10f440e80f10576029c160822f00320afc149813d028a00a410a87f70342067496a842111920acc71e824b2fa208941df803f10264b4410585fd1abd0a4e11585e6850f11141df91f32c0a092a115c35501ea0aec01180a70582006422282bf087a10841f882b304560a1c11293ab0a322e7cb698b64850f08ac5d38b6f178a088c42e838e849f11149d5824b80464aa2115c8eb174e1cd439f8ca88407080c21e8445174e2b3c112946d000f0afc003803e8407008c96841ab81ea08bc1b2881d01e21fdc0149498819f029c0d58023058208bc07a8119019e0aec1598445174e06dc1118445057e00fc44f8b6e836f3af45f540cf845e03d408c81ab0576008c05382c1057e23ac11282b304060d5440e81e303ca0674759956510d220cc0db80cf007d06de07a822501e20aec01182c10626006415f843d08424b540db83f12f72508c5fc4203a75606ac15982bb057e00fc1129391037f17f42ff843d17fd06ae07a82bb0046029c16080f682330d9498240f7845e111401182bf007e2ab455c82b304562a9c351889e81a7111401192b0814f0aec1598445057e00fc0118edd27e617fc053801907560efc06982250f5a57744348833087a3d32069c2bf007e008c2228edd174e24344038839087a13fa053c58f12ea0e945d3407580ea029c13a40cfa2ba2d92053c7430e4e179435480230b4a16a41e289171266093c06782e280eb01d41258727078a179203ac743088a008c5524029887a11140a28023096e058c03f84bf092e06bc07a82bb00320afc0708075005200e414383710c0641d4391818b24921eec3be80a704060fca03ac023088a12dc0b48499035e052408e80f50032038422a8075163e56c48394075857611140119293052500662228023087a103c20d80d3003254640259593097e14cc29c84b701e203dc38c8075050e2d343fc827480eb14e429a8215033a04641c889d08033111406982e706aa0aec20d82b3057e00fc21e8023003202045a78d3d12a227740c680752d2609d4bba82e3058a2a6c487951d0356150c29a8e0113ae1354a5093ab275e4aa45c18549172906ae171890f2a3a150c29a8e0113ae088c26a40758836) (q (ReplayFast.packedGroup 6 0x5e60e891c6808b089c15f4043836201140214003800605e2126c0030499078e001892c80cf000c0f140218042019a228c00308a108fe001823e87bb000c1ee46ad80062a42260c02109810f1601083c4891f000c24740ab804202aa351c00313f51a2e01089208d0b000c4c4468380421e6212fc00304bd19ae010890a8cbf000c3d845478042151a329c0210ca5114e00184528ad300842b4463f80061ad21e5c00307950ff600183fc8b83000c2e042638006098a31dc0030f39077e01081de8c5f008436945078006141a309c00311150d36001834c8693000c1a446118006543a06fc00301bd174601085d083ef000c0fb460b80064d0a227c003089d07ae00181ea879300841e446098042263a044c00301110c9601083248c07008475941d5804207520d1c021034517be00193868bcf000c4414521804214822d3c0030b4d178e0108e8c8b87008450045bb8006182215bc003056d06e600181b88b47000c54645958042206a2c4c0211db1158e00195828aa300844ed454d804222aa2a5c00328650976001825c8a93000c4de45438006507a2a0c003285114e600192608a33000c4134505804228a227fc0210d0913f600187aa81af008406b44e980422582271c0210e49136600192f6880f008420344d5800649a2263c02114f512ae00189d4892f000c94d4495800649ba064c003019112360108682891700846f944798042276209cc021027111a601088a08897000c4fb405b8006016a1b4c00306d1004601080108893008449f4445804224f221ec021126d10ae0018a52884f000c520440b8042249a204c0210c210fce001955082c700840b142c380060b0a1f7c00308910906001824087bf000c471402f804200ba1edc00314cd0f1e0018a728773000c53643ab800628fa1d2c00314c10e8e0018a7086ff000c52e43718006297a1aec0210a990d0e0018a5a8633000c53243118006298a184c00315290c1e0018a688583000c53a42bf8006295a15dc00315090ae60018a588043000c01042b399120c6457140cf86f2033a0c4cec10566062478442b39e323b0479c8f12853b14ac1dc86570bc506860d0803e8313106c20c840f1d323c5c0c48f12852746acb88428d8c6e18e420d81a10db218644059073256e28120d5c4792246447c1f18eea82cb196c0b241a1888606ac149838703421eb45db4255a0ba5a5c8ab41ab8c7209d412d844304aa10ec0d582bf176e2ebc5318741110908961128c7718da13a463f4255851a0af461b8c3d10fe0afc15e8a7f045206ac31c843b1862181c0608c3d282621a4967825505390a361468293857a2e72146c54b051a18e41498b3b166e2ce4271854126890a4e31c828d0a822edcb439344851b18dc3a58776850f13bc5b5424f89624b22126c63708724d0a125c35d179508260a7820884772b2c173422f83b603ba115c5d90955089663c8c6a801f41a4007841b1ed9003e115803d013e3b0420c840f20de419483585510b660894ac9853520e21bec36f800f18e608bc2389067022211ac6d887e70a09003e1f1906329da419c74484710c7e20b4007888f0b2a197a117c6df0b66021459e8c7309d63714465422baa3208961c0811d05cd080e9d989c31bce519a0c4c62b1e1900f601e83810312464c8d7847d0405071e11380708313062420c91b28313106c8d78f9d081e06248d2403da0da071c01e91af083208948c941c7838e106c8c941c7875a071c836422593ea54ea101d53b20d900f67ce811d20da46cc01e840f2326071ea9d89f5235d00f69bc87b7253e1eec3be87b31032157401e91a50c5602142d995292a5651cc95385e32efa086c0c985fd038e1e8c93241ef862a2e020f3c255026d078e0108a29279203220dfc6bf135106de001816103420b0a0b0c291033a3c540df816b02c206dc0aec26702ba02bc50983090e420a34a4841619e2a099c0df82b32702068400e81e702c253a424641bf8b463c520dbcae102c33c54a9b826702c2057405782390e4206dc00a8095277906de057872104ce057418481b725f506765b395371e2a099c0ae80af06121c8497d819d036f0a340b58274833b3c5405787210a1a284c0d082b3270200740ce83fc83570ad45b341a188863c54a9b81a11ce60574ad196cf1d565794b3f41a1887606840d58f152702122cadd825b15ba37743ee887111ea06da0d5cf1503424e0424582bf187610ec0d581b788862b820d0cf1527020afc6d581a118762ff461b843b035729fcadd825b186237743ee88711d09068678a81a10d1618ec3178715087647cc50886c91d5639920d0c1692b45067646683db0b124f4a0adcf31029b59d41f29600829706f423f860b10e5046668a8251133600f47d44113883a2c7a086c10304e903de18994b881eb008c0bf810c804703dc9af922b0046112420780f5021a564ca8c85310226081c06e83a28227546425895f1287210da086c04b26ee1ac207ac187096203d40c0815b1c4d03d69158023081e112407b89b5086e1c6c258802101ea204499284df0f0503de07b804b2a321ac4258810f2be248ac0119439079503de0c3841927e2044c07b974b0f924d8207bd3f1081e12c408981810f9200c4011922b089204340ad95f10d5a10dc3a783db0a7a0b6c0e6892c81eb008c9159325096214c42b383bb11b6) (ReplayFast.packedGroup 6 0x2b5c3538ad487af2bbc56986a715c90f461728ab282a302fc28840d1944e2794af88546819b13041e8848f08560ea425680d1019a2cb41c48439165103362568439091e0da41aa80cd24ba20149d78b5107122d0a066c07306d20d5447f848f259a216c58e8b11168e0334b11823c81a30ea41e88073091e10ac1b483550d1e05441eb812707fa0cb40fa80d12d8a4e3c9d843fda4ba20149d7803e87af00fcb9a83d682a3054406183a908722e7a0a8c3a9095a0f440a881270e0105460bd815117450f4631c8637144d05de0398a9d02ed0ede1f7840f0df90ea601583c886eb4e6c5d343698e860f1437b434d82e2490a180c2bd06010d264f790ea837f0d6c0df43458c32133a086c63702190c1631b872285331b7401540a78e42029a138c5d7183108b631b86f8844b05043a2421f8c6e4aea102cc97005500e601c86fa83fb27a443041fb8bca20320f8c35524a907961a283a482f7088457a416991de0f220b3c3170ae5057e31b854c82ab5edc300410d8d9a00aa081c17329e9036e0398490819b169432940678282182202dc55d26f21d949df4035819a0ff2015c637007200ac39184190056019c01c805b010200d42588aa503e21cb41b4938101b61034249810317a22ae45f58ba72552593a081c03900ce020431b803f020605ec2f38efc8207125c968941117422ab4093838c81b74a4c781403580ce020401a807b843e086c1dc40358072019c46b8637007e175c03d8bb1176e2eec5de865b006901ee01c806711ae18dc2eb807b17a234dc5f48beb0cb648f203dc03f195a577499f915d2d8e21ac383859d11462dcc5f886ed05623b82015c63700b601ec10680392e4e00acacf85f501b63324827861281b700e431b802b2e3e590402d807b2e4e05a40b3820d03fa081413a82710562182c25086b10ea901ee02d81032ee2361403d84a90e421ad406d827482070554086802b0b1a019412d80670072016c31b85d72c82040c1618271259257f4182872d007e0204a1283a90a920a642ff8e692bae0ee2081c0390c6e17d4081805b05621d544ae849d0c5a057a086c1550219057e03380392f2607ea0aac03900b618dc33f86b10d5e15941398c4b2b3e17d41b486ff0a89019e31b815505860dac579870f0e225d7411880392042016c0af8417016e02cc03394fd2cca058c23584bf094d057e01c863720420554161975d06d62bcc388823100b6077425f94fd24a61f9cade4155812e18dc02d815f054e0a942088419083a0fbc305893b24460f4c30181e506aa0dac0aa8959045a00e431b972700b6101c12e85d705c6046c2128224845b016c31b83ef07a610640aa8445083a24ec0f2836b04ba0d5401c85d70056124c21293d1044b2f449d5884082bf478c35a40398072016c36585eb0be624ac4a44039869208b43a185eb00b617cc27183752876040c13a841d0e2618dc0af82c3054a016c2f585f309c61d0c13583b70c160d7431e86f1053e1b3c13982e1021e564c49586d9007208944ac9395069a3d0c09f879720ea3c541f28cc5232e282459f434da5fe5bfc33b42258bd617cc31b815f058609ac1ae86f1053e1b3cac9874300b624ac0a28225097e18b41a643b7aeea5ba42514375845a1bc42f585f30c6e057c161837504d65874170437582be0dd21a6d2ff2dfe451a1a4c22d0de20b9a116c5eb0be6016c246863702be0b0c30a856282bf0db498981ff0c6e1d242f9805b02be20d430583d107dd0696b7d97d480b7016c31b9021034908960a1804c83f71ac45af86b6834b07ec23281a500b607ec31b8225096a12dc347874f2eba0c04903823716be1acc334802302b60d247a1803720e9089620c83b700b60d340fd8449045a18b402d81fb1566098c11284fd144201cca9d8f2088932d7c1a543b7834a18dc3168300869b159431b97271991069631b81a505850d2e8168262834b18dc20883ef012e06921a4c3492d2e427c83a83b721450d2683c91df2baa46f2120c4250d0d055605b834a80b7016c37786f10ac618dc1b683670586037430a860b02aa161202dc5630d5a18dc02d88350c162334086405b8d5a17cc2f586370b861fac41a85810c15011602d804483f707ec139837503f618dc12088a706920db4359434983f6159431b82410afa1124453858920423fd4af0424183f61594139863727fe090420185a50a4211a422487eb0d8a171ca2986128483159431b816b0bea0d341ba41fb869209042e2863720421044af0870f0e360e644bc81fb09b5171636487490ded09061a4836d0c6e408412085c50b8e57821d4c6e90101090631b972706920ac42fa86b5048212d401543498c6e0b0c13a88cd0691098e1d49096808b26dc02282628e030c045d046bb96b617ba120d5f10c6e0b0c5ad81f104ea233406d422d8306050411696cc83af05fc1c981d7048117262b2863704e6325c16185c9196a05ac35d86cd2dd917262b485c90a8a07fcbff46d39282184235dc6371356255235bc24d17a91ad631b83ee8d5b18dc0ff80dd26260b0a1bac63707de025c1ba44d1979e3e3a126d1792cba48ba06dc637049a036c305440d8c6e0fbc126c61501ba0932101c09b040505ee12e95dd0d5a05ec55942bfaaea21b43f48739062e053c3b084d1299101deadd899d00ee12ea109c21303c106c61be80c10819))))) (q (q (q (ReplayFast.packedGroup 6 0xbc07a4023805e008a11fc02f047d0c6601786a2862b00bc342403f805e00fa181c02f079500d6017803485e300bc2e042df805e18ea058c02f0161079601781e483d700bc0f542c3805e185a15ec02f0c090ade01785ee856b00bc2d642af805e10ca14bc02f2e1d0a3601785a684e300bc2dd4259805e27ca116c02f056d06e601781b8844f00bc2d1421f805e34da101c02f1c49079e01789c483b300bc47541d3805e0b0a0e5c02f07dd07060178b5c837b1b7c465852b17e506ee060822109f104b6072945e822b17541ae40f9818202f46c540cb94560dca05fd18707c6459205cc9eb1d9902de2c082ae811702fc0754085893e3174324837280cf0f1c1b883590749018619f8214805f18640d0843b056a0af4017863900ce01841a1831924d6096c6ee87dd10e220e49f697f707c60c1c0d888f5077236ac8f784d480c30ad40308067010a1eb4045408588760ad40308b690186019c31c8085016e2a9c1c4832d16da49748f7886f11ea2dba05bc085087649acbba82b500c22da40cb833116c22db4a66808b88862dba042c43b056a01845b480c300ce089c15e802f16e624a439d869b062a2d84808844301022dbc9d584631bb207040dd83e5108a2daa030c06708760214030844309c22f12030c43b010a01845e58073156200bc1f18067044e0af4935825b2eea022c5be80b7178236ac1988bc501321eb205bcbcb0e6a15049f1867902ae213c42987db0fda202414b8303071e36cc13b82c506aa0bc496a408ba022110c040941117890186042843b00e62ac42a08067057a001c030808b013249ac12d8443178a52ec9d5886906aa0d5c967834f265d022e21d87ad08862f12042c02f01160f8c9f6883b0fbe02146ee408b8c0e019c42c808584b649aa033c43b056a0af40178b9f16ca0e942218ba704520214959925d10de019a042c3a504520f8c9f6883310d2019e59a8bad1d0a001c5d54061851a24ea017c43b00c218640d0802f0c7249acbba8f75083641ca030d26b2eea018430c81a1005e18e415e8ecf20e600cc20782712122021484f84430c321b4495381c1110e206434384eb2ef9018601786390c6e4292017c1bd0c7218dc0f3802f1f9e02140339119057a0184221923b1ca64104ac9854f07d209640e087b30d0e20649a7406780ce110c31c81e70c6e0ad491d82030415019e15a80671bce087a033c6cb06ce08b2030d26b0c6e18e40f383c50876285a017c28d005e018403397b7057a274a033c2bd005e079c31c806100ce079c31c863720820a3401780b9230e490462e923b08fe4bfa033c28d017218dc13e8c25088620a4272923a80c300bc14686370c72079c0de803d057a018488c85b906464bd43e587b301c2094a030c6370c72079c01e82bd005e0a342dc863f0ada0b7c16891e524d60ad46ca8a052d2d00be146809f0c7218dc0f38e87230e06f415e80b3016e110c93582b51ea6019c12d83fd04ba00bc01e8061223253ec669843b01720b442138775039656441cb4061806e022c12887b30f96206497a889907f60c8c19580cb1bba3b543ee817103f100be31c81e70c6e3d4c01b81bd056a0ff493580b7016606bc8c381db03a6076491d904100c20f5c0b9802f223203e40458879025a14943c58819107a0fec36084232452045432f41e7837a18640f343d7816e02cc433853b13da10ec06f41e78b6639da0dec6390c3206f401e81e707ae4adc372921687af499c31c81bd007a079c30c8e77256e16d4372911483cf18e40de803d0c6e486c31b863903ce104c7e741e78c6e18e49339119010627240e0923a837b18e431b81bd2436103c31b8639037a47940f390412a7611f491d41e78c7206f431b91e52de2486c15e92672232104c7e78d152a7656cc3d987bb0f961df442b83d704f610ec91d844309e2079c5e243d7835e34543dd88152a76047431b8639230e0d54191819106e60b7436c8443227a490431988f10d324d247f78ba6837b18e430c81bd081e104c1eb85530b6a2234a8987bd1a2a3ea21ebd2670aba18e430c90f72d2e10ec1eb41bd8c72485c31c8637037a409c20391c9084254ec14681db088623f2203c6390c32106c7dc8905243906f631c855d0c3201042878e771bae1eec2d7910b0efa18e49848fb9037a02b403f953487fb16bc2df95cc820f40bc0838a2f090213221ebcd150f6e4a7ca9d92a3222a208c889846f020e44421e2c6390c6e4794b4b90a4855f5dd4b3782ae808b0114bf2825c83eb10e4462405b8dbe016a0e3ce1903c106c60d88ef7038e106478241c79d7e06c477b81c708363a5a0e3c1b11dee3c04315840f1df5016e23f805a807706f401d950283633c1c780847b0c4d06966c6859f10ae0304489821b2a45063e30685d482d3086c4a140d3895e4fba034c5ff01820df411495dd2e8e457468381a510d221d4034806d259e4b9445d85b50106034c7ee81690e19034e26584150f5e034c3e34169818206440c7894a82a3167439b8151113a22ccbb48ad082a31e243cd832d03ea51f2068c671288a07d40d240cd89e6145c43588a30f4221a43f988750e660de4a6b8e110322072435f928d01421bac32087630362054420a400781a20ea421c84c1096612b43548369019a18e42c783550e860f141e481690bae21ec34580070bee588c1eb81c7159a) (ReplayFast.packedGroup 6 0x80c139936516660b6c2f1902d0cc226b40e9401b803608bc21c8183002a00fc0408ee11b563adc5078ca10495006e1738015001e006c1018dab03ea4c5c21c800f02d608bcac591a300ba1dac83a81c920d501768d18189006e01748c6919112f6407202ed34d2a75006e00d91ab095e50e2007c2e7013a1064a8c805d031200f400783e30872103c20d8391234246647cc862b23390176ac985350a62546404e8239009608bc11f817d04ea0adc02e81f1042a09c40d1423fab2614d42989519013a08e400a8141045e36ac3238275067e50e492a8889135a2a5c85d8ee10102196c12684eb17c9027601586fb045e1b0ca8c804b03a6072c191840f0836037430a82e1287209d49c086bd021e1f5c1e9895903460272117c2b105ee4b9c0a3802b045e04740a0808d096a08fc10384cd05c209d4162803f11ae020403d8d952bfa0914a2f8a4f0b3a2e62122c03f17e22fac1e389e716e908fe9738147045e12d40a1813b02fa050411b83990e261c4417b82b12dd20c0c11f88d702b508fe9b2816b05c20a2c4d8422fa5ce1c72113c6e11c91070674e865b177a2afc09382b9162a0ebc0e0421d856e1552105d237246a3f0c91792110ab21b7c72442078056067a0ffd28d130e198c32b87d482ef049c0bb416fa5ba43da07dc0e3082a05bc07d83cc83f302f4aa94177844205da066c1910e6213cc06641ef86c60da20f1c21b04320eaa0edc5832471073e1d4862f06e50186030837283931b7c184419f90c6072a0b1c015039504f6896952f0e5d04d6a0e85e2826717542b5835c824b474c79391e52032130c8f440d38802072a04dc74f2be2034a02ec05d0f9d023604d827d008e15ec06f80ef011a112c11b872906da325c092870f0e36258c20d88d70695049604d827d008e15ec04980df01de023422582370e520db464b80c909b2106c2828b5f08ce0d2a06fc09b04fa051c077409b808e023c118836b225a2bcc400813d26261c4438782b10136023406b840b01be09d4059c20324a9026e0e78141008e0854059816303aa12e433e84dd0836082cb44901e811f0d7c04782b1033e0fd43878351098a14cc29d8713046214dc395809b120209d204dc08f033e0fd438783510562026c973864d2792106c330902d0416098a047c2e72f6615b404783510e1e0e6411b80ee823f0db41b440fd83b60b82066c0cd023e237a036c51710d6228c3d088690fe608a439e86bf0392535c9a8928d1c220d6c93c92f9014603f46c682c90fa61f443c7888f026619940368e6a819b145c43587a104520334092935080db19cc1bd851710d6228c43688ad0fd21e54434873d062e1d849f095ff0852572c32080fd00da165ca4287c70f8a1e3c44787e3026a199c167850129ad066e27881850cba057a0c2c5910bf656020afc4f10caa1a6c6df95810bf24a5206cc6bf03220de406c82f305de07e4b2540d98d7e0de41fc80d90ff60bb47084151a1365a5c8ed40d984360872069cb5b0fad022600a875325ce129464b823f05620224069835f01b22d6c4f295f10fae007c0fd40d981120b8a069c03101332c6421240898ea60ac464b922b25ce00541178089060a546435485a50b525d74b2f8439084211e412c4089a4561d4c15882752eba471c2c5402598d21bd200ac0150df610643a3801506d24b9c2eb84390bd617cc0448099002a0a6429e92e703a617cc208819b083a0da404088f7012e16f410389af02be00949908796813300fc1a281b70132155425585fd01a6030c8cd948d078207bc5074089802a0da43a384ff0be25aa200ac36d011248ac00a86310e8e034c20c86ef08721da406c827503d6074c37785d706aa1f3450e806f0f2e089a06cc0150bd6022491580d9087217cc2f8874701a61bbc3b4863103a6106428e818503d60a9426b8150830b022491580150c6209d2044c01501b2022425d86310b2a07ac13a4089802a10e42f985eb03a6066c37785d706aa12942a385c3064a17dc2c79623011206c4040803f08a206e4039939b074902262c78089048a4e4c3108895109a4a4c003825f05764f941604151a5fe2a7c78a40d9802a172413a80150b921d1c28f81ff021a325c0f1831501b207ac21c9775143a47e43168bb0804b00fc5598bb117aa05441ed4015871210e46cf80d90e8e1bcc63289bf030a10844dd8513002a00944d081d2830b1d1c0c283890de631946cf88e725f6074a0c2c7470336036421c8185056603643a3838b098212b418c438b9b3e0e2c2aa82b301b20e243a395bb06310ace21c8d9f07160d5401f83c924ee0f74159973517410e2e3a3819b01b210e40c283c9007e03641cb838b07b50e5e51981e0871707841cb8d9f01b20e2c5198ab302a231320c2c0ef2cbe06121c5c73f06aa066c6cf8089071610e41cb8cb71c0e19b46444397833615ba1c4c0d906da09cc1c487470ad6154213fc27f229d0e2613581d286331bcc9a08424848b0c6400381a0822b09e420f40b1842640d2028c91311760142020c6df0082246c2958a428123074c04880b301620dcc263833d05b2091408a43598b02045c06494ea86af38449a882c515150c26184803f189e5cd4645434f830e0cfe0a1843c8027004c00e843c86630a440e941c38f4a06440e180ce805f00bc380432b805e1aea191c02f076d078e01781e281eb)) (q (ReplayFast.packedGroup 6 0x3fc8ad8f8900b6395a063c043018d03fe08180ff23aa3e8c02d91ce82df05bc75640c787da3d7c0638fea82df3ca44728f1e824b47a480c833723a501361aa804d0bae00ac00a803f024a2ef4188873104ea096c21c814b9cd202840dc4125824a04c6a9d84250132124c2734125824a479c7d48f2522ae405c0b9814b23bd0496026802b02321eec3c78455082210e409283e304ea5dd458f8a2f02b6139c098914e824b3a6c7568f1d0bd23c8a026c04d2d2e013408c87bb0ee6115409291e71e4a455c80b955502e616dc02a88b5237e43141d891d0824b013408c812502de496c8ad81e100b63e220b7c12508421ee444787b30eb2055c0b7842521be5a8c0b4848901a653dc00a8cdd177905be29683ed042614a20abcead1e520a3c7914125a3d2456480c8f27144614b2083d1e922b23eac79391cb0d36115c2938db8809b15ac026812502de54ec0838157205d05be1f2953b2dde2c6424984c92b5228ba092c12523ce47947d4901700b6477a092c125084207b40afc15f00dd05a6103842d092614741088aa082bf1324517828f02b5055e08d864f2d462c6406b840909260e0a092ca0322b204942498b18825b0974094412b8d36076a094c557007d048e0db860f007e135422985fd018616644a141218bfe16743fe8ad0823f03040b440fb807e06dc2aa84d50c1e00a417497350bfa030c4a2831c81ef0a0c8da40eb9ca64782066c03f09564cac9d582fb175502f601f80db0d0e0ddc95492d1092e07649d584ef2e8e0ecc55681f3017a057c056409b86be026a051d1e502de3ea2048c08d008e5ed4225809301210286158803880e300fc02484b10aad01b61dc83a526aa0f6a019c3a5077212ac6c883da805b13cc016835b006500b639e80c106fa13cc9558033005a510c43481910146028407d88de806717fc06097cd005a32bc28b85d9006621a496789130536015497e955900f100e601c81d3134e01b201cc1d3019a01c401c853703a500e607b80eb023a2dbc01c873316ce2a9c1c6834281d72dbc01c80f703a62dac096912d010200fc1a18733154e2d841bd814f024e03ac9ba83810366057a07bcb6f007204b43cf81d2807301c40e9803903de2dd2075c4f1024e233a01cc03916dd03361af806c81170c4c07b94db0f8101c60e9806d96c6033408f8aa701160224127819716da2d845b7803f00e22dd44ad834300da5d74040406d8d7e1ccc33c815706f23c2c27992ab0bb601b443481ff07ee15d4a22408b96c60334553811f031e2dbc01f807116ea256c4ab834316e61d440c187310d7e02040c88b6b16ce196c0df84f50f4e230c0758faf28c204ac09187870a2201ac045411f9b2e2a9a066c0cd16ea047c00a8b6e823f0664066811f16e9033609080cd16de5d7409640cd81022d8c090803f16de0d6c4ad8957019a0d0a090c03f01122dcc5b5865b02422d9c1a1859d1c3a01cc5b095bb04e63d52090c08902da2932075cb671182225c45f88ad0c3d039e0b98121025203ac073808b03f1068e119974512cd067600785e30346072c1398b32833300e40e9409d84ea02740ce40398072063e0968b7482bf066443587a109e2071446e80e3069900e61b6850d007104b61a18b7303a6057c096836b2cc904b60af8aa7007e08a4096845916cd04b601f957510d20dac399818f03ce1b8409697490a6e186c34a841f16c5079eaba886f112e21ac45187330c42188c34d8707050e1b9a0c7c36b045204b429b8b630d7e5ab45b5415f8102074c5b984f3045200fc4ad8517030a21a443587f31146057c5b1853716c219cc5b5803f0cb64cdc2ce8b6682bf13cc39986bf06b6198c9468f0b1c221bac32c8f8a825b09645534071868608a4110821b16de247455340318cb6057a00bc0710062005a038c0310b92546417182e7030e163c207841b192e10e43088291025a2abc5ce898500e228e2096c2e706aa0b8c0c38029130a28e403883a500e61c2a038c03f058a0d5439f8223275e01c43ff880525ba1fcc44b83490c4a17b419c85fd06662e3a014c03f155a00a41d540c78ac249243db929f0f761df43d987cb1b865c54a7f95031a4a04b2018c0c700621334a8c83230e5e074a063c01500625464173856702d6080c171841b081e146c38f833d0dae031c1b985f105c60d1c36384da806310641e4803080535cd45584017802e546417140178396103c2b38273031e13343c08203056a15fc106920b061e12a43f280292a320f641de92ff002e273a0c7c1cb0832103c2b382730b4a5aacb72827f086e08340f3818e84ff072c20c96ab0b4a103c2b38263031f063ca8c82e707b20d545e88301090d063eac985dd031e5872131c27326ca120c0318e2684bf2e2455f8beb057e2fc212cc2bf16c1092e01f8b9d25260e9c557413da5ce04f211fce571a4a45620fad69704fd07c621a966e81b700fc24a8edd1df24af419480db174d017e8b392ec803b12cc256801c805f29e4017401d8e9a07c43a6805f002a00748e3823303aa36c421c8ac480bf07c48e3806300be07420f8d4e913ca1612077d073144203bc256943881df288425b8a2120e6072c21a8499039203bc10341c9932e081a0d1d0731442068c2589438834728840bf817d20e6006c13a80650bc61de4103409d801e08bc101801b08820176170810f0396) (q (ReplayFast.packedGroup 6 0xe6c8a3401185b203dc008406781be5b9401d83690d1e031c02682b105ce043c08e92552a3a1f5c31e88d50e5a03fc76a8067071a42f207fc189234e00dca7391ac81bf031c02682b101be155401d803d025a005418286e305e1037e063804d007e0ac401d803d05ce04742c7868f06d21a0c18280d9047a18540c582d904a61ee43f880df1daa019c96a8073018606c4bab817b029e0c7206fc0d9007e062401481f700e61cc41d2837f092e0822063c03d04e6013401d82e7021e0b440638a13015e5d4c0a181410e42141c9de930301be03a6086842081bf22c40b58d2e818f00f49b282d105aa0134158803b05ce04742c780c701be03a45dd8b9d155e07a45d940e982d6012426a80e90bc20c9c09181cb00e6005476a40e99c4e4e8442840df85a2098cbac85e10395031e9b284bb016708f434085d1279500f6026827504ce0a9c13486bd056200ec162803d1362031c06f80b30bc640b413a8141021e04740268267051a22c40c681a9034e1f5c396808106222e74b3f8bb509d63fba059c27504ce096c05940df818e013435e803b04ea099c01e89b104d20ac414680df0bc640b4087804d054e05f411288b102fe260c0d387d70a3600ac21040df81be1ac41e740df8f2e155406f801d153d037e01f855506d24b443988497023a00ac25b92a90b0e12641c681c9155a3abc9d540b3807e0c445bd8b9d155e4a4c3e094db05f900f6026827504d21af4158803b018e047422a82530f72223c059943d007a037c0a181412dfe0a0485d40df84ea099c06ccb7b0496053c557403d831200f48cb85a10a5102ce063804d04ea00fc13382a704d20ac4146803b0166178c0a0844f01b21ac400d92ff0aad03660a0810f1162069c3eb96ff0a361a1a059c2ff156606c403983da809b013401d80c703a602cc973802b1b7a44b40a08039007e000c0768e7b0dc62faa059c0c70076074c06f804d15e61c4411881451a16259a03ac9c909a1013603a804d007603640e98205028e4b9c201858f00720b14059916301d209dc97384030b1e00fc00185ff25ca4b3c448926504bd03a6943803f0102000c5af85ff2ae22e0c5f48ab917c2064c0dd40b3880602ca06cc0750076074c20192e7011e12fa03ac04d04ea365412d803b03a64b9c03a86b123f2051c3d440758076074c9738275010201ec01f825b009a031c08e8039011e010c03a800301da145203ac03b03a64b9c04780c713ca57c43a791c703f5013606c8273007200ecbaa82d501d2074c973820500ea0134075d31328565a6a03acee900ea469a074c1d308064b9c047863481b300ec06c81d304ea09bc102856b01d64b9c01c9755009a0a4a06cc45504ea09bc17480c7007200ecbaa82d504a61eec3dc88150fe2074c1c392e7005600fc2b580eb009a062401e80e929da06d406c40eb8e9224ca074c03d01d20c742d0859d2d2d036601e80d9031103a60c4803d1316231c8a140d98b42506c8c540c780760b9a047c03f03a600e43cf822f00b30c440768bb6809b00fc29c80ed286d010e01f83ab01da2ae201dc2dd00760164063818b008649243dd8815076a061c55796e31e4100ee02c803b009a0dac1588039013e020417280e8809b01640c3804d05ca0f6c55980730f863d12026c03f03a60164063818b008649243d987bf030e0d54026858f04e60b9407f8ba115660efc39f854b071e5b8c401882107d501360638187009a036202cc03b083a03acb4b803b01d6027c1aa811704e6016404785cf1761016602c81a0822f062c02192490f761dcc01d80eb058a09d412d803f01b2045c04782b106d60db401c8081026317fc02881038fb21fd40814117807603ac08b412586aa54741204117807e027c1aa8059862239cc5ce972b00b1040e5c68e11177903ae075813104e600ec075953b0b9e109419d833d2d46104c26f40eb807603ac139818b0a161ecc3df803b01d6027c081835f06d60ac404080390b9e03a601f830107b62f5410d80c101d21cdc34b41038076074c07f8359084a040a07fc29101fe3f9c1e1900e820700fc2c78355077e160408b83e7089e20947508ba081ff0a4407f81030786430c02090c88207470c02091bc81ff2d4c8e040eb84ea03fc075836b04ea0e5406482b10b160af48f2901723ce01048ef40eb84ea03ac07fc4250762139a075c1d30d7a0a4406c82470f661f2c0c580eb22ae479487b8d8b001a040c80b40eb84ea09c401f83550b3a03ac7138bd501f3129434340eb82be281206cc1b11e4e055c79240c7830e00ac10285c904ea0adc35886a4807700ec06382e52a75031e01d81871e420136b7183d0807701340b780d92d2e01340b781250086062c92487bb0efa1dcc06c82c50842117c07f80eb02d2031c07c818f00b600ea0c7d25b0b6e46f20b7c02b002a0c1207cc16f1f590366021818b24921eec40a82c50842117c06c89a507fe10940b48a152b5228b206cc4210086062c92487b7253e1ee43f887bb0efa1ecc3e58355048603fc0b4812501d6031c0c7819900b643d48de8dc31bae5c5496e94ff2a0603e41cf80570e620f5407285ff040208fc0b980d9063506667a0803b807643ea0c7ca3b02df01047d340eba0323eac87c80ea824b3a6c7938ead1e52016c79140ff8086062c92487b9111e1eec3c787b3107a1094092816f018e) (ReplayFast.packedGroup 6 0x190c9328731130102c600182750eda47e2041c001006e5b743dd8815010a108402983e100d210b46f48207118a12bc8e340699f6e157c7d840538aba3eb47bd8fa70dbe370a005c039000200dcb6e87b7253e1eec3be855d000609d412d876d00de208c58f80830082540c9518dc32e2a13ecb9883d50fdd000620d8001002e002c02986b11776093401f873706221344071862b0cde103c10540538002002c00b86b11776005c126841b081e1344315812b22d1002e000801704ea021400186b105c2002c029826704d21af4158808f083601a2047c03f02da01cca8481e5105e0e8a034c0170d62103c09a8abd0aaa1344085824c80a7096c00181d30eda013c1b68a972d021b7c1e3400b80060b841aa80170d6200dc2ae8049007e16741d180730fde0e1c02d4001802e09d401b8085023a106c0008069081e002c13382b100a60362005c1a100060b8400b8275009600dcb6e87b7253e1eec3b9824303a61db4005835f2aae0aac7d9808f23fd026e35e803880d30004042841b002e09d412d804b006e000c170840f00d201e47e4809504ce0ac424b880e812b074c18a839506d6146421c8aa480f30d54039807905622ab401493ab08722ae203cc1d305be02240274069881e000c170841b002e09d412d80f50282020402981d3009e0db41ed8fc909ea0f1a029c01704ea0504040840f00060b841aa804b0b36099c13486bd056222c424586d9013a177a027c03f0072074c2ff80c106da22ecb9892cf0cf62fc2000c085002e09d4025811d0006090c04d82e1034200040b6800b04ce0ac406c400b862225dc0b6803903a60c54034836b0a3210e45db40018136068430d8003010a0b84207801704ea00dcb6e825b0f761dcc3d9855d023a090c00080790016013c0298aaf01ea05040bf817d0bc62eec04080950b2202c413382b102c20ddc11585de8163086c1aa803903a600f41af87dd03862e3204dc01704ea00dcb6e8085075a1ecc2ae811d0006090c04d816d00e600fc1ed83df0c3a186c2c9859d0746289c19581f701620dfa04dc085075a005c13a80372dba000c3d9855d023a090c01f861d0c36164c04d890905862acc513832b03ee2aa4058c5d906f614bc33a86570d7202941fb86451086121204dc00305c2005c07a8141057a0d5413a8003007e016c040859d070e0ac41b68bf10fde1db427a90a8811f18ac87e8d2523d9021600182e280eb2d240a84067aeea10e4739405b807e16745d583a32e6a4eac5e48439043d01466d58554809b103c385403ba1ca36348ac401f9eae3a9c7a8862b1e75000e01d841b0076005c13a801f05ce012c02681dd00a21ac400182b1043a0122001c6b103ba06bc17382750072074c1c392e7040a2bcc07087110092094c00187b905d209b407987f1063a01fc03a4051803e0134173803b0096005c13a813d03a609c435e840f065d013600f82e70076005c13a823b009a014435e8269081e04d2028c14703a5013601d801f05ce08ec00b8275009605fc028804d0b3609a445883472b2a2462026c04d03a5014613382b7009b4b9c047404181820314054401f8076106401d801705ba038412987b90fe2007c0248187002e1ac413a821d070e0ac402082e90072325c001404186360c7405881731e8d007e01d801704ea00fc07082530f761dcc12d82dd058a106c7ac8051036201041ca835f06d60db415880810072007c02d86c71b2a0134098405b8076005c04081e1083639b442f8fff03820af2020c0510076005c13a82dd03a60a3413882b703d61af41358041002a016c1b282d706760cf4042405b802a00ec00b828d06e608cc28d8970808300ec00b827504d61af420d80410236193c36a88f3018d01060d880171df201042f3943923fa5b3410b807080a30b7403380df07260e541af836b06da0ac40284003800600fa00fc01f0135014601c803b002e09d40408051070e00fc07082530f721fc416280e901120bc439884390a82016c34b854306420cb45dd40039cf603b400140e9802e2a9206fc0670076005c13a82dd06aa074c13881eb01be0c341b2951d035e00ec00b828d083624ec2aa89e51aaa03a428d851d12e103a600b85550d7a106c19192a92872103c07c93ab1532054c15640df8076005c13a808104d61af4146841b05ba0d5404e846106e6574416c833b018e021628d851d0e2a085450d849b09660212063c323039634d49dc835d0776256204ec03f04861b6400a83a91ce64cac25580cd275625bc5d5819b1741019e01d801704ea0b4415b836b06da00ec00b827501c2094c3dc87f105d20adc1c3831b0102086418e826700720b1402d80c107b60dc4bd083c680b700fc12d89132e62040a028c9b5088e14f450c404d83c2005c854885f03fa071c02d84ec8083078400b90a910be01040fe401f803e162a01ec5ff00a100ee01d803d05ce013415880c700ce050c0a080df002202740b08048813b0134158803d04e60a4401d801b00924bfc04e932a802309ccb7292fb0022141c98180e881bf0134158803b007a0b9c0338141089e02040a18a13018e09cc45885ab0da64bec2fb80df01ee05040e580ff802a22da07bc01b0395037e01f858f058a0da42d484b313465b544154067818e013415880df0d4a037c063803d04e60134158803b06d25b9400880672526)))) (q (q (ReplayFast.packedGroup 6 0xde44548041001a00140828101238202b407284150abe4dc202bcfd11ef23eac7c18f95087e3ed201dc001006e090c9c28a0524925a5c3d987bb0f6a45647058fab238247943ac87730eba015c3b8803b0ef5002600480170d620004414800304ea02145dd83a323d601cc032876d2eea2af414f842d026900eeaab94812baa53dc07280e3089a05c42fe85032351002600182e1002e09d404295930a6200ec00495a100ca1db4466977500a7005c13a82a503a20204158844f04ce012c1aa843903ae085438c848b013a01c2004c00305c20d5400b8275007e096c00080090622103c02982b10dfa06e2029c03903a639a41b687311779002600182e1010a00dc00b827504a21eec3be804b000202fc2078009056209a4152829f064608d400a851d015a122c0d780d48013012c00b80e100060b8413a803f04a21eec3be825b0072074c04a8041070e05b4004403b802e03840018085006e09443da875d0f72223c0008fd11f9e3e0c7ca869b0a46538c7da820f1f7a11c47e5400ba7f60026b9887ee800300240058001010a00ec2c7827300a60a4400180372dba1ecc3df969700bd014e00182e106aa5a5c01b96dd0f761df401c81d3011a0d7c7d280410216031c01f82890bfe16bc14d8a43259e19ea01dc00100760a4435e80092d2e021401b800305c215ac02980fd0826024444086d91485014e00580092d2e000401b96dd0f661f2c0298d8d21e5014eb4b8052807b0754bd9403b84ea000c3b681d3007209d4004800b000200dcb6e87bb0ee600fc12d803d259e2244042808d2d2e000c17086b106da2eec5de80f30c5100260058001010a00ec02d858f04e6002414880372dba1eec40a87b30f7e01840248067010e43542af90d280cf00dcb6e87bb102a000c052855f226d018601b96dd0f661efc001805f8092430404391208013000c170803903a60c54046839506be0dac004800305c20d5401b96dd0f761df43d987e10f7e00fc04085ff018a0104063829b21c21f64967804921621fd4448805508ee17b4a4e40098012371a02dc03b04ea000400580b105220ac414f826904ce174c01b96dd0f661f2c042800305c21ac4047805b2f6a01fc6c58a0680b727fc09a8d8d043a0b0c876403b8016000401b96dd0f661efc00191f91dde31d401d829104e646ec1f0968f0106432a01dc0390002002c8fc8085000609cc0e982e1011a0e4c1ca835f0076000c170835523f2163c06280c71892042a01dc0090512072c044816a80170214001800b05c20d541398001023a00ecb4b805b056201a42c0836f173a0c2c9d581f101b22edc0e884b301fd016e00182e103a60db41af839500721e4c1aa827300b6037a01dc00300160b84042803b0562019c15082a300be0dbc0e880a3002a147403040a383a2075c0e7821502d6351202fc03b001609cc00080372dba1eec40a806907c2017c868855f2199017e01b96dd0aba0004005803b007e0a44001858f0f661f843df805504c21dbc1bd85270af215dc521873109ee1b6c35f80a508ee017a034c03f0522000c01b96dd0f6e4a7c3d987bf0aba090c034839f078642dc86490b31b1e190460b90c3119606f42d8869280d342fc8a78087223d019e01d803f010a0ac4001800b05c20d54139858f0002478c033830b0b020dbc05b8851151e59bc0e887210bee1c6c227808127361944b6a823d174e12bc0f240678522000c1708793006e5b743dd88150f661efc3e5806707c201a46c690e7215a436c043c05501070bac130406780060b843c996dd0f661efc3e580531b1a4d4a01dc00b00060b8404281d3072a0d7c02d803b077e0db401c858f000200dcb6e87bb0efa047401f85ff00ce020c020808705361a84967889115a249945f8808917d5020e042800b00060b840e9839506be016c1b587930105019e00182e10f260d5401b96dd0f761df402983e70082031c9db881e80b70d049f382890a6626ca01dc00300160b8404280390f2609cc2c78001006e5b743dd8815023a00ec1f08069010e44142af88468077000c170879306aa00dcb6e87b30f7e014c06390ab21ca43bc23690d88017000c17080850f260d5413a8001006e5b743da875d0f661f2c00582910d7a0ac402d96970146019c0818d8d007643ec29190ee80b7021400582b10d7a09d413582a705221e4c1aa8001006e5b743db929f01d20ec402d83e5027e54ea02dc2750762000c051805b0ba6279418f813281d313244118d250299002e042879306aa09d400080372dba1edc94f87b30eb200e40e9835f0556002c074969701f200e412d80030eda03da005c08503a609d41af82ab0f26002a085c27521e6163c06341039f5a3e247d485231f4103e606390f681ef10841f8813701e6520479a90ee81e7108466e83f1026e14fa074c2732d2e00dcb6e87b50eba000c4988fa91f5a148c3b68fa081bf5a5c1be80372dba1ee43f887b30fc21efc00182750b1e014c06390fb21b24394855864100aa0bac0d08bbd059609940ca85ff0d7e1c12063c0372dba1eec3be804106fa1edc94f87b30f7e1f2c2ae94ff2a064a8c6e197150d7e06442ff92650e62039444884f7259e1fcc48994bf05ea15e4a3f40c5806e5b743db929f0f7620543d987e10aba000c7d2839d00923f1c7c08f7f1eee0a742da8dd71b860a5402a82eb0596) (q (ReplayFast.packedGroup 6 0x108203bc2391b56259202fc08d03620f8c049404f80ee017c36f8086806b1c8401a40398522013a008c011007102ce05980388003000407740e385220912070c0010339037e00090828197032c01c40dd864600e206cc15d007102ee05d803881ab1c0c01c40d380021daa064c00106c1031e4288038818b166c01c40c38002429a05fd381007102f6a4880388173000451040b7a5f600e205ac285007102c60009520815f284c01c40ad8522162a054c1390071029e0008508814b000483940a3ac4600e204fc0af00710276000954e812f0a8c01c409580024122049c00120ad02460009054811b000482e40878002416a042c2690071020e0008fe280ff000485240778002417a03ac0011d5101c60008ece80df0004765406980023a52033c0011d8d0196000908c80c7000484240618002427202fc00120c1016e0008fd880af0004768405380023f82028c0dd007101360009080808f00047644041800241e201ec00120fd00ee0008fde806f000484d402980023b3c34d8ed2804f000405c400d800241da005c001213100260008ed30dbe3b32002c00107da1b7c7ef4003a02a0006000841d00090006004800b004e00349c282530f661f2c13a80030eda0a7c148800500020b8c01e80931a7d009e002800304e60b8417180fd008e5edc04683f303a61b4c283871b02c60552006c00123f25a5c790400b800a000c170879305c5002620d8005800a00240158015060a0032004c003000a00242c082e305c207c400584390f2223140318dab02f1002e0048005002e081a004c005002e09cc70f818b24921ecc3df80090f721fc400182e305c20d5400081b12a76002c6558027087200a410193171b56325c07d4029adca12943a68962804f072c013802906d60d94116402991fa3d12005c001000a000c17082e3002e09cc70f818b24921ecc3df80092d2e54ec08e83550b1e06c400580150872146c2108f430222029c03b84d30b9617dc38d85cd052e0ac4154803f006e05040e88029092e4b440a4822124ca5a54bd6403786e63094a13835280170004002800305c20b8c00b82731c3e062c92487bb0efa0d5405a81cb004e002c1b581410179002e002827300060b8400082e3002e387c0c592490f661efc004953b03ae072c00b84211e86034c217800b264218bc101402786da0d9c116401f828604ec06b866a8017072c00b80d3080a10c42178f43035a135c35584be801300040d880031dae3bac2368f1a800b00140158275000206c400180090eda2334158826723de0142004c275000a106408c87b30f9600ac00a85d704b600040018097082210e40058291003e0024170401f90462264795400b807e00e40e9854101125364398873717e1001613a80050002000c3b68291053e1a34002827500061db415888cd000206c400584ad1b560872005c005040e001400582750002000c3b68291053e1a32005c2750b1a0194001876d2eea233417095a100a60212002c005001604648fc87bb102a116c0008f2080170014000804c800b001470f80010362002cb4b8f1b1e4a0e14794400b800a28142108b1f04ea00fc08c87b7253e1eec3be87b30f96096c000899f02b6208c69281a51e51001600182e3000206c4002840f003e2ec40058015177a196c5dd80f501121a24949400b862206841918bb701da00e2002c27501c2094c3dc87f100060b8c02582e1075a00040d8840f007e00141588269054a0a7c19180150a3a122c01381df01a9001601c81d3012a04841c3956680030004002800b001b1724015400b800205bc0024009805600540d08bbd0e62175c1aa814b0621001613a800100561d5c000802b002a000c170803f06aa09d412d85d7000a002421c8bbd062206e439882b11cd200e2004c00100060b8401f841908aa0d5413a825b006e09443dc87f10f761df43d987cb0bae090c08984c90356104404b86410742208c60b95032e2a5cfc039806b01c60c6c0058d1f058e09ea002c00100560054001803f0832115401b82510f661d642eb824300de4bb4b4b8255229e374c88d81f5073e15c4a4095d50c8205b429785fd0e6e1a4407881f68003000404280370006001420d800904e60b840c580fd0f265edc92480c9011a1ecc36987bf0f220032004c00508360004042800900ea09d4001858d0eda5684152899704f9002601b800508364e1492487b50eba1eec3b987b30eb2027c0008a052d2e45648f291c10ee21decaab94812baa05d42fe80c30d3900160048005000200dc0c5924923b61eec40a92390abe48c2006c0032b5e5a5c00640058012001401d8273006e062c92487bb102a1ecc3f08001010a000c157804100ae54ec02d805f245a157c912405f88ea042417590d680b7029423a913280af4494863825723a501068ac91891bd645d201dc001001200dc9c292490f76205401d87b3103209d400280412d2e4794bba85d30846041a020c003006e4e1492487bb102a1df43d9827500021db41d8829f0ba608d4054806b008206d44fe953a8083449412491d280773eac0da8fce800b00240008037000600ec139818b24921ecc3dd87bf102a015c006800508b500368ac9125238211b48634005806e062c92487bb102a1df43d987e10f7e000c17083550002433c042811d19c6310c59395ad0c8211dc1758087059a) (ReplayFast.packedGroup 6 0xeac2ce8012801b00fc00692ac8013002402b400b800200fc0448015078e2fc455f83af1779001e000802b000e09cc008800f014200fc2ff858f006e018400583b9078e1b7c17c400b800200ac00382730022003c03080370092028401f85ff0b1e0df46678beb00161b6c3498be8802300041b6874901d6458c012400f8002028401f85ff000e163c00783b9003a00641d583112daa00441174019807e0ee42ff8018803b000401f858f2eba020403d96d4801f0004050803f0bfe001c01580170316163c0608ccf131a2fac398800b17d2007455c800f045e5cc4568835506d60d7c448808121fe2e543f9841f004201ac13c401d800200fc003858f014217fc6678beb001605b425f400b800200fc39880070b1e02842ff8ccf131a030401580170316100cbae800f06aa0d7c04086250d2e2e5487f807b1122495c96787f3083e01ac13c88ba800f000400380a1003e0074005401f800e1ac2008c36b00f60202003c001003e02840038d97007e17fc13a800f04b60044071822f24ca0dac01c889b01020ee4438807b2bb9008601f807b00422edc4b9831112ee00b45de4021807e17fc01083b9185a0e8a010c03f0bfe0304ba3894317d1007e00080a1000e08dc01184b10126003a003c007097d0076008800e80270234038817300a5004601f821f0b3a03b41d1400f80b200fa003c001014209d4021800700025d743a7805a800f0004bae808107520c0446b81270075000600080110472003c003833104e60d3c05a85691b564bc40c18015002e01dc04e8046802300440038001001e0114bf2818704e60cc40b5803f0102155c0db801d00ba4cac97f835505ba13c400940118002001c0078273066200ac0cb80110792007a008c18702865f9400b801105c1007ebf280810092235c0c3835505ba004e053806d170638cc5bc400f801e001c000801f0472004c0c180151b56389c06f8046803f001c01f8045001e155c0db80070002061c1988275013602e406f82710836174c09a400f8d62001e0038001066209cc057800f002a12cc25782390306011c00d801f028622c402e80cb018e008200fc0170002060404c836f25fe02c200dd31f26760b7400d400f800e09cc198858f007e000400f844f0102003c1d4820302d60104094801d26565774b6a88690e0e17dc05b802700ba073492a40278fe60ddc1aa836727562de45c58335032202ec0ac401d813e007401a80d8803f001c00b80010282404417382e306ca0492007c007002e00ac0c582730b1e0004227800f008204a400f82e705a6017200fc081089e00fc1aa8373003e4cac25580cd2daa4eac2fd8bab12d625bc0188ba0803f0b4499d400f8056001c1398331002e00040cb84b1001e1a0c1738097044a031c00f400f8102001c2c78355039e01b42fb802e800f001c19880010066005425781830102011c025800f04ea026c1b982b7119a017c97f80271cc613ac27a8be48097005400084af0306024c023c44f036e2e745dd8bbd17622ecc75581648067001c198803f000200ac0208047001e09d40438355056e09c446680a9089e02044a3803302524cac066935509e22eac4b5896f018606140184047800e01040158331000209d4049808701220adc13883b101524bfc0cf827d084901060db8ef8805f00fc6678374800f000425983a9000e12c41988275119a021a003c4b31ce61d7c325839a8003001c00a8001005e06c40fb804102d6562c0274041836200fc13a808d04b60adc0208b9d155e2dec5dd82232d92536ca574041811e0b0a017c001066206dc10e855504ea02fc00b816b003a12ec04e401d817e0c2c71380c705a24e82003c001000d003603982c2800f0cc40968555017e12f426a821d036e3c4412e802b007e09d40378037002e01ccb6c80610396003404e8abd155a2ad4211842d07c24eac068822700c900061988001002a129400381b103ee00740248015060a013a00ec03f013657c40628275018e02f412d805f173a0c445578b7b01162eca003c001094a1d341988007002e09cc00e96ab2eb24a4c04e84390ed1007600b8015060a062c023929325a200bc04c801d0192034c00486df012a018c2ad8040808f028c0594007800212943a680150662026caf880c504ea02f4063825b010a00bc949849725a2037c052851d0836135c01384f5010213a420781a3009a011c1f18078800300041d480da8003097401f83310002005c0259293092e4aa4003873d25a201a404e81cb00a201d408e838d155a504404081c9005e01f4816407585ca00ba034c03f0e7a09cc2c783312bba5b5443487070bee1fcc317868306aa4eac5568b8b01764b0a025c27304c63cbc16880d50395000612e803f0662026caf88069018a09d41d480bd010e021424b92d125521cc4055802f000201d420d804b28224eac04083550ba60cba055c03f0e62125c017807527560d541734075807e5774437925d10da1e54556896b12de0e340bb80e680d30ea4034929301b501a65db8b9d177a504404080ab073639ca033c4f506ad011e023806880b7471c056404d809a11cc02d404780ce01d40978046812709d446680a4812306c404683e50121021e06e80a480bb050c09d801b0396035c101925500ba12d445881a701c1017600d801700924bfc02e867d2059007e0e5801f080a))) (q (ReplayFast.packedGroup 4 0x196c0df869f1725003e3f9803f0e6217fc5c8897f03220452006c001000e4b9c1b58081134e02245dd801b0019002601f827504b6002c00483a2801700fc2ff821b11761f743ec92cf0f4a1fd4451889100162e640338bd4801700fcb9d8b8d037e2ec2004c31107b60c1c32d9724800b000400380a125ce0dac040800b011200143188008800b000400380a125ce0dac04080050015003601f873117322f745c386bf2861002e000803f0bfe022400a83c717e2047c5de40058002001c00184af011209d40d88029001223345dd84190149000e000800725ce0dac4d380030002005c2c7808101424b9c1aa8089002a0c14005818b001a001401f873107562af44848aaf15560304b9d806b2e621afc0c88891123e1fcc13c40058002003400a83050b1e020401f80a10112001408e84bb26ca150c0398bbb02ce2dea002c00b009e05cc0028082801b0004050800b002a0c140044003800200fc050800700161cc413a825b0006175c20c8e69000209d4050800725ce0224188800f014a024c16e88f88007000400380a10016013c000827504b600fc00380a100161cc4973836b0102269c0448003001a0022001c001007e02241d183110b3a000c03f400d83c600fc2ff80c111761f749678891001a2abc5c68171019d003e01f83a30622) (q (ReplayFast.packedGroup 2 0x10e45e54005800200140038003095e028401f85ff25ce0dac040837d134e022439880090b1e005c318818b00160e8c1b883db08ba0c1a005c001000e02244d392e706aa02841b58081001209cc00b816d007e17fc060821b00160154006800f1762497c32d803c801f00fcb9d88951122224c45688a3001e) (ReplayFast.packedGroup 0 0x8007192e00040038003095e00fc0448015000a2fc45de8bdf1942)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35244 : (runProg 6 (evenMask 217) (s35244,get4 s35244 0) p35244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6253 := (m.poolC false [18, 33] [30] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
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
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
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
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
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
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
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
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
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
  intro h22 h44 h68 h82 h84 h86 h88 h90 h92 h100 h102 h104 h106 h110 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35244 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,(R Z7116 u92 92),(R u1 Z3 1)⟩,⟨(R u79 Z745 79),(R Z4624 u106 106),(R Z7792 u110 110),(R u79 Z745 79)⟩,⟨(R u102 Z1899 102),Z5460,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2820 63),(R Z6554 u110 110),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z199 1),Z3794,(R Z7259 u82 82),(R u1 Z199 1)⟩,⟨Z1063,Z4851,Z1063,Z1063⟩,⟨Z2156,(R Z5786 u100 100),Z2156,Z2156⟩,⟨(R u127 Z3051 127),(R (R Z6698 u110 110) u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4040,(R Z7457 u110 110),(R u1 Z420 1)⟩,⟨Z1366,(R (R (R Z5081 u22 22) u86 86) u106 106),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6051,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3233 63),(R (R (R Z6825 u68 68) u92 92) u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R (R (R Z4288 u22 22) u86 86) u106 106),(R (R Z7682 u92 92) u110 110),(R (R Z612 u68 68) u92 92)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5346 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2623 113),(R Z6226 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3392,(R Z6966 u44 44),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3654,Z7142,(R u65 Z26 65)⟩,⟨(R u15 Z763 15),Z4680,(R (R Z7836 u44 44) u122 122),(R u15 Z763 15)⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z5610 u100 100) u106 106),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6586 u110 110),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z249,Z3845,(R (R Z7288 u82 82) u110 110),Z249⟩,⟨(R u88 Z1158 88),Z4910,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2235,Z5860,Z2235,Z2235⟩,⟨(R Z3094 u44 44),(R (R Z6727 u68 68) u110 110),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z463,Z4098,(R Z7592 u44 44),Z463⟩,⟨(R (R Z1420 u20 20) u26 26),Z5124,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u49 Z2509 49),Z6090,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),(R (R Z6843 u44 44) u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4320,Z7703,(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5366 u22 22) u86 86) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2671 u20 20),(R Z6290 u122 122),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3452,Z6992,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3703,Z7170,(R u1 Z43 1)⟩,⟨Z810,Z4738,(R Z7852 u122 122),Z810⟩,⟨(R u104 Z2065 104),Z5728,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u49 Z2921 49),Z6619,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3877,(R Z7357 u44 44),(R u15 Z308 15)⟩,⟨(R u88 Z1228 88),Z4953,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2295,(R (R Z5963 u68 68) u82 82),Z2295,Z2295⟩,⟨(R u63 Z3138 63),(R (R Z6753 u68 68) u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u90 Z497 90),Z4160,(R Z7632 u122 122),(R u90 Z497 90)⟩,⟨Z1482,Z5166,Z1482,Z1482⟩,⟨(R u113 Z2533 113),Z6138,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3274 63),(R Z6871 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z691,Z4440,Z7739,Z691⟩,⟨Z1770,(R (R Z5391 u22 22) u86 86),Z1770,Z1770⟩,⟨Z2724,Z6414,Z2724,Z2724⟩,⟨Z3500,(R (R Z7027 u44 44) u110 110),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3745,(R (R (R Z7237 u82 82) u92 92) u122 122),(R u65 Z128 65)⟩,⟨(R Z938 u20 20),(R (R Z4788 u22 22) u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2108,Z5751,Z2108,Z2108⟩,⟨(R Z2987 u26 26),(R Z6671 u122 122),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z353,(R (R Z3986 u22 22) u86 86),(R Z7418 u44 44),Z353⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u122 122),(R Z5017 u100 100),(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u122 122)⟩,⟨Z2347,(R (R Z6015 u68 68) u110 110),Z2347,Z2347⟩,⟨Z3195,(R Z6784 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4263 u22 22) u86 86),(R (R Z7656 u92 92) u110 110),(R u79 Z550 79)⟩,⟨Z1529,(R (R Z5314 u22 22) u86 86),Z1529,Z1529⟩,⟨(R u49 Z2550 49),(R Z6182 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3322,Z6895,Z3322,Z3322⟩⟩,⟨⟨(R Z720 u110 110),(R Z4514 u100 100),(R Z7764 u110 110),(R Z720 u110 110)⟩,⟨Z1822,(R (R Z5408 u22 22) u86 86),Z1822,Z1822⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6490 u92 92) u122 122),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3553,(R Z7050 u82 82),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3619,(R Z7124 u110 110),(R u1 Z9 1)⟩,⟨(R u79 Z749 79),Z4638,(R Z7796 u122 122),(R u79 Z749 79)⟩,⟨(R u102 Z1906 102),(R Z5469 u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2840 127),Z6559,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3813,(R Z7263 u82 82),(R u1 Z212 1)⟩,⟨(R Z1071 u86 86),Z4856,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2189,(R Z5821 u106 106),Z2189,Z2189⟩,⟨(R u127 Z3062 127),Z6702,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4059 u22 22) u86 86),(R Z7464 u110 110),(R u1 Z426 1)⟩,⟨(R Z1388 u92 92),(R (R Z5085 u22 22) u86 86),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6063,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3241 63),(R Z6829 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z616 u68 68) u92 92),(R (R Z4296 u22 22) u86 86),(R (R Z7687 u92 92) u122 122),(R (R Z616 u68 68) u92 92)⟩,⟨Z1625,(R (R Z5351 u22 22) u86 86),Z1625,Z1625⟩,⟨(R u113 Z2634 113),(R (R Z6231 u82 82) u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3399,(R Z6972 u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3663,(R Z7151 u122 122),(R u65 Z30 65)⟩,⟨(R u15 Z767 15),Z4694,Z7840,(R u15 Z767 15)⟩,⟨(R Z2001 u40 40),(R Z5635 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2886,Z6594,Z2886,Z2886⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3854,(R (R Z7292 u82 82) u122 122),(R (R Z270 u22 22) u38 38)⟩,⟨(R u88 Z1165 88),(R (R Z4939 u22 22) u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2240,Z5870,Z2240,Z2240⟩,⟨Z3105,(R (R Z6731 u68 68) u82 82),Z3105,Z3105⟩⟩,⟨⟨Z474,Z4110,(R Z7600 u44 44),Z474⟩,⟨Z1454,Z5140,Z1454,Z1454⟩,⟨(R u49 Z2515 49),(R Z6098 u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),(R (R Z6847 u68 68) u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4344 u106 106),(R (R Z7723 u44 44) u110 110),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5370 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u84 Z2688 84),Z6311,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3460,Z6998,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R (R Z7184 u82 82) u110 110),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4747,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5734 u106 106),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u113 Z2953 113),(R Z6626 u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3881,(R Z7361 u122 122),(R u15 Z318 15)⟩,⟨Z1248,Z4962,Z1248,Z1248⟩,⟨Z2304,(R Z5978 u68 68),Z2304,Z2304⟩,⟨(R u127 Z3153 127),(R (R Z6758 u68 68) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z512,Z4170,(R (R Z7639 u92 92) u110 110),Z512⟩,⟨Z1493,(R Z5173 u106 106),Z1493,Z1493⟩,⟨(R u113 Z2537 113),(R Z6150 u44 44),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3294 127),(R (R Z6876 u44 44) u68 68),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z695,Z4456,Z7745,Z695⟩,⟨Z1787,(R (R Z5395 u22 22) u86 86),Z1787,Z1787⟩,⟨(R u113 Z2733 113),(R Z6436 u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3506,(R Z7031 u110 110),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z146,Z3758,(R (R Z7243 u44 44) u82 82),Z146⟩,⟨(R u84 Z949 84),(R (R Z4793 u22 22) u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z2133 u106 106),(R Z5766 u100 100),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2991 u26 26),(R (R Z6676 u44 44) u110 110),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3998,(R Z7426 u92 92),(R (R Z377 u24 24) u40 40)⟩,⟨Z1341,(R Z5036 u106 106),Z1341,Z1341⟩,⟨Z2354,(R Z6023 u68 68),Z2354,Z2354⟩,⟨Z3199,(R Z6790 u68 68),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4268 u22 22) u86 86),(R (R Z7662 u44 44) u92 92),(R u79 Z557 79)⟩,⟨Z1536,(R (R Z5319 u22 22) u86 86),Z1536,Z1536⟩,⟨(R u113 Z2573 113),(R Z6195 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3326,(R Z6900 u122 122),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z726 15),Z4530,(R Z7768 u122 122),(R u15 Z726 15)⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z5413 u22 22) u86 86),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u102 Z2782 102),(R Z6514 u44 44),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3575,(R Z7067 u122 122),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,Z7131,(R u1 Z18 1)⟩,⟨(R u79 Z753 79),(R Z4654 u106 106),(R Z7809 u44 44),(R u79 Z753 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5503,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z2849 127),Z6564,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3826,(R Z7269 u82 82),(R u65 Z226 65)⟩,⟨Z1129,(R Z4885 u106 106),Z1129,Z1129⟩,⟨(R Z2214 u44 44),(R Z5840 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3073,(R Z6711 u122 122),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z441 65),Z4076,Z7476,(R u65 Z441 65)⟩,⟨Z1393,Z5094,Z1393,Z1393⟩,⟨(R (R Z2475 u40 40) u44 44),Z6071,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3249 127),(R (R Z6834 u44 44) u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4301 u22 22) u86 86),(R Z7693 u110 110),(R u15 Z621 15)⟩,⟨(R Z1631 u24 24),(R (R (R Z5356 u22 22) u86 86) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2652,Z6254,Z2652,Z2652⟩,⟨Z3420,(R (R Z6978 u92 92) u110 110),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z35,Z3670,(R Z7162 u122 122),Z35⟩,⟨(R u79 Z787 79),Z4708,(R (R Z7844 u44 44) u110 110),(R u79 Z787 79)⟩,⟨(R u104 Z2007 104),(R Z5709 u100 100),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 Z2897 104),Z6607,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u102 Z277 102),Z3863,(R Z7302 u44 44),(R u102 Z277 102)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z4944 u22 22) u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2278,(R Z5887 u82 82),Z2278,Z2278⟩,⟨(R (R Z3121 u92 92) u122 122),(R Z6740 u68 68),(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4126 u22 22) u86 86),(R Z7611 u122 122),(R Z482 u26 26)⟩,⟨Z1465,Z5144,Z1465,Z1465⟩,⟨(R u113 Z2525 113),Z6110,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),(R (R Z6852 u68 68) u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z676,Z4360,(R Z7728 u110 110),Z676⟩,⟨Z1727,(R (R (R (R Z5375 u22 22) u86 86) u100 100) u106 106),Z1727,Z1727⟩,⟨(R u49 Z2705 49),Z6320,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3467,(R Z7005 u110 110),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,(R (R Z7226 u82 82) u122 122),(R u1 Z89 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4755,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2089,Z5739,Z2089,Z2089⟩,⟨(R Z2961 u122 122),(R Z6656 u44 44),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u79 Z334 79),Z3885,(R Z7369 u122 122),(R u79 Z334 79)⟩,⟨(R u90 Z1262 90),Z4987,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2319,(R Z5991 u68 68),Z2319,Z2319⟩,⟨(R u127 Z3164 127),(R (R Z6762 u68 68) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4178,(R Z7646 u92 92),(R u15 Z519 15)⟩,⟨Z1497,Z5180,Z1497,Z1497⟩,⟨(R u49 Z2542 49),Z6162,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3299 127),(R (R (R Z6880 u68 68) u110 110) u122 122),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z703,(R Z4476 u100 100),Z7756,Z703⟩,⟨Z1808,(R (R (R Z5399 u22 22) u86 86) u106 106),Z1808,Z1808⟩,⟨(R u113 Z2744 113),(R Z6447 u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3522,(R Z7036 u122 122),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z156,Z3762,(R (R Z7247 u82 82) u122 122),Z156⟩,⟨Z969,(R (R Z4797 u22 22) u86 86),Z969,Z969⟩,⟨Z2142,(R (R Z5772 u100 100) u106 106),Z2142,Z2142⟩,⟨(R u63 Z3024 63),(R Z6684 u44 44),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4012 u100 100),Z7445,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1350,Z5051,Z1350,Z1350⟩,⟨Z2361,Z6030,Z2361,Z2361⟩,⟨Z3218,(R Z6815 u68 68),Z3218,Z3218⟩⟩,⟨⟨Z573,(R (R Z4272 u22 22) u86 86),(R (R Z7673 u44 44) u92 92),Z573⟩,⟨(R u90 Z1545 90),(R (R Z5324 u22 22) u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2597 49),(R Z6203 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3352,(R (R Z6912 u44 44) u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z731 15),(R Z4560 u100 100),(R Z7783 u110 110),(R u15 Z731 15)⟩,⟨Z1871,(R (R Z5417 u22 22) u86 86),Z1871,Z1871⟩,⟨(R u102 Z2793 102),Z6539,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3585,(R Z7081 u122 122),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,Z7135,(R u65 Z22 65)⟩,⟨(R u15 Z759 15),(R Z4662 u106 106),(R (R Z7814 u110 110) u122 122),(R u15 Z759 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5601 u106 106),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2859,Z6570,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z238 65),Z3830,(R (R Z7284 u44 44) u82 82),(R u65 Z238 65)⟩,⟨(R Z1151 u24 24),Z4897,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2224,(R Z5846 u106 106),Z2224,Z2224⟩,⟨Z3084,(R Z6720 u68 68),Z3084,Z3084⟩⟩,⟨⟨(R u65 Z450 65),(R Z4084 u100 100),Z7486,(R u65 Z450 65)⟩,⟨Z1413,Z5116,Z1413,Z1413⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6083 u44 44),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3253 127),(R (R Z6838 u68 68) u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z643,(R (R Z4306 u22 22) u86 86),Z7697,Z643⟩,⟨(R Z1655 u92 92),(R (R Z5361 u22 22) u86 86),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2659,Z6272,Z2659,Z2659⟩,⟨Z3437,Z6983,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3686,(R (R Z7166 u44 44) u122 122),(R u1 Z39 1)⟩,⟨(R u79 Z791 79),Z4724,(R (R Z7848 u44 44) u122 122),(R u79 Z791 79)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5714 u100 100),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6614 u110 110),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R Z294 u86 86),Z3873,(R (R Z7338 u44 44) u92 92),(R Z294 u86 86)⟩,⟨(R u88 Z1217 88),(R (R Z4948 u22 22) u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2291 u106 106),(R Z5954 u68 68),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u63 Z3125 63),(R Z6746 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z486,Z4140,(R (R Z7626 u44 44) u122 122),Z486⟩,⟨Z1478,(R Z5152 u100 100),Z1478,Z1478⟩,⟨(R u113 Z2529 113),Z6131,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3270 63),(R Z6860 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z686,Z4428,Z7735,Z686⟩,⟨(R Z1737 u38 38),(R (R (R Z5379 u22 22) u86 86) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2713 49),Z6338,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3493,Z7013,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3738,(R (R (R Z7233 u44 44) u82 82) u92 92),(R u1 Z103 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4767,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2099,Z5746,Z2099,Z2099⟩,⟨Z2976,Z6666,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z343 79),Z3950,Z7413,(R u79 Z343 79)⟩,⟨(R u90 Z1268 90),Z5008,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2342 u110 110),(R Z6000 u68 68),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3177,(R Z6773 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4254 u22 22) u86 86),(R Z7650 u92 92),(R u79 Z539 79)⟩,⟨Z1504,Z5188,Z1504,Z1504⟩,⟨(R u49 Z2546 49),(R Z6168 u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3318,(R Z6884 u82 82),Z3318,Z3318⟩⟩,⟨⟨Z711,Z4496,(R Z7760 u44 44),Z711⟩,⟨(R Z1814 u100 100),(R (R Z5404 u22 22) u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2755,(R Z6456 u92 92),Z2755,Z2755⟩,⟨Z3538,(R Z7044 u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3769,(R (R Z7253 u82 82) u110 110),(R Z165 u20 20)⟩,⟨Z1038,(R Z4831 u106 106),Z1038,Z1038⟩,⟨Z2146,(R Z5782 u100 100),Z2146,Z2146⟩,⟨(R u63 Z3037 63),(R Z6690 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z406,Z4028,Z7451,Z406⟩,⟨Z1357,(R (R Z5076 u22 22) u86 86),Z1357,Z1357⟩,⟨(R Z2370 u38 38),Z6038,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R Z3227 u110 110),(R (R Z6820 u68 68) u92 92),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z4276 u22 22) u86 86) u100 100),(R (R (R Z7678 u44 44) u92 92) u110 110),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5341 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2609 49),(R (R Z6218 u82 82) u110 110),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3373,Z6930,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z741 15),(R Z4576 u100 100),(R Z7788 u44 44),(R u15 Z741 15)⟩,⟨(R Z1893 u38 38),Z5440,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2808 63),Z6548,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3595,(R Z7110 u92 92),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,(R (R Z7117 u92 92) u122 122),(R u1 Z4 1)⟩,⟨(R u79 Z746 79),Z4628,(R (R Z7793 u110 110) u122 122),(R u79 Z746 79)⟩,⟨(R u102 Z1900 102),Z5461,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2823 63),(R Z6555 u110 110),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3799,(R (R Z7260 u44 44) u82 82),(R u1 Z200 1)⟩,⟨Z1064,(R Z4852 u106 106),Z1064,Z1064⟩,⟨(R Z2158 u44 44),(R Z5818 u106 106),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3056 127),(R (R Z6699 u110 110) u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4048,Z7458,(R u1 Z421 1)⟩,⟨Z1367,(R (R Z5082 u22 22) u86 86),Z1367,Z1367⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6054 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3234 63),(R (R Z6826 u68 68) u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z613 u68 68),(R (R Z4290 u22 22) u86 86),(R (R Z7683 u92 92) u110 110),(R Z613 u68 68)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5348 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2624 113),(R Z6227 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3394,Z6969,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3658,Z7143,(R u65 Z27 65)⟩,⟨(R u15 Z764 15),Z4682,(R Z7837 u110 110),(R u15 Z764 15)⟩,⟨Z1977,(R Z5625 u106 106),Z1977,Z1977⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6587 u110 110),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z258,Z3847,(R (R (R Z7289 u82 82) u110 110) u122 122),Z258⟩,⟨(R u88 Z1159 88),Z4917,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2236,Z5864,Z2236,Z2236⟩,⟨(R Z3095 u44 44),(R Z6728 u68 68),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z466,Z4100,Z7594,Z466⟩,⟨Z1447,Z5125,Z1447,Z1447⟩,⟨(R u49 Z2510 49),Z6091,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3258 127),(R (R Z6844 u68 68) u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4324,(R Z7704 u122 122),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5367 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u84 Z2680 84),Z6298,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3455,Z6995,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3707,(R Z7171 u122 122),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4740,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5730,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u49 Z2927 49),Z6622,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3878,(R Z7358 u110 110),(R u15 Z309 15)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4955,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2300,(R (R Z5964 u68 68) u82 82),Z2300,Z2300⟩,⟨(R u63 Z3140 63),(R (R Z6754 u68 68) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4162 u106 106),(R Z7633 u92 92),(R u90 Z499 90)⟩,⟨Z1490,Z5169,Z1490,Z1490⟩,⟨(R u113 Z2534 113),Z6139,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3291 127),(R (R Z6873 u68 68) u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z692,(R Z4444 u106 106),(R Z7740 u122 122),Z692⟩,⟨Z1782,(R (R Z5392 u22 22) u86 86),Z1782,Z1782⟩,⟨(R u113 Z2727 113),Z6418,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3501,(R Z7028 u44 44),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3746,(R Z7239 u82 82),(R u65 Z129 65)⟩,⟨(R Z940 u20 20),(R (R (R Z4789 u22 22) u86 86) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2121,(R (R Z5761 u100 100) u106 106),Z2121,Z2121⟩,⟨(R Z2988 u26 26),(R Z6672 u122 122),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z354,(R (R Z3987 u22 22) u86 86),(R Z7422 u122 122),Z354⟩,⟨(R (R (R u90 (R Z1338 u82 82) 90) u92 92) u122 122),(R Z5029 u106 106),(R (R (R u90 (R Z1338 u82 82) 90) u92 92) u122 122),(R (R (R u90 (R Z1338 u82 82) 90) u92 92) u122 122)⟩,⟨Z2349,(R (R Z6016 u68 68) u110 110),Z2349,Z2349⟩,⟨Z3196,(R Z6785 u68 68),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4264 u22 22) u86 86),(R Z7657 u92 92),(R u79 Z551 79)⟩,⟨Z1530,(R (R Z5315 u22 22) u86 86),Z1530,Z1530⟩,⟨(R u49 Z2551 49),(R (R Z6186 u82 82) u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3323,(R Z6896 u44 44),Z3323,Z3323⟩⟩,⟨⟨(R Z721 u110 110),Z4522,(R (R Z7765 u110 110) u122 122),(R Z721 u110 110)⟩,⟨Z1828,(R (R Z5409 u22 22) u86 86),Z1828,Z1828⟩,⟨(R (R Z2778 u22 22) u38 38),Z6494,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3559,(R Z7051 u82 82),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3620,Z7126,(R u1 Z11 1)⟩,⟨(R u79 Z750 79),Z4640,(R Z7804 u110 110),(R u79 Z750 79)⟩,⟨Z1911,(R Z5471 u100 100),Z1911,Z1911⟩,⟨(R u127 Z2841 127),Z6561,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3814,(R (R Z7264 u82 82) u122 122),(R u1 Z213 1)⟩,⟨(R Z1072 u86 86),Z4857,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2210 u44 44),(R Z5822 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3063 127),Z6703,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4060 u22 22) u86 86),Z7465,(R u65 Z434 65)⟩,⟨(R Z1389 u92 92),(R (R Z5086 u22 22) u86 86),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6066,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3244 63),(R Z6830 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),(R (R Z4298 u22 22) u86 86),Z7688,(R (R Z617 u68 68) u92 92)⟩,⟨(R Z1627 u24 24),(R (R Z5352 u22 22) u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2635 113),(R (R Z6232 u82 82) u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3412,(R Z6973 u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,(R Z7158 u44 44),(R u65 Z31 65)⟩,⟨(R u15 Z768 15),Z4696,(R Z7841 u122 122),(R u15 Z768 15)⟩,⟨(R Z2002 u40 40),Z5647,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u88 Z2889 88),Z6595,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3858,Z7297,(R (R Z271 u22 22) u38 38)⟩,⟨Z1167,(R (R Z4940 u22 22) u86 86),Z1167,Z1167⟩,⟨Z2241,Z5871,Z2241,Z2241⟩,⟨Z3114,(R (R Z6736 u68 68) u92 92),Z3114,Z3114⟩⟩,⟨⟨Z477,Z4112,Z7602,Z477⟩,⟨Z1455,(R Z5141 u106 106),Z1455,Z1455⟩,⟨(R u49 Z2518 49),(R Z6099 u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3263 127),(R Z6848 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4348,(R Z7724 u44 44),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5371 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u84 Z2691 84),Z6312,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3463,Z6999,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,(R Z7194 u82 82),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4748,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2083,(R Z5735 u106 106),Z2083,Z2083⟩,⟨(R u113 Z2955 113),(R Z6627 u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3882,(R Z7365 u44 44),(R u15 Z320 15)⟩,⟨(R Z1257 u26 26),Z4964,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2316,(R Z5979 u68 68),Z2316,Z2316⟩,⟨(R u127 Z3154 127),(R (R (R Z6759 u44 44) u68 68) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4172,(R Z7641 u92 92),(R u15 Z513 15)⟩,⟨Z1494,(R Z5174 u106 106),Z1494,Z1494⟩,⟨(R u113 Z2538 113),(R Z6154 u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3295 127),(R (R (R Z6877 u44 44) u68 68) u122 122),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z696,Z4458,Z7746,Z696⟩,⟨Z1788,(R (R Z5396 u22 22) u86 86),Z1788,Z1788⟩,⟨(R u113 Z2738 113),Z6442,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3517,(R Z7032 u110 110),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z148,Z3759,(R (R Z7244 u82 82) u110 110),Z148⟩,⟨(R u84 Z950 84),(R (R Z4794 u22 22) u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z2134 u106 106),(R (R Z5769 u100 100) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3018,(R Z6678 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4000,(R (R Z7429 u44 44) u92 92),(R (R Z378 u24 24) u40 40)⟩,⟨Z1343,(R Z5038 u106 106),Z1343,Z1343⟩,⟨Z2355,(R Z6024 u68 68),Z2355,Z2355⟩,⟨Z3200,(R Z6808 u68 68),Z3200,Z3200⟩⟩,⟨⟨Z562,(R (R Z4269 u22 22) u86 86),(R Z7664 u92 92),Z562⟩,⟨(R u90 Z1538 90),(R (R (R Z5320 u22 22) u86 86) u106 106),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R (R Z2593 u82 82) u122 122),(R Z6196 u82 82),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3327,(R (R Z6905 u82 82) u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z727 15),Z4534,(R Z7771 u44 44),(R u15 Z727 15)⟩,⟨(R Z1841 u40 40),(R (R Z5414 u22 22) u86 86),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u102 Z2787 102),Z6534,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3578,Z7072,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,(R Z7132 u44 44),(R u65 Z19 65)⟩,⟨(R u79 Z754 79),(R Z4656 u106 106),(R Z7810 u44 44),(R u79 Z754 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5591 u106 106),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2850 127),(R Z6566 u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3827,(R (R Z7279 u82 82) u110 110),(R u65 Z227 65)⟩,⟨Z1141,(R Z4887 u106 106),Z1141,Z1141⟩,⟨Z2217,(R Z5843 u106 106),Z2217,Z2217⟩,⟨Z3075,(R Z6713 u68 68),Z3075,Z3075⟩⟩,⟨⟨(R u65 Z446 65),Z4078,(R Z7480 u44 44),(R u65 Z446 65)⟩,⟨Z1400,Z5098,Z1400,Z1400⟩,⟨(R (R Z2476 u40 40) u44 44),Z6072,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3250 127),(R (R Z6835 u68 68) u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4302 u22 22) u86 86),Z7694,(R u15 Z622 15)⟩,⟨(R u88 Z1646 88),(R (R Z5357 u22 22) u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2653,Z6255,Z2653,Z2653⟩,⟨Z3432,(R Z6979 u92 92),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3680,(R (R Z7163 u44 44) u110 110),(R u1 Z36 1)⟩,⟨(R u79 Z788 79),Z4712,(R (R (R Z7845 u44 44) u110 110) u122 122),(R u79 Z788 79)⟩,⟨(R u104 Z2009 104),(R (R Z5710 u100 100) u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u88 Z2898 88),Z6608,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u102 Z282 102),Z3864,Z7322,(R u102 Z282 102)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R (R Z4945 u22 22) u86 86) u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2287,Z5915,Z2287,Z2287⟩,⟨(R Z3122 u92 92),(R Z6742 u68 68),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4127 u22 22) u86 86),Z7621,(R Z483 u26 26)⟩,⟨Z1469,Z5146,Z1469,Z1469⟩,⟨(R u113 Z2526 113),Z6112,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3267 63),(R Z6854 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z679,Z4368,Z7730,Z679⟩,⟨(R Z1734 u38 38),(R (R (R Z5376 u22 22) u86 86) u100 100),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2706 49),Z6328,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3488,Z7006,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3724,(R (R Z7227 u82 82) u92 92),(R u1 Z90 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4757,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2090,Z5742,Z2090,Z2090⟩,⟨Z2966,(R Z6658 u110 110),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z335 79),Z3886,(R (R Z7388 u44 44) u110 110),(R u79 Z335 79)⟩,⟨(R u90 Z1264 90),Z4988,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2338,(R Z5994 u68 68),Z2338,Z2338⟩,⟨(R u127 Z3165 127),(R (R (R Z6763 u68 68) u82 82) u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4180,(R (R Z7647 u44 44) u92 92),(R u15 Z524 15)⟩,⟨Z1499,Z5183,Z1499,Z1499⟩,⟨(R u49 Z2543 49),Z6163,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3300 127),(R Z6881 u68 68),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z705,Z4484,Z7757,Z705⟩,⟨Z1809,(R (R (R Z5400 u22 22) u86 86) u106 106),Z1809,Z1809⟩,⟨(R u113 Z2745 113),(R Z6453 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3524,(R (R Z7041 u82 82) u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z159,Z3763,(R Z7248 u82 82),Z159⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4798 u22 22) u86 86),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2143,(R (R Z5773 u100 100) u106 106),Z2143,Z2143⟩,⟨(R u63 Z3025 63),(R (R Z6686 u44 44) u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4018,(R Z7448 u44 44),(R u88 Z393 88)⟩,⟨Z1351,Z5052,Z1351,Z1351⟩,⟨Z2364,Z6031,Z2364,Z2364⟩,⟨(R (R Z3224 u110 110) u122 122),(R Z6816 u68 68),(R (R Z3224 u110 110) u122 122),(R (R Z3224 u110 110) u122 122)⟩⟩,⟨⟨Z579,(R (R (R Z4273 u22 22) u86 86) u100 100),(R (R Z7674 u92 92) u110 110),Z579⟩,⟨(R Z1550 u86 86),(R (R Z5325 u22 22) u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2598 49),(R Z6204 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3357,(R (R Z6913 u82 82) u110 110),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4564 u100 100) u106 106),Z7784,(R u15 Z732 15)⟩,⟨Z1885,Z5432,Z1885,Z1885⟩,⟨(R u102 Z2796 102),Z6540,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3589,(R Z7106 u122 122),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R Z7136 u122 122),(R u65 Z23 65)⟩,⟨(R u15 Z760 15),(R Z4664 u106 106),Z7815,(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5603,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2860,Z6571,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z239 65),Z3831,(R (R Z7285 u44 44) u82 82),(R u65 Z239 65)⟩,⟨(R Z1153 u24 24),Z4900,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2225,(R Z5847 u106 106),Z2225,Z2225⟩,⟨Z3086,(R Z6721 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z452 65),Z4090,(R Z7568 u92 92),(R u65 Z452 65)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5117 u100 100),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u104 Z2497 104),(R Z6086 u110 110),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u127 Z3254 127),(R Z6839 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4308 u22 22) u86 86),(R Z7700 u44 44),(R u79 Z645 79)⟩,⟨Z1659,(R (R Z5362 u22 22) u86 86),Z1659,Z1659⟩,⟨Z2661,(R Z6278 u110 110),Z2661,Z2661⟩,⟨Z3439,(R Z6987 u44 44),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3688,(R Z7167 u110 110),(R u1 Z40 1)⟩,⟨(R u79 Z792 79),Z4728,(R Z7849 u110 110),(R u79 Z792 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5715 u100 100),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6615 u110 110),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z300,Z3874,Z7343,Z300⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z4949 u22 22) u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R (R Z2292 u100 100) u106 106),(R Z5955 u68 68),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R u63 Z3126 63),(R (R Z6747 u68 68) u122 122),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u90 Z488 90),Z4144,(R (R Z7629 u110 110) u122 122),(R u90 Z488 90)⟩,⟨Z1479,(R Z5153 u100 100),Z1479,Z1479⟩,⟨(R u113 Z2530 113),Z6132,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3271 63),(R (R Z6862 u68 68) u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z688,(R Z4430 u100 100),(R Z7736 u44 44),Z688⟩,⟨(R u102 Z1757 102),(R (R (R Z5380 u22 22) u86 86) u100 100),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2717 49),Z6342,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3495,(R Z7023 u110 110),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3739,(R (R (R Z7234 u82 82) u92 92) u110 110),(R u1 Z104 1)⟩,⟨Z917,(R (R Z4784 u22 22) u86 86),Z917,Z917⟩,⟨Z2102,Z5747,Z2102,Z2102⟩,⟨Z2977,Z6667,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z344 79),Z3974,Z7414,(R u79 Z344 79)⟩,⟨Z1287,Z5009,Z1287,Z1287⟩,⟨(R Z2343 u110 110),(R Z6006 u68 68),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3182,(R (R Z6774 u44 44) u68 68),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4255 u22 22) u86 86),(R (R Z7651 u92 92) u122 122),(R u79 Z543 79)⟩,⟨Z1510,Z5189,Z1510,Z1510⟩,⟨(R u49 Z2547 49),(R Z6170 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3319,(R Z6889 u92 92),Z3319,Z3319⟩⟩,⟨⟨Z714,Z4500,(R Z7761 u44 44),Z714⟩,⟨(R Z1815 u100 100),(R (R Z5405 u22 22) u86 86),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2764,(R (R Z6474 u44 44) u92 92),Z2764,Z2764⟩,⟨Z3540,(R Z7047 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3773,(R Z7254 u82 82),(R Z166 u20 20)⟩,⟨(R Z1044 u22 22),Z4835,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2153,(R Z5783 u100 100),Z2153,Z2153⟩,⟨(R u127 Z3045 127),(R Z6694 u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4032,(R Z7452 u122 122),(R u1 Z408 1)⟩,⟨Z1361,(R (R Z5077 u22 22) u86 86),Z1361,Z1361⟩,⟨Z2401,Z6042,Z2401,Z2401⟩,⟨(R (R Z3228 u110 110) u122 122),(R (R Z6821 u68 68) u92 92),(R (R Z3228 u110 110) u122 122),(R (R Z3228 u110 110) u122 122)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4282 u22 22) u86 86),(R (R Z7679 u44 44) u92 92),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5342 u22 22) u86 86) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),(R (R Z6219 u82 82) u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3375,Z6936,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z742 79),(R Z4578 u100 100),(R Z7789 u44 44),(R u79 Z742 79)⟩,⟨(R Z1894 u38 38),Z5441,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2811 63),(R Z6550 u44 44),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3596,(R Z7112 u92 92),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3617,Z7118,(R u1 Z5 1)⟩,⟨(R u79 Z747 79),Z4632,Z7794,(R u79 Z747 79)⟩,⟨(R u102 Z1901 102),Z5462,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2824 63),(R Z6556 u110 110),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3808,(R (R Z7261 u82 82) u110 110),(R u1 Z201 1)⟩,⟨Z1065,Z4853,Z1065,Z1065⟩,⟨(R Z2160 u44 44),(R Z5819 u106 106),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u127 Z3057 127),(R (R Z6700 u110 110) u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4052,(R Z7460 u122 122),(R u1 Z423 1)⟩,⟨Z1382,(R (R Z5083 u22 22) u86 86),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6059,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3237 63),(R (R Z6827 u68 68) u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4292 u22 22) u86 86),(R (R (R Z7684 u92 92) u110 110) u122 122),(R Z614 u92 92)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5349 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2632 113),(R Z6228 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3395,(R Z6970 u122 122),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3660,(R Z7144 u122 122),(R u65 Z28 65)⟩,⟨(R u15 Z765 15),Z4684,(R Z7838 u110 110),(R u15 Z765 15)⟩,⟨Z1989,Z5630,Z1989,Z1989⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6588 u110 110),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z268 u22 22),Z3848,(R Z7290 u82 82),(R Z268 u22 22)⟩,⟨(R u88 Z1161 88),Z4919,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2237,Z5865,Z2237,Z2237⟩,⟨(R Z3096 u44 44),(R Z6729 u68 68),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z470,Z4104,Z7595,Z470⟩,⟨Z1452,(R Z5131 u106 106),Z1452,Z1452⟩,⟨(R u49 Z2511 49),Z6094,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3259 127),(R Z6845 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4332 u100 100),Z7709,(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5368 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u84 Z2682 84),(R Z6302 u92 92),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3456,(R Z6996 u44 44),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,(R Z7172 u122 122),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4743,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5731,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u49 Z2932 49),Z6623,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3879,Z7359,(R u15 Z314 15)⟩,⟨Z1235,(R Z4956 u100 100),Z1235,Z1235⟩,⟨Z2302,(R Z5967 u68 68),Z2302,Z2302⟩,⟨(R u127 Z3151 127),(R (R Z6755 u68 68) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4164 u106 106),(R Z7637 u92 92),(R u90 Z502 90)⟩,⟨Z1491,Z5170,Z1491,Z1491⟩,⟨(R u113 Z2535 113),Z6140,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3292 127),(R (R (R Z6874 u44 44) u68 68) u110 110),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z693,Z4448,(R Z7743 u44 44),Z693⟩,⟨Z1783,(R (R Z5393 u22 22) u86 86),Z1783,Z1783⟩,⟨(R u113 Z2731 113),(R Z6430 u44 44),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3503,(R Z7029 u44 44),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3749,(R Z7240 u82 82),(R u65 Z130 65)⟩,⟨(R Z941 u20 20),(R (R Z4791 u22 22) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2130 u106 106),(R Z5763 u100 100),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2989 u26 26),(R (R Z6674 u44 44) u110 110),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z364,(R (R Z3988 u22 22) u86 86),(R Z7424 u92 92),Z364⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u122 122),Z5033,(R (R u90 (R Z1339 u82 82) 90) u122 122),(R (R u90 (R Z1339 u82 82) 90) u122 122)⟩,⟨Z2351,(R Z6018 u68 68),Z2351,Z2351⟩,⟨Z3197,(R (R Z6788 u44 44) u68 68),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4266 u22 22) u86 86),(R Z7658 u92 92),(R u79 Z555 79)⟩,⟨(R u90 Z1532 90),(R (R Z5316 u22 22) u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2568 113),(R Z6190 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3324,(R Z6897 u110 110),Z3324,Z3324⟩⟩,⟨⟨(R Z722 u110 110),(R Z4526 u106 106),Z7766,(R Z722 u110 110)⟩,⟨Z1834,(R (R Z5411 u22 22) u86 86),Z1834,Z1834⟩,⟨(R (R Z2779 u22 22) u38 38),Z6502,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3561,(R (R Z7052 u82 82) u122 122),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3632,(R Z7127 u122 122),(R u1 Z12 1)⟩,⟨(R u79 Z751 79),Z4648,(R Z7807 u122 122),(R u79 Z751 79)⟩,⟨Z1923,Z5484,Z1923,Z1923⟩,⟨(R u127 Z2846 127),Z6562,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3817,(R (R Z7267 u44 44) u82 82),(R u65 Z221 65)⟩,⟨(R Z1074 u86 86),(R (R Z4861 u100 100) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2211 u44 44),Z5824,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3068,(R Z6705 u122 122),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z437 65),Z4064,Z7466,(R u65 Z437 65)⟩,⟨(R Z1390 u92 92),(R (R Z5087 u22 22) u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2454,Z6067,Z2454,Z2454⟩,⟨(R u63 Z3247 63),(R Z6831 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z618,(R (R Z4299 u22 22) u86 86),Z7691,Z618⟩,⟨Z1629,(R (R (R Z5353 u22 22) u86 86) u100 100),Z1629,Z1629⟩,⟨(R u113 Z2636 113),Z6234,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3417,(R Z6976 u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3666,(R Z7159 u110 110),(R u65 Z32 65)⟩,⟨(R u79 Z785 79),Z4698,(R Z7842 u122 122),(R u79 Z785 79)⟩,⟨(R u104 Z2004 104),Z5648,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u88 Z2892 88),Z6596,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3860,Z7298,(R (R Z272 u22 22) u38 38)⟩,⟨Z1168,(R (R Z4941 u22 22) u86 86),Z1168,Z1168⟩,⟨Z2274,Z5872,Z2274,Z2274⟩,⟨(R (R Z3119 u92 92) u122 122),(R Z6738 u68 68),(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨(R Z480 u26 26),Z4120,Z7603,(R Z480 u26 26)⟩,⟨Z1456,Z5142,Z1456,Z1456⟩,⟨(R u49 Z2520 49),(R Z6102 u82 82),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3264,(R Z6850 u68 68),Z3264,Z3264⟩⟩,⟨⟨Z669,Z4352,(R (R Z7726 u44 44) u122 122),Z669⟩,⟨Z1712,(R (R Z5372 u22 22) u86 86),Z1712,Z1712⟩,⟨(R Z2694 u100 100),Z6314,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3464,(R Z7000 u122 122),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3719,(R (R Z7198 u82 82) u110 110),(R (R Z87 u68 68) u82 82)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4749,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2084,(R Z5736 u106 106),Z2084,Z2084⟩,⟨(R u113 Z2956 113),(R Z6628 u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3883,(R Z7366 u110 110),(R u79 Z328 79)⟩,⟨(R Z1259 u26 26),Z4980,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2317,(R Z5986 u68 68),Z2317,Z2317⟩,⟨(R u127 Z3162 127),(R (R (R Z6760 u68 68) u82 82) u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4174,(R (R Z7642 u92 92) u122 122),(R u15 Z517 15)⟩,⟨Z1495,(R Z5175 u106 106),Z1495,Z1495⟩,⟨(R u113 Z2540 113),(R Z6156 u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3296 127),(R (R Z6878 u68 68) u110 110),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z697,Z4460,(R Z7754 u44 44),Z697⟩,⟨Z1789,(R (R (R Z5397 u22 22) u86 86) u106 106),Z1789,Z1789⟩,⟨(R u113 Z2739 113),(R Z6445 u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3519,(R (R Z7033 u110 110) u122 122),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z152,Z3760,(R Z7245 u82 82),Z152⟩,⟨(R u84 Z951 84),(R (R Z4795 u22 22) u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2135,(R (R Z5770 u100 100) u106 106),Z2135,Z2135⟩,⟨(R u63 Z3019 63),(R Z6680 u44 44),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4004,(R Z7431 u92 92),(R (R Z379 u24 24) u40 40)⟩,⟨Z1344,(R Z5039 u106 106),Z1344,Z1344⟩,⟨Z2358,(R (R Z6026 u68 68) u122 122),Z2358,Z2358⟩,⟨Z3201,(R Z6809 u68 68),Z3201,Z3201⟩⟩,⟨⟨Z565,(R (R Z4270 u22 22) u86 86),(R Z7665 u92 92),Z565⟩,⟨(R u90 Z1539 90),(R (R Z5321 u22 22) u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2594,(R Z6198 u82 82),Z2594,Z2594⟩,⟨Z3328,(R Z6906 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z728 15),Z4542,(R Z7775 u122 122),(R u15 Z728 15)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5415 u22 22) u86 86),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2790,Z6535,Z2790,Z2790⟩,⟨Z3579,Z7074,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R Z7133 u110 110),(R u65 Z20 65)⟩,⟨(R u79 Z757 79),(R Z4658 u106 106),(R (R Z7811 u44 44) u122 122),(R u79 Z757 79)⟩,⟨(R u102 Z1956 102),(R Z5598 u100 100),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2852 127),(R Z6567 u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3828,(R (R Z7282 u82 82) u122 122),(R u65 Z232 65)⟩,⟨Z1142,(R Z4888 u106 106),Z1142,Z1142⟩,⟨Z2218,(R Z5844 u106 106),Z2218,Z2218⟩,⟨Z3080,(R (R Z6714 u68 68) u82 82),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z447 65),Z4080,(R Z7483 u110 110),(R u65 Z447 65)⟩,⟨Z1401,Z5101,Z1401,Z1401⟩,⟨(R Z2477 u44 44),Z6078,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3251 127),(R Z6836 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4303 u22 22) u86 86),Z7695,(R u15 Z630 15)⟩,⟨(R u88 Z1647 88),(R (R Z5359 u22 22) u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2655,Z6262,Z2655,Z2655⟩,⟨Z3434,(R Z6980 u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3683,(R Z7164 u44 44),(R u1 Z37 1)⟩,⟨(R u79 Z789 79),Z4716,(R Z7846 u44 44),(R u79 Z789 79)⟩,⟨(R u104 Z2010 104),(R Z5712 u100 100),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u88 Z2900 88),(R Z6611 u44 44),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u102 Z288 102),Z3866,(R Z7331 u122 122),(R u102 Z288 102)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z4946 u22 22) u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R (R Z2289 u100 100) u106 106),Z5922,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R (R Z3123 u92 92) u122 122),(R (R Z6744 u68 68) u110 110),(R (R Z3123 u92 92) u122 122),(R (R Z3123 u92 92) u122 122)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4128 u22 22) u86 86),(R Z7622 u122 122),(R Z484 u26 26)⟩,⟨Z1470,Z5147,Z1470,Z1470⟩,⟨(R u113 Z2527 113),Z6120,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3268 63),(R (R Z6855 u68 68) u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z680,Z4424,(R Z7731 u122 122),Z680⟩,⟨(R Z1735 u38 38),(R (R (R Z5377 u22 22) u86 86) u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2707 49),(R Z6334 u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3489,Z7007,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R (R Z7228 u82 82) u92 92),(R u1 Z91 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4761 u106 106),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2093,Z5743,Z2093,Z2093⟩,⟨Z2968,(R Z6659 u110 110),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z3910 u22 22) u86 86),(R (R Z7391 u44 44) u122 122),(R u79 Z340 79)⟩,⟨(R u90 Z1265 90),Z5004,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2339,(R Z5998 u68 68),Z2339,Z2339⟩,⟨(R u127 Z3166 127),(R Z6768 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4188,(R (R Z7648 u92 92) u110 110),(R u15 Z525 15)⟩,⟨Z1500,Z5185,Z1500,Z1500⟩,⟨(R u49 Z2544 49),Z6164,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3316,(R (R Z6882 u68 68) u122 122),Z3316,Z3316⟩⟩,⟨⟨Z708,(R Z4488 u106 106),(R Z7758 u122 122),Z708⟩,⟨(R Z1812 u100 100),(R (R (R Z5401 u22 22) u86 86) u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2750,(R Z6454 u92 92),Z2750,Z2750⟩,⟨Z3525,(R Z7042 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3764,(R Z7251 u82 82),(R Z162 u20 20)⟩,⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92),Z4827,(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92)⟩,⟨Z2144,(R Z5775 u100 100),Z2144,Z2144⟩,⟨(R u63 Z3031 63),(R (R Z6687 u44 44) u122 122),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4020,(R Z7449 u110 110),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1355,(R (R Z5073 u22 22) u86 86),Z1355,Z1355⟩,⟨Z2367,(R Z6034 u82 82),Z2367,Z2367⟩,⟨(R Z3225 u122 122),(R (R Z6817 u68 68) u122 122),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z582,(R (R (R Z4274 u22 22) u86 86) u100 100),(R Z7676 u92 92),Z582⟩,⟨Z1553,(R (R Z5326 u22 22) u86 86),Z1553,Z1553⟩,⟨(R u49 Z2606 49),(R Z6210 u82 82),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3359,(R Z6914 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z735 15),(R Z4568 u100 100),(R Z7786 u122 122),(R u15 Z735 15)⟩,⟨Z1886,(R Z5433 u100 100),Z1886,Z1886⟩,⟨(R Z2801 u86 86),Z6546,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3591,(R Z7107 u92 92),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,Z7139,(R u65 Z24 65)⟩,⟨(R u15 Z761 15),(R Z4672 u106 106),(R Z7816 u122 122),(R u15 Z761 15)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5604,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2870,Z6572,Z2870,Z2870⟩⟩,⟨⟨Z244,Z3832,(R (R (R Z7286 u44 44) u82 82) u122 122),Z244⟩,⟨(R Z1154 u24 24),(R (R Z4905 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2229,(R Z5849 u106 106),Z2229,Z2229⟩,⟨Z3089,(R Z6722 u68 68),Z3089,Z3089⟩⟩,⟨⟨Z459,Z4092,(R (R Z7577 u92 92) u122 122),Z459⟩,⟨(R (R Z1416 u20 20) u26 26),Z5119,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u104 Z2498 104),(R Z6087 u110 110),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3255 127),(R Z6840 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4310 u22 22) u86 86),(R Z7701 u110 110),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5363 u22 22) u86 86) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2664,(R Z6280 u110 110),Z2664,Z2664⟩,⟨Z3445,Z6989,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3697,(R Z7168 u110 110),(R u1 Z41 1)⟩,⟨(R u79 Z793 79),Z4733,(R (R Z7850 u110 110) u122 122),(R u79 Z793 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5716 u100 100),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2912,(R Z6616 u110 110),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z302 15),Z3875,Z7344,(R u15 Z302 15)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z4950 u22 22) u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2293 u100 100),(R Z5960 u68 68),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R u63 Z3127 63),(R (R Z6748 u68 68) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4146,Z7630,(R u90 Z491 90)⟩,⟨Z1480,(R Z5156 u100 100),Z1480,Z1480⟩,⟨(R u113 Z2531 113),Z6134,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3272 63),(R (R Z6869 u44 44) u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z689,(R Z4432 u100 100),(R Z7737 u110 110),Z689⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R (R Z5381 u22 22) u86 86) u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2718 49),Z6344,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3496,Z7025,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3741,(R (R Z7235 u82 82) u92 92),(R u65 Z126 65)⟩,⟨Z934,(R (R Z4786 u22 22) u86 86),Z934,Z934⟩,⟨Z2104,Z5748,Z2104,Z2104⟩,⟨Z2979,Z6668,Z2979,Z2979⟩⟩,⟨⟨(R u79 Z346 79),Z3976,Z7415,(R u79 Z346 79)⟩,⟨(R u90 Z1320 90),(R Z5013 u100 100),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2344 u110 110),(R Z6008 u68 68),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3185,(R (R Z6778 u68 68) u122 122),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4256 u22 22) u86 86),(R Z7654 u92 92),(R u79 Z544 79)⟩,⟨Z1516,Z5191,Z1516,Z1516⟩,⟨(R u49 Z2548 49),(R Z6174 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3320,Z6890,Z3320,Z3320⟩⟩,⟨⟨Z718,Z4504,(R (R Z7762 u44 44) u122 122),Z718⟩,⟨Z1817,(R (R Z5406 u22 22) u86 86),Z1817,Z1817⟩,⟨(R Z2775 u22 22),(R (R Z6476 u44 44) u92 92),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3542,(R (R Z7048 u44 44) u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3774,(R Z7255 u82 82),(R Z167 u20 20)⟩,⟨(R Z1046 u22 22),Z4836,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2154,(R Z5784 u100 100),Z2154,Z2154⟩,⟨(R u127 Z3049 127),(R Z6695 u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4036,Z7453,(R u1 Z414 1)⟩,⟨Z1362,(R (R (R Z5078 u22 22) u86 86) u100 100),Z1362,Z1362⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6043,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R (R Z3229 u110 110) u122 122),(R (R Z6823 u68 68) u92 92),(R (R Z3229 u110 110) u122 122),(R (R Z3229 u110 110) u122 122)⟩⟩,⟨⟨Z595,(R (R Z4284 u22 22) u86 86),(R (R Z7680 u44 44) u92 92),Z595⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5344 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2621 113),(R (R Z6220 u82 82) u110 110),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3378,Z6938,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z743 79),(R Z4580 u100 100),(R (R Z7790 u44 44) u122 122),(R u79 Z743 79)⟩,⟨(R Z1896 u38 38),(R Z5454 u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2814 63),(R Z6551 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3613,(R (R Z7114 u92 92) u110 110),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3618,Z7120,(R u1 Z8 1)⟩,⟨(R u79 Z748 79),Z4636,(R Z7795 u122 122),(R u79 Z748 79)⟩,⟨(R u102 Z1905 102),Z5463,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2826 63),Z6558,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3810,(R Z7262 u82 82),(R u1 Z211 1)⟩,⟨(R Z1070 u86 86),Z4855,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2162 u44 44),(R Z5820 u106 106),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3061 127),Z6701,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4058 u22 22) u86 86),Z7462,(R u1 Z424 1)⟩,⟨Z1387,(R (R Z5084 u22 22) u86 86),Z1387,Z1387⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6062,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3238 63),(R (R (R Z6828 u68 68) u92 92) u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),(R (R Z4294 u22 22) u86 86),(R Z7685 u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨Z1606,(R (R Z5350 u22 22) u86 86),Z1606,Z1606⟩,⟨(R u113 Z2633 113),(R (R Z6230 u82 82) u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3397,(R Z6971 u92 92),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,Z7149,(R u65 Z29 65)⟩,⟨(R u15 Z766 15),Z4692,(R (R Z7839 u110 110) u122 122),(R u15 Z766 15)⟩,⟨Z1990,(R Z5634 u106 106),Z1990,Z1990⟩,⟨(R (R Z2885 u24 24) u40 40),Z6590,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z269 u38 38),Z3849,(R (R Z7291 u82 82) u122 122),(R Z269 u38 38)⟩,⟨(R u88 Z1162 88),(R (R Z4937 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2238,Z5868,Z2238,Z2238⟩,⟨(R Z3097 u44 44),(R (R Z6730 u68 68) u122 122),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z472,Z4108,(R Z7596 u122 122),Z472⟩,⟨Z1453,(R Z5138 u100 100),Z1453,Z1453⟩,⟨(R u49 Z2514 49),Z6095,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),(R Z6846 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4340,(R Z7718 u44 44),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5369 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u84 Z2686 84),Z6310,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3458,(R Z6997 u110 110),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R (R Z7183 u44 44) u82 82),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4744 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5733 u106 106),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u113 Z2952 113),Z6624,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3880,Z7360,(R u15 Z315 15)⟩,⟨Z1247,Z4958,Z1247,Z1247⟩,⟨Z2303,(R Z5970 u68 68),Z2303,Z2303⟩,⟨(R u127 Z3152 127),(R (R Z6756 u68 68) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4168,(R (R Z7638 u44 44) u92 92),(R Z507 u106 106)⟩,⟨Z1492,(R Z5172 u106 106),Z1492,Z1492⟩,⟨(R u113 Z2536 113),Z6148,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3293 127),(R (R Z6875 u44 44) u68 68),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z694,Z4452,(R Z7744 u110 110),Z694⟩,⟨Z1786,(R (R Z5394 u22 22) u86 86),Z1786,Z1786⟩,⟨(R u113 Z2732 113),(R Z6434 u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3505,(R (R Z7030 u44 44) u122 122),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3756,(R Z7242 u82 82),(R Z139 u68 68)⟩,⟨(R u84 Z948 84),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2131 u106 106),(R Z5764 u100 100),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2990 u26 26),(R (R Z6675 u44 44) u110 110),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3992,(R Z7425 u92 92),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u122 122),Z5034,(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u122 122)⟩,⟨Z2352,(R Z6022 u68 68),Z2352,Z2352⟩,⟨Z3198,(R (R Z6789 u68 68) u110 110),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4267 u22 22) u86 86),(R (R Z7659 u92 92) u122 122),(R u79 Z556 79)⟩,⟨(R u90 Z1533 90),(R (R (R Z5317 u22 22) u86 86) u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2570 113),(R Z6194 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3325,Z6899,Z3325,Z3325⟩⟩,⟨⟨(R Z723 u110 110),(R Z4528 u106 106),(R Z7767 u122 122),(R Z723 u110 110)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5412 u22 22) u86 86),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2781,Z6512,Z2781,Z2781⟩,⟨Z3572,Z7058,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,Z7128,(R u1 Z15 1)⟩,⟨(R u79 Z752 79),(R Z4652 u106 106),(R (R Z7808 u44 44) u110 110),(R u79 Z752 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5487,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u127 Z2847 127),Z6563,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3823,(R (R Z7268 u82 82) u110 110),(R u65 Z225 65)⟩,⟨Z1075,(R Z4884 u106 106),Z1075,Z1075⟩,⟨(R Z2212 u44 44),(R Z5839 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3071,(R Z6707 u122 122),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z440 65),Z4072,(R Z7467 u122 122),(R u65 Z440 65)⟩,⟨(R Z1392 u92 92),Z5089,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2470,Z6070,Z2470,Z2470⟩,⟨(R u127 Z3248 127),(R Z6833 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4300 u22 22) u86 86),(R Z7692 u44 44),(R u15 Z619 15)⟩,⟨(R Z1630 u24 24),(R (R Z5355 u22 22) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2647,Z6253,Z2647,Z2647⟩,⟨Z3418,(R (R Z6977 u44 44) u92 92),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3668,Z7160,(R u65 Z34 65)⟩,⟨(R u79 Z786 79),Z4700,(R (R Z7843 u44 44) u110 110),(R u79 Z786 79)⟩,⟨(R u104 Z2006 104),Z5658,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6599 u122 122),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3861,Z7299,(R (R Z273 u22 22) u38 38)⟩,⟨Z1181,(R (R (R Z4942 u22 22) u86 86) u100 100),Z1181,Z1181⟩,⟨Z2275,Z5882,Z2275,Z2275⟩,⟨(R (R Z3120 u92 92) u122 122),(R Z6739 u68 68),(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩⟩,⟨⟨Z481,(R (R Z4125 u22 22) u86 86),(R Z7604 u122 122),Z481⟩,⟨Z1464,Z5143,Z1464,Z1464⟩,⟨(R u49 Z2524 49),Z6108,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3265 63),(R (R Z6851 u44 44) u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z671,Z4356,(R Z7727 u110 110),Z671⟩,⟨Z1726,(R (R (R Z5374 u22 22) u86 86) u100 100),Z1726,Z1726⟩,⟨Z2700,Z6318,Z2700,Z2700⟩,⟨Z3465,(R Z7004 u44 44),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3721,(R (R Z7222 u44 44) u82 82),Z88⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4752 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2087,(R Z5737 u106 106),Z2087,Z2087⟩,⟨(R u113 Z2958 113),(R Z6654 u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3884,Z7368,(R u79 Z331 79)⟩,⟨(R Z1260 u26 26),Z4983,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2318,(R Z5990 u68 68),Z2318,Z2318⟩,⟨(R u127 Z3163 127),(R (R Z6761 u68 68) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4176,(R Z7643 u92 92),(R u15 Z518 15)⟩,⟨Z1496,(R Z5177 u106 106),Z1496,Z1496⟩,⟨Z2541,Z6158,Z2541,Z2541⟩,⟨(R u127 Z3297 127),(R (R Z6879 u68 68) u110 110),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z702,Z4468,(R Z7755 u110 110),Z702⟩,⟨Z1791,(R (R (R Z5398 u22 22) u86 86) u106 106),Z1791,Z1791⟩,⟨(R u113 Z2743 113),(R Z6446 u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3521,Z7034,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z154,Z3761,(R Z7246 u82 82),Z154⟩,⟨(R u84 Z952 84),(R (R Z4796 u22 22) u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2141,(R (R Z5771 u100 100) u106 106),Z2141,Z2141⟩,⟨(R u63 Z3023 63),(R Z6683 u44 44),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4006,Z7444,(R u88 Z382 88)⟩,⟨Z1345,Z5044,Z1345,Z1345⟩,⟨Z2360,(R (R Z6027 u68 68) u122 122),Z2360,Z2360⟩,⟨Z3212,(R (R Z6813 u44 44) u68 68),Z3212,Z3212⟩⟩,⟨⟨Z567,(R (R Z4271 u22 22) u86 86),(R (R Z7666 u92 92) u122 122),Z567⟩,⟨Z1542,(R (R Z5323 u22 22) u86 86),Z1542,Z1542⟩,⟨(R u49 Z2596 49),(R Z6202 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3351,(R Z6907 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z730 15),(R Z4558 u100 100),(R Z7782 u44 44),(R u15 Z730 15)⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z5416 u22 22) u86 86),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u102 Z2791 102),Z6538,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3582,(R Z7077 u44 44),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,Z7134,(R u65 Z21 65)⟩,⟨Z758,(R Z4660 u106 106),(R Z7812 u110 110),Z758⟩,⟨(R u102 Z1960 102),Z5600,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2855,(R Z6568 u122 122),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z237 65),Z3829,(R (R (R Z7283 u44 44) u82 82) u110 110),(R u65 Z237 65)⟩,⟨(R Z1150 u24 24),Z4894,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2219,(R Z5845 u106 106),Z2219,Z2219⟩,⟨Z3082,(R (R Z6719 u68 68) u92 92),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z449 65),(R Z4082 u100 100),(R (R Z7485 u110 110) u122 122),(R u65 Z449 65)⟩,⟨Z1404,Z5115,Z1404,Z1404⟩,⟨(R Z2478 u40 40),Z6079,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3252 127),(R Z6837 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4304 u22 22) u86 86),(R Z7696 u122 122),(R u15 Z634 15)⟩,⟨(R u88 Z1652 88),(R (R Z5360 u22 22) u86 86),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2658,Z6264,Z2658,Z2658⟩,⟨Z3436,(R (R Z6981 u92 92) u122 122),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3684,(R Z7165 u44 44),(R u1 Z38 1)⟩,⟨(R u79 Z790 79),Z4720,(R (R Z7847 u44 44) u122 122),(R u79 Z790 79)⟩,⟨Z2029,(R Z5713 u100 100),Z2029,Z2029⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6612 u44 44),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u102 Z291 102),Z3868,(R Z7333 u92 92),(R u102 Z291 102)⟩,⟨(R u88 Z1216 88),(R (R Z4947 u22 22) u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R Z2290 u100 100) u106 106),Z5930,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨Z3124,(R Z6745 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R Z485 u26 26),Z4132,(R (R Z7623 u44 44) u110 110),(R Z485 u26 26)⟩,⟨Z1471,(R (R Z5150 u100 100) u106 106),Z1471,Z1471⟩,⟨(R u113 Z2528 113),Z6130,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),(R (R Z6858 u44 44) u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z682,Z4426,Z7733,Z682⟩,⟨Z1736,(R (R (R Z5378 u22 22) u86 86) u100 100),Z1736,Z1736⟩,⟨(R u49 Z2712 49),(R Z6336 u110 110),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3491,(R Z7008 u122 122),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R (R Z7229 u82 82) u92 92),(R u1 Z92 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z4764,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2096,Z5744,Z2096,Z2096⟩,⟨Z2971,(R Z6660 u110 110),Z2971,Z2971⟩⟩,⟨⟨(R u79 Z341 79),Z3922,(R Z7397 u122 122),(R u79 Z341 79)⟩,⟨(R u90 Z1267 90),Z5006,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2340,(R Z5999 u68 68),Z2340,Z2340⟩,⟨Z3175,(R Z6769 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4253 u22 22) u86 86),(R Z7649 u92 92),(R u15 Z531 15)⟩,⟨Z1503,Z5186,Z1503,Z1503⟩,⟨(R u49 Z2545 49),(R Z6166 u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3317,(R (R Z6883 u68 68) u122 122),Z3317,Z3317⟩⟩,⟨⟨Z709,Z4492,(R (R Z7759 u44 44) u110 110),Z709⟩,⟨(R Z1813 u100 100),(R (R (R Z5402 u22 22) u86 86) u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2753,(R Z6455 u92 92),Z2753,Z2753⟩,⟨Z3536,(R Z7043 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3765,(R (R Z7252 u44 44) u82 82),(R Z164 u20 20)⟩,⟨Z1023,Z4830,Z1023,Z1023⟩,⟨Z2145,(R Z5779 u100 100),Z2145,Z2145⟩,⟨(R u63 Z3036 63),(R (R Z6688 u44 44) u122 122),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4024 u106 106),Z7450,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1356,(R (R Z5075 u22 22) u86 86),Z1356,Z1356⟩,⟨(R Z2369 u38 38),(R Z6035 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R (R Z3226 u110 110) u122 122),(R (R Z6819 u68 68) u92 92),(R (R Z3226 u110 110) u122 122),(R (R Z3226 u110 110) u122 122)⟩⟩,⟨⟨(R Z587 u44 44),(R (R (R Z4275 u22 22) u86 86) u100 100),(R (R Z7677 u92 92) u122 122),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5340 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2607 49),(R (R Z6214 u44 44) u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3372,(R Z6927 u44 44),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z739 15),(R Z4572 u100 100),(R (R Z7787 u44 44) u110 110),(R u15 Z739 15)⟩,⟨(R Z1892 u38 38),(R Z5436 u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2806,Z6547,Z2806,Z2806⟩,⟨Z3594,(R Z7108 u92 92),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3652,(R Z7141 u110 110),(R u65 Z25 65)⟩,⟨(R u15 Z762 15),Z4676,(R (R Z7833 u44 44) u110 110),(R u15 Z762 15)⟩,⟨(R u102 Z1969 102),Z5607,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2880 u40 40),Z6580,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z247,Z3842,(R (R Z7287 u82 82) u110 110),Z247⟩,⟨(R u88 Z1156 88),Z4908,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2230,(R Z5851 u106 106),Z2230,Z2230⟩,⟨(R Z3092 u44 44),(R (R Z6726 u44 44) u68 68),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z460,(R Z4096 u106 106),Z7588,Z460⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5120 u106 106),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R Z2503 u110 110),(R Z6088 u110 110),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R u127 Z3256 127),(R Z6842 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4312 u22 22) u86 86),Z7702,(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5365 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2670 u20 20),Z6286,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3451,Z6990,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3701,(R (R Z7169 u110 110) u122 122),(R u1 Z42 1)⟩,⟨(R u79 Z794 79),(R (R Z4735 u22 22) u86 86),(R (R Z7851 u110 110) u122 122),(R u79 Z794 79)⟩,⟨(R u104 Z2064 104),(R Z5725 u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u49 Z2920 49),Z6618,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3876,Z7353,(R u15 Z305 15)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z4951 u22 22) u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R (R Z2294 u100 100) u106 106),(R (R Z5962 u68 68) u82 82),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨(R u63 Z3128 63),(R (R (R Z6752 u68 68) u82 82) u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z496,(R Z4152 u100 100),(R Z7631 u122 122),Z496⟩,⟨Z1481,(R Z5165 u106 106),Z1481,Z1481⟩,⟨(R u113 Z2532 113),Z6136,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3273 63),(R (R Z6870 u68 68) u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z690,Z4438,Z7738,Z690⟩,⟨Z1765,(R (R (R Z5390 u22 22) u86 86) u106 106),Z1765,Z1765⟩,⟨(R u49 Z2719 49),Z6410,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3498,(R Z7026 u122 122),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3742,(R (R Z7236 u82 82) u92 92),(R u65 Z127 65)⟩,⟨Z935,(R (R Z4787 u22 22) u86 86),Z935,Z935⟩,⟨Z2107,Z5749,Z2107,Z2107⟩,⟨Z2986,(R Z6670 u122 122),Z2986,Z2986⟩⟩,⟨⟨Z349,Z3980,Z7417,Z349⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R Z5014 u100 100) u106 106),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R Z2345 u110 110),(R (R Z6014 u68 68) u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3194,(R Z6783 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4262 u22 22) u86 86),(R (R Z7655 u44 44) u92 92),(R u79 Z545 79)⟩,⟨(R u90 Z1527 90),Z5192,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2549 49),(R Z6176 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3321,Z6891,Z3321,Z3321⟩⟩,⟨⟨(R Z719 u110 110),Z4512,(R Z7763 u110 110),(R Z719 u110 110)⟩,⟨Z1821,(R (R Z5407 u22 22) u86 86),Z1821,Z1821⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6486 u92 92),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3543,(R (R Z7049 u82 82) u110 110),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z194,Z3793,(R (R Z7256 u82 82) u122 122),Z194⟩,⟨(R Z1048 u22 22),(R Z4849 u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2155,(R Z5785 u100 100),Z2155,Z2155⟩,⟨(R u127 Z3050 127),(R (R Z6697 u110 110) u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4038,(R Z7456 u44 44),(R u1 Z415 1)⟩,⟨Z1364,(R (R Z5080 u22 22) u86 86),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6050,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3232 63),(R (R (R Z6824 u44 44) u68 68) u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z604,(R (R (R Z4287 u22 22) u86 86) u106 106),(R (R (R Z7681 u44 44) u92 92) u122 122),Z604⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5345 u22 22) u86 86) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2622 113),(R Z6222 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3380,(R Z6941 u44 44),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z744 79),(R Z4588 u100 100),(R Z7791 u110 110),(R u79 Z744 79)⟩,⟨Z1897,Z5456,Z1897,Z1897⟩,⟨(R u63 Z2815 63),(R Z6552 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3614,(R Z7115 u92 92),Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35244 ok35244)

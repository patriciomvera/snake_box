import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s35741 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 97860561813552) (lf 57349)) (node (lf 2214797329) (lf 963849490866044944) (lf 2214797329) (lf 2214797329)) (node (lf 99740291233317385788735498) (lf 9298239982621621616704) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250155) (lf 1098953083654012936) (lf 16846250155) (lf 16846250155))) (node (node (lf 9739988966106397196292) (lf 3408225) (lf 9003056044246666379320) (lf 9739988966106397196292)) (node (lf 102816082649227) (lf 1135002771930857496) (lf 102816082649227) (lf 102816082649227)) (node (lf 6241820755) (lf 1004423672310235144) (lf 6241820755) (lf 6241820755)) (node (lf 16846332147) (lf 828739301008506892) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035244966473436856328) (lf 107212852920344) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 93696104730989123407855638) (lf 8855274910680699322396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765561280206010400794) (lf 122609103093796) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1153058410315284712) (lf 990873288056373268) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6107389979) (lf 1135007172595253302) (lf 6107389979) (lf 6107389979)) (node (lf 35738222010417) (lf 9298140893534214635566) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925315) (lf 127558314950716) (lf 1925315) (lf 1925315)) (node (lf 2023615) (lf 127550328635428) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1138823) (lf 3359035) (lf 134148203708464) (lf 1138823)) (node (lf 1466531) (lf 9150368766067990708240) (lf 1466531) (lf 1466531)) (node (lf 59928551661581) (lf 1117024657037197388) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980484325) (lf 909801896485978120) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476787339) (lf 3260781) (lf 1044950569250865212) (lf 11476787339)) (node (lf 91277957943850287122137102) (lf 927847081589604376) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327672045637) (lf 1004411577950584844) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936101522781798484) (lf 945832893065068556) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5570256915) (lf 117660831105048) (lf 5570256915) (lf 5570256915)) (node (lf 4362543159) (lf 1116978477548535836) (lf 4362543159) (lf 4362543159)) (node (lf 8389369947) (lf 1004411579695415334) (lf 8389369947) (lf 8389369947)) (node (lf 16846315707) (lf 8117477200926966628372) (lf 16846315707) (lf 16846315707))) (node (node (lf 33537050976269) (lf 927848738507571264) (lf 33537050976269) (lf 33537050976269)) (node (lf 1614019) (lf 8855364996966898057270) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 1099000917913403462) (lf 6778560549) (lf 6778560549)) (node (lf 17249050865) (lf 1062960569982205988) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483134469) (lf 3227973) (lf 1044956066809086000) (lf 2483134469)) (node (lf 3825524773) (lf 1116971880478769168) (lf 3825524773) (lf 3825524773)) (node (lf 16040714439) (lf 9150666041026793046100) (lf 16040714439) (lf 16040714439)) (node (lf 16040714415) (lf 7231952413996934955016) (lf 16040714415) (lf 16040714415))) (node (node (lf 86321394720907) (lf 3539321) (lf 9002920942854914785348) (lf 86321394720907)) (node (lf 4362477585) (lf 1080977167783411736) (lf 4362477585) (lf 4362477585)) (node (lf 1098999269653364884) (lf 122605479002132) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980549845) (lf 7453367388276404027404) (lf 16980549845) (lf 16980549845))) (node (node (lf 10182728842672787832836) (lf 981874339434151964) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33539064487979) (lf 9297978763947629002798) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053766813) (lf 122609103093808) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658419772) (lf 1044926379994693668) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 720662262378037388) (lf 136347495530531) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027736550504854511682) (lf 1116994970222952506) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638257831) (lf 1099000919389798492) (lf 15638257831) (lf 15638257831)) (node (lf 3211529) (lf 91263492030502) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764852231) (lf 3490127) (lf 8560235103986494619698) (lf 4764852231)) (node (lf 7046897713) (lf 85767007469592) (lf 7046897713) (lf 7046897713)) (node (lf 120410953392339) (lf 1004379691844468744) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194345) (lf 8707745983091911983112) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956871) (lf 734172510832263184) (lf 9003002010946742485066) (lf 9731956871)) (node (lf 12416606357) (lf 1135039055815114776) (lf 12416606357) (lf 12416606357)) (node (lf 9076798001593970114710) (lf 1099000914557960212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 747678904554389524) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159251) (lf 1080971124630487086) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860061) (lf 981880382318805038) (lf 68723570860061) (lf 68723570860061)) (node (lf 876647) (lf 1044957721042681906) (lf 876647) (lf 876647)) (node (lf 1056891) (lf 882803388063301668) (lf 1056891) (lf 1056891))) (node (node (lf 1826977) (lf 1080983768276009050) (lf 1826977) (lf 1826977)) (node (lf 1908935) (lf 7822347334334842257472) (lf 1908935) (lf 1908935)) (node (lf 16712016101) (lf 7231790284410349322248) (lf 16712016101) (lf 16712016101)) (node (lf 3326229) (lf 8560172046994641551398) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 548869) (lf 3260715) (lf 882806686598234160) (lf 548869)) (node (lf 270353) (lf 1134986279256260624) (lf 270353) (lf 270353)) (node (lf 981897982089117834) (lf 1117005965339246668) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727060930667) (lf 7231871349203642138632) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1138699) (lf 3514795) (lf 990899676335603772) (lf 1138699)) (node (lf 1392780) (lf 1080963973643681816) (lf 1392780) (lf 1392780)) (node (lf 51132995625029) (lf 1062972116733624328) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880243) (lf 945832893064970252) (lf 16577880243) (lf 16577880243))) (node (node (lf 88520417976457) (lf 102265520603160) (lf 88520417976457) (lf 88520417976457)) (node (lf 135802102669491) (lf 7600923335263932383260) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139091) (lf 122610311200804) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410315186360) (lf 8560090972305744085012) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12550643867) (lf 102265520750650) (lf 12550643867) (lf 12550643867)) (node (lf 96718788228421268288176160) (lf 837769591349788726) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1597603) (lf 1004418178778546244) (lf 1597603) (lf 1597603)) (node (lf 2105473) (lf 945863679390810148) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1204363) (lf 3277117) (lf 1044942872669356080) (lf 1204363)) (node (lf 30239724199943) (lf 7084387473004291375120) (lf 30239724199943) (lf 30239724199943)) (node (lf 12249124504285601153036) (lf 9150539936938691559502) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584210991) (lf 1062924286098276360) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624500363) (lf 3482023) (lf 1098999263142838332) (lf 13624500363)) (node (lf 131403384938639) (lf 1080969471201902616) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330785989) (lf 990896930777956364) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712114419) (lf 1098955282677366796) (lf 16712114419) (lf 16712114419))) (node (node (lf 10403094675) (lf 136350381572120) (lf 10403094675) (lf 10403094675)) (node (lf 8120639543) (lf 9298113862040845713436) (lf 8120639543) (lf 8120639543)) (node (lf 6241820749) (lf 1044940128051331110) (lf 6241820749) (lf 6241820749)) (node (lf 9298289549712696230074) (lf 8560235087493820203028) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85835946946058649289785356) (lf 981890282822516800) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1613893) (lf 9150666024534118629430) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 1044957722653294666) (lf 16443613413) (lf 16443613413)) (node (lf 17248952513) (lf 1044956066809085988) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 1099005860212703280) (lf 4630814725)) (node (lf 3288653833) (lf 9150539902853831098384) (lf 3288653833) (lf 3288653833)) (node (lf 16174932113) (lf 9150566962934502342742) (lf 16174932113) (lf 16174932113)) (node (lf 62129856946225) (lf 8117396129536604045320) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9731940485) (lf 3391869) (lf 9002956971651933814852) (lf 9731940485)) (node (lf 1466419) (lf 981901273039798296) (lf 1466419) (lf 1466419)) (node (lf 5839151175) (lf 1004403881905946644) (lf 5839151175) (lf 5839151175)) (node (lf 8121147479) (lf 8707745985290935238668) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981046450943836164) (lf 1116999920441557020) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 94905178124558541550665754) (lf 9297996778346138517550) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138553297944732) (lf 122610311200816) (lf 138553297944732) (lf 138553297944732)) (node (lf 139105067245789) (lf 882798990016725028) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 990878240020267148) (lf 138551552344140) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14430101703) (lf 8855401027962940342330) (lf 14430101703) (lf 14430101703)) (node (lf 16577781927) (lf 630578717843881992) (lf 16577781927) (lf 16577781927)) (node (lf 3293453) (lf 1044926379994775590) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10134560903) (lf 3277139) (lf 9003056040948131495986) (lf 10134560903)) (node (lf 10920940896786848186376) (lf 981870486713761816) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 120410819158163) (lf 860278797419986952) (lf 120410819158163) (lf 120410819158163)) (node (lf 17248952553) (lf 8560199052099731406856) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892706443) (lf 878301992559493136) (lf 13892706443) (lf 13892706443)) (node (lf 12349489300) (lf 783712102170083356) (lf 12349489300) (lf 12349489300)) (node (lf 991319) (lf 12818186276) (lf 991319) (lf 991319)) (node (lf 8121131113) (lf 81367887282196) (lf 8121131113) (lf 8121131113))) (node (node (lf 14429905047) (lf 1135014320159031342) (lf 14429905047) (lf 14429905047)) (node (lf 1423205656064114716) (lf 7822347324439237607470) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 942115) (lf 891817741928415288) (lf 942115) (lf 942115)) (node (lf 14093889000144529899582) (lf 990889780730806308) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 1826971) (lf 1117024659922944112) (lf 1826971) (lf 1826971)) (node (lf 1613961) (lf 7896161332227578953792) (lf 1613961) (lf 1613961)) (node (lf 7315742795) (lf 747672307484622856) (lf 7315742795) (lf 7315742795)) (node (lf 3391773) (lf 8560199068592405823526) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 155659) (lf 3162419) (lf 1044936275599491120) (lf 155659)) (node (lf 12953329809) (lf 702640711807500304) (lf 12953329809) (lf 12953329809)) (node (lf 51132458688581) (lf 1117009263874179148) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429734148749317144652) (lf 765686706665242632) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 5033271307) (lf 3260771) (lf 909835981346619452) (lf 5033271307)) (node (lf 15839084684) (lf 102259682131992) (lf 15839084684) (lf 15839084684)) (node (lf 46734814781461) (lf 122604942032908) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056519836713138) (lf 1098955282677268492) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 720655664502898824) (lf 10939367448) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135801968418983) (lf 8855301932278463594524) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675210) (lf 129757338239012) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615675) (lf 7305793440084505690132) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627467) (lf 1080966176089964602) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620231119008) (lf 7822284278442500816950) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852597349) (lf 1098986074036666436) (lf 7852597349) (lf 7852597349)) (node (lf 8658067521) (lf 1098986069003108388) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597587) (lf 3408193) (lf 945866977925742640) (lf 1597587)) (node (lf 127005338427527) (lf 864770298393133072) (lf 127005338427527) (lf 127005338427527)) (node (lf 43435743043599) (lf 9150566958536455831630) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194347) (lf 7231925392399170682888) (lf 16175194347) (lf 16175194347))) (node (node (lf 42332338626571) (lf 3195253) (lf 7748524331441874059332) (lf 42332338626571)) (node (lf 1071961176664227982) (lf 116553870311448) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 117112149942421) (lf 1062954524816015372) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104933028069) (lf 8117396131735627300876) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161207443) (lf 819744752848519196) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023577) (lf 9298122869240100470812) (lf 66524816023577) (lf 66524816023577)) (node (lf 6241755165) (lf 860288695306485802) (lf 6241755165) (lf 6241755165)) (node (lf 68727732019293) (lf 9003001981259928535060) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 85837127663781805736230924) (lf 1116999922857476160) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11953940561512599404548) (lf 7600923351756606799930) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892455) (lf 1044957723190165586) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 1099008059235991588) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 3162443) (lf 7748524321546269409330) (lf 10000375941)) (node (lf 7046750217) (lf 9298122862643030704144) (lf 7046750217) (lf 7046750217)) (node (lf 50033618231379) (lf 9298276023513268551766) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132323242088) (lf 882780298319200264) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1171471) (lf 3539325) (lf 8707908145663846449220) (lf 1171471)) (node (lf 11289920815357025861650) (lf 981902372551442456) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 5839052823) (lf 909832138022010900) (lf 5839052823) (lf 5839052823)) (node (lf 16712130803) (lf 7748542315054057996300) (lf 16712130803) (lf 16712130803))) (node (node (lf 14295408787) (lf 837765199141748782) (lf 14295408787) (lf 14295408787)) (node (lf 138001260044443) (lf 7896071250339426730030) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827031) (lf 134153237332016) (lf 1827031) (lf 1827031)) (node (lf 141304224653533) (lf 107756703318052) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 270351) (lf 963886881576763476) (lf 270351) (lf 270351)) (node (lf 14430036103) (lf 9298276008120105762874) (lf 14430036103) (lf 14430036103)) (node (lf 7584161893) (lf 8559919828922833928200) (lf 7584161893) (lf 7584161893)) (node (lf 3457297) (lf 7453286337776762372134) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355835527) (lf 3359067) (lf 8117450199120411656248) (lf 13355835527)) (node (lf 10994736881380318601250) (lf 819750793317302296) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 133605092909203) (lf 122604673695752) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255348851) (lf 8560280116893024223240) (lf 8255348851) (lf 8255348851))) (node (node (lf 7600842263877932630150) (lf 878307490117713936) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16376021140) (lf 9150368772665060474908) (lf 16376021140) (lf 16376021140)) (node (lf 696345) (lf 105015708942372) (lf 696345) (lf 696345)) (node (lf 113643749955258445950943288) (lf 1044916484390027284) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1677893641) (lf 878307492667850806) (lf 1677893641) (lf 1677893641)) (node (lf 516155) (lf 7896161322331974303790) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 1044940129259290680) (lf 1990885) (lf 1990885)) (node (lf 2105567) (lf 882806686598234148) (lf 2105567) (lf 2105567))) (node (node (lf 1564815) (lf 702640708586242064) (lf 1564815) (lf 1564815)) (node (lf 50033081294923) (lf 8043744292016778559552) (lf 50033081294923) (lf 50033081294923)) (node (lf 7181262891) (lf 74770817515528) (lf 7181262891) (lf 7181262891)) (node (lf 3408159) (lf 8707854085975643488294) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3326259) (lf 108856349261872) (lf 1138821)) (node (lf 352291) (lf 783705505100316688) (lf 352291) (lf 352291)) (node (lf 51132458688525) (lf 1117010363385823308) (lf 51132458688525) (lf 51132458688525)) (node (lf 16980484331) (lf 828737101985349640) (lf 16980484331) (lf 16980484331))) (node (node (lf 9597722763) (lf 3211625) (lf 945866977925742652) (lf 9597722763)) (node (lf 25841409253391) (lf 1080966172666970136) (lf 25841409253391) (lf 25841409253391)) (node (lf 6241820693) (lf 860285394758287372) (lf 6241820693) (lf 6241820693)) (node (lf 112434676557187077582389332) (lf 76969840869388) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3422724115) (lf 116559171977240) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925142) (lf 954848888547278876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 105014500917286) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599019) (lf 8560172037099036901396) (lf 16980599019) (lf 16980599019))) (node (node (lf 1286173) (lf 1135014320964337722) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 9298023804341949300790) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 1004423676470984774) (lf 7315693637) (lf 7315693637)) (node (lf 1056881) (lf 1098987168514752548) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 1098989367538040880) (lf 1409359877)) (node (lf 1035923583015338118) (lf 9298023783451228373008) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1504262753983447054) (lf 8855401042256591503444) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16040943823) (lf 8117369107938839773192) (lf 16040943823) (lf 16040943823))) (node (node (lf 81000833945388945089052676) (lf 3342709) (lf 7748542345840383574084) (lf 81000833945388945089052676)) (node (lf 7583703087) (lf 136347495530520) (lf 7583703087) (lf 7583703087)) (node (lf 134705007206549) (lf 122605478903828) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712114405) (lf 909804095509331980) (lf 16712114405) (lf 16712114405))) (node (node (lf 7748434236364146507923) (lf 878307490923020316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 9298239962830412316700) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718556701) (lf 12818284592) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329366077) (lf 91263491948580) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88521223348365) (lf 117653516156963) (lf 88521223348365) (lf 88521223348365)) (node (lf 14295801989) (lf 9298023806540972556346) (lf 14295801989) (lf 14295801989)) (node (lf 6912794663) (lf 1099000918718709842) (lf 6912794663) (lf 6912794663)) (node (lf 3318163) (lf 7453250308979743342630) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 3457357) (lf 7748542335944778924082) (lf 1105927)) (node (lf 3825508361) (lf 783712100156669976) (lf 3825508361) (lf 3825508361)) (node (lf 102158438020456222141603906) (lf 122606687084582) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132323209264) (lf 7453367386077380771848) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 5301723147) (lf 3506559) (lf 8560235117180634153034) (lf 5301723147)) (node (lf 12550824083) (lf 1080983764853276696) (lf 12550824083) (lf 12550824083)) (node (lf 1108007568553951430) (lf 1044940126843371540) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880279) (lf 8560280119092047478796) (lf 16577880279) (lf 16577880279))) (node (node (lf 954848892909928580) (lf 954858789453594670) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1126004372998013082) (lf 9298023799943902789678) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 843877) (lf 1004410480989077554) (lf 843877) (lf 843877)) (node (lf 1153060609606975708) (lf 120952453464100) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1319067) (lf 1080981571400237142) (lf 1319067) (lf 1319067)) (node (lf 8486466157489704943750) (lf 981890277923455040) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175145191) (lf 666607514862911496) (lf 16175145191) (lf 16175145191)) (node (lf 3178773) (lf 990883183661121574) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7305658333200028598407) (lf 3490139) (lf 8117477220718175928376) (lf 7305658333200028598407)) (node (lf 11745452171) (lf 954858784151683096) (lf 11745452171) (lf 11745452171)) (node (lf 8929188018558074372242) (lf 1004410478170505224) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986896947) (lf 7748299120674179547148) (lf 7986896947) (lf 7986896947))) (node (node (lf 10035172900632860393480) (lf 1080971122617221136) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 30239992635415) (lf 8855256896282189807644) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 122608700391460) (lf 1794139) (lf 1794139)) (node (lf 141303956283625) (lf 828743699055116308) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1269787) (lf 981884785264377910) (lf 1269787) (lf 1269787)) (node (lf 1564859) (lf 8043744282121173909550) (lf 1564859) (lf 1564859)) (node (lf 1990887) (lf 122608700391484) (lf 1990887) (lf 1990887)) (node (lf 2056415) (lf 1062950674377408548) (lf 2056415) (lf 2056415))) (node (node (lf 2214830105) (lf 864770297587499024) (lf 2214830105) (lf 2214830105)) (node (lf 58829979639883) (lf 8855419045659984740416) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726059) (lf 945830694041714696) (lf 15906726059) (lf 15906726059)) (node (lf 3195173) (lf 882798990016872490) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90117) (lf 3424553) (lf 882803388063301680) (lf 90117)) (node (lf 4362346521) (lf 981863889643962384) (lf 4362346521) (lf 4362346521)) (node (lf 129207314800843) (lf 9298276011418640646208) (lf 129207314800843) (lf 129207314800843)) (node (lf 15772246187) (lf 747672308155727880) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731907719) (lf 3440993) (lf 891820483057057852) (lf 9731907719)) (node (lf 129205167055019) (lf 864791188308672536) (lf 129205167055019) (lf 129205167055019)) (node (lf 5704933445) (lf 1044909887320481800) (lf 5704933445) (lf 5704933445)) (node (lf 16443662547) (lf 882782497342259212) (lf 16443662547) (lf 16443662547))) (node (node (lf 79724190736521) (lf 95668450738200) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407757334) (lf 9150422815860589019164) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12765696388745191374874) (lf 115461539381284) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 9445854497302812360888) (lf 1044916484390125588) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85232590957988797898440714) (lf 1135014320695902262) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35738222010401) (lf 9150666020136072118318) (lf 35738222010401) (lf 35738222010401)) (node (lf 1925283) (lf 1004411581708681284) (lf 1925283) (lf 1925283)) (node (lf 1958111) (lf 134148203708452) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1204359) (lf 3506491) (lf 909834881834975280) (lf 1204359)) (node (lf 1315106069256880132) (lf 9297942718657935556624) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 59929625468941) (lf 1135039055815114828) (lf 59929625468941) (lf 59929625468941)) (node (lf 1135039063399416036) (lf 945830694041813000) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624270987) (lf 3285391) (lf 1098993765584617532) (lf 13624270987)) (node (lf 91277957943849737030778894) (lf 954868679756480536) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132995510293) (lf 909832137485139980) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936103172250566740) (lf 990868890009862156) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5570453523) (lf 119859854393368) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558553) (lf 1134992876326453276) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241869853) (lf 1004413778718703654) (lf 6241869853) (lf 6241869853)) (node (lf 16846250203) (lf 8560199058696801173524) (lf 16846250203) (lf 16846250203))) (node (node (lf 51129237020685) (lf 954870336271843392) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630403) (lf 7896161326730020814902) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 1004418179181199434) (lf 15906709733) (lf 15906709733)) (node (lf 17249050817) (lf 1098989367538040868) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630618117) (lf 3260741) (lf 1062970465587003440) (lf 4630618117)) (node (lf 2617548809) (lf 1134986279256686608) (lf 2617548809) (lf 2617548809)) (node (lf 8781650092016033906830) (lf 9298239993616737894484) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855513644349823500462) (lf 7305739390291907379208) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731940491) (lf 3187075) (lf 8117513256112264724548) (lf 9731940491)) (node (lf 7583834161) (lf 1117005965339246616) (lf 7583834161) (lf 7583834161)) (node (lf 1098995421161226388) (lf 860285395295158292) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443547861) (lf 7748515293456293724172) (lf 16443547861) (lf 16443547861))) (node (node (lf 83418980732527781374738436) (lf 981891931620196380) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 67624059232299) (lf 7084387489496965791790) (lf 67624059232299) (lf 67624059232299)) (node (lf 139103053717661) (lf 115461539381296) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792889672658288700) (lf 1062940778772611108) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117288054694580748428) (lf 136347495530563) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027664488512300269574) (lf 1135009369000869946) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911047) (lf 1062977070374420584) (lf 16040911047) (lf 16040911047)) (node (lf 3293449) (lf 882796790993518630) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764917767) (lf 3539279) (lf 9002956961756329164850) (lf 4764917767)) (node (lf 7046832137) (lf 927827290380009496) (lf 7046832137) (lf 7046832137)) (node (lf 133605092925651) (lf 1004384089891045384) (lf 133605092925651) (lf 133605092925651)) (node (lf 141303419347177) (lf 9002893888271801679880) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11745239183) (lf 878287698908119056) (lf 9003002015344788996178) (lf 11745239183)) (node (lf 16443187379) (lf 1135043453861691416) (lf 16443187379) (lf 16443187379)) (node (lf 712789) (lf 105014500835364) (lf 712789) (lf 712789)) (node (lf 9150697582724241866934) (lf 81367081975828) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642899) (lf 1116988376039227438) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311901) (lf 1080959575597350958) (lf 68723839311901) (lf 68723839311901)) (node (lf 942183) (lf 1099000916571226162) (lf 942183) (lf 942183)) (node (lf 1056879) (lf 891810587452260388) (lf 1056879) (lf 1056879))) (node (node (lf 1269911) (lf 1117012567442522202) (lf 1269911) (lf 1269911)) (node (lf 1630345) (lf 7896134310629814681664) (lf 1630345) (lf 1630345)) (node (lf 16712081641) (lf 7748299118475156291592) (lf 16712081641) (lf 16712081641)) (node (lf 3424537) (lf 8707745999584586399782) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 90119) (lf 3309867) (lf 909828284765110320) (lf 90119)) (node (lf 532513) (lf 6420169578360718196752) (lf 532513) (lf 532513)) (node (lf 1053955576127045770) (lf 963886874261880908) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727060930661) (lf 8117315064743311228936) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1006739467) (lf 3539297) (lf 1044942872669356092) (lf 1006739467)) (node (lf 1933482) (lf 1116992771199516696) (lf 1933482) (lf 1933482)) (node (lf 64327672045651) (lf 1099000913752653832) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315731) (lf 990868890009763852) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731940489) (lf 107214866432024) (lf 9731940489) (lf 9731940489)) (node (lf 101717107859607) (lf 7822284264148849655836) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439131) (lf 127556167467044) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410180968632) (lf 8560117993903508357140) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14698127515) (lf 927848738104918074) (lf 14698127515) (lf 14698127515)) (node (lf 96718788228421268019740704) (lf 7822257256844736544822) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8929278100447367282850) (lf 1004423676336767044) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067577) (lf 990899676335603748) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1335435) (lf 3326269) (lf 1062957271447273520) (lf 1335435)) (node (lf 56628540203047) (lf 837748700628860944) (lf 56628540203047) (lf 56628540203047)) (node (lf 12249124504285601103884) (lf 8855401038958056620110) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7449960527) (lf 1098953083654111240) (lf 7449960527) (lf 7449960527))) (node (node (lf 7453250302387237781643) (lf 3506545) (lf 1062977062656868412) (lf 7453250302387237781643)) (node (lf 855780147877691534) (lf 1116998268757737496) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134705007206611) (lf 1004423672578670604) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664576213) (lf 7231952416195958210572) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013707411) (lf 136352529055768) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 8043744272225569259548) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389369941) (lf 1044957720237375526) (lf 8389369941) (lf 8389369941)) (node (lf 2072701) (lf 9002956945263654748180) (lf 2072701) (lf 2072701))) (node (node (lf 85837127537679366701088780) (lf 981891934036115520) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 55531042086981) (lf 9298239977124063477814) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676933) (lf 1062972121162809418) (lf 15906676933) (lf 15906676933)) (node (lf 1157563659344281792) (lf 1062970465587003428) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 9463472261) (lf 3211591) (lf 1099008059235991600) (lf 9463472261)) (node (lf 7046832167) (lf 9298113855443775946768) (lf 7046832167) (lf 7046832167)) (node (lf 1974417) (lf 9298140915524447191126) (lf 1974417) (lf 1974417)) (node (lf 62129856913457) (lf 8560117987306438590472) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10537279629) (lf 3416479) (lf 8560280149878373056580) (lf 10537279629)) (node (lf 63225878470707) (lf 1080980466318344216) (lf 63225878470707) (lf 63225878470707)) (node (lf 7986667603) (lf 122605479100436) (lf 7986667603) (lf 7986667603)) (node (lf 8121147447) (lf 9002893890470824935436) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981046451145187332) (lf 1134996726765027356) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 94905178124558541550600218) (lf 864786791067549742) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135028616763703452) (lf 127556167467056) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139105067180253) (lf 97859890708516) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 990879889489035404) (lf 963883583041880142) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15503843527) (lf 9150548933142830039098) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 6789032397843495747592) (lf 15503777959) (lf 15503777959)) (node (lf 3326221) (lf 1098969576328527910) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208302727) (lf 3293523) (lf 1044936275599523896) (lf 11208302727)) (node (lf 1400875) (lf 1080949679992307736) (lf 1400875) (lf 1400875)) (node (lf 133604958691475) (lf 1004393985495842824) (lf 133604958691475) (lf 133604958691475)) (node (lf 1153054011731837160) (lf 8707773004689676255240) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11745222791) (lf 837759150552727568) (lf 11745222791) (lf 11745222791)) (node (lf 16376070322) (lf 7600842270470639566876) (lf 16376070322) (lf 16376070322)) (node (lf 712729) (lf 14965669924) (lf 712729) (lf 712729)) (node (lf 8121131065) (lf 882786895388770324) (lf 8121131065) (lf 8121131065))) (node (node (lf 963870385950048390) (lf 837769597188259894) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1423205656265465884) (lf 8855364992568851546158) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 106994141370981130044981282) (lf 1004411580903374904) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105595) (lf 1044932977064558628) (lf 2105595) (lf 2105595))) (node (node (lf 1237135) (lf 1117024662070427760) (lf 1237135) (lf 1237135)) (node (lf 1908873) (lf 8855392024062220468288) (lf 1908873) (lf 1908873)) (node (lf 7315742763) (lf 74770012209160) (lf 7315742763) (lf 7315742763)) (node (lf 3490077) (lf 8707773021182350671910) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 286739) (lf 3227955) (lf 1062950674377408560) (lf 286739)) (node (lf 105563922071696) (lf 8855139796094808195088) (lf 105563922071696) (lf 105563922071696)) (node (lf 59928551710789) (lf 1135023662652096588) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788191944845590604) (lf 7231889363602151653384) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 2885804043) (lf 3309923) (lf 990900775847247932) (lf 2885804043)) (node (lf 1933452) (lf 954865381221548056) (lf 1933452) (lf 1933452)) (node (lf 64327135158293) (lf 1004393985764278284) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007157) (lf 7231871351402665394188) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 13086851096) (lf 1204243) (lf 1204243)) (node (lf 135801968418967) (lf 9150449837458353291292) (lf 135801968418967) (lf 135801968418967)) (node (lf 8191345281055680184474) (lf 134153237332004) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255332443) (lf 7453367392674450538516) (lf 8255332443) (lf 8255332443))) (node (node (lf 14698111115) (lf 1080971125435793466) (lf 14698111115) (lf 14698111115)) (node (lf 140750441922720) (lf 8043645207327418089526) (lf 140750441922720) (lf 140750441922720)) (node (lf 7047258181) (lf 1099000917779185732) (lf 7047258181) (lf 7047258181)) (node (lf 8658034801) (lf 909835981346619428) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 7158066364012550996100) (lf 3440961) (lf 990902974870536240) (lf 7158066364012550996100)) (node (lf 127005875298439) (lf 7822284257551779889168) (lf 127005875298439) (lf 127005875298439)) (node (lf 1504262753983479878) (lf 9150666037728258162766) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 16175194343) (lf 7305712368694143107080) (lf 16175194343) (lf 16175194343))) (node (node (lf 42332338626565) (lf 3228021) (lf 8560181070686570725444) (lf 42332338626565)) (node (lf 8781505959233624260750) (lf 117653516156952) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470319253) (lf 1062972117002059788) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104933028053) (lf 8560117989505461846028) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12013756563) (lf 878301993364799516) (lf 12013756563) (lf 12013756563)) (node (lf 8120639513) (lf 9150566931048665137180) (lf 8120639513) (lf 8120639513)) (node (lf 8389369885) (lf 122607492284464) (lf 8389369885) (lf 8389369885)) (node (lf 68727732019261) (lf 9003056024455457079316) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 86322065875085) (lf 1135012670153392192) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940565910645915652) (lf 7822284280641524072506) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274567) (lf 1062972121699680338) (lf 7047274567) (lf 7047274567)) (node (lf 3260675) (lf 765703199339659302) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221601413) (lf 3293515) (lf 8117459203021131530290) (lf 13221601413)) (node (lf 3825606693) (lf 9150666003643397701648) (lf 3825606693) (lf 3825606693)) (node (lf 63228026200147) (lf 9298276025712291807322) (lf 63228026200147) (lf 63228026200147)) (node (lf 111225898279995991999184944) (lf 990866690986704904) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1140973575) (lf 3359103) (lf 9003056050843736145988) (lf 1140973575)) (node (lf 12550856883) (lf 1080981565829988376) (lf 12550856883) (lf 12550856883)) (node (lf 135804116164807) (lf 1004413777510744084) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130791) (lf 8117477196528920117260) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312389) (lf 864786796906020910) (lf 10537312389) (lf 10537312389)) (node (lf 855786745484361882) (lf 8043645202929371578414) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1827023) (lf 134155384815664) (lf 1827023) (lf 1827023)) (node (lf 139104664527069) (lf 108856349163556) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 221199) (lf 1080980469741125716) (lf 221199) (lf 221199)) (node (lf 15503777927) (lf 927847081589702720) (lf 15503777927) (lf 15503777927)) (node (lf 8121098345) (lf 8707493781512778776584) (lf 8121098345) (lf 8121098345)) (node (lf 3490065) (lf 8707664934791293583398) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208417415) (lf 3391835) (lf 8560172056890246201400) (lf 11208417415)) (node (lf 10994736874783047434250) (lf 864786790262095896) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133605361344659) (lf 1004400582565707784) (lf 133605361344659) (lf 133605361344659)) (node (lf 7852679251) (lf 8707908112678497615880) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187857) (lf 927848735286345744) (lf 1187857) (lf 1187857)) (node (lf 16376070292) (lf 9297942725255005323292) (lf 16376070292) (lf 16376070292)) (node (lf 8120868889) (lf 122607894986788) (lf 8120868889) (lf 8120868889)) (node (lf 136905775554793) (lf 1098959680723779604) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3825410069) (lf 100066497495094) (lf 3825410069) (lf 3825410069)) (node (lf 516151) (lf 8855392014166615818286) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 1044957721445335096) (lf 1876163) (lf 1876163)) (node (lf 2105535) (lf 909828284765110308) (lf 2105535) (lf 2105535))) (node (node (lf 1826959) (lf 783705503086870544) (lf 1826959) (lf 1826959)) (node (lf 58829174317131) (lf 8855401031261475225664) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040960235) (lf 882780298319003656) (lf 16040960235) (lf 16040960235)) (node (lf 3490079) (lf 8707908129171172032550) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 111055640952880) (lf 1204357)) (node (lf 417827) (lf 7822203192758487072784) (lf 417827) (lf 417827)) (node (lf 59928551710733) (lf 1135024762163740748) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091621) (lf 74770817613832) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10403029131) (lf 3178861) (lf 990902974870536252) (lf 10403029131)) (node (lf 61026049810471) (lf 1116994970222805016) (lf 61026049810471) (lf 61026049810471)) (node (lf 7852433477) (lf 1004400582834143244) (lf 7852433477) (lf 7852433477)) (node (lf 13724936103172250681444) (lf 882782497342357516) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5570207763) (lf 116553870237720) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651826838) (lf 963856087936237596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 1004400584578973734) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 8707745989688981749780) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537051025429) (lf 105564055633984) (lf 33537051025429) (lf 33537051025429)) (node (lf 581699) (lf 954863182198439990) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 1044943972181000255) (lf 7315693605) (lf 7315693605)) (node (lf 8657969217) (lf 945866977925742628) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 1044950569250865200) (lf 2483101701)) (node (lf 1035927981061849222) (lf 954842291477512208) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893198023) (lf 9150548947436481200212) (lf 13893198023) (lf 13893198023)) (node (lf 16040943791) (lf 8560090965708674318344) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887797105876965343236) (lf 3252619) (lf 8117477227315245695044) (lf 9887797105876965343236)) (node (lf 35737416622097) (lf 138546787221528) (lf 35737416622097) (lf 35737416622097)) (node (lf 134704470204565) (lf 1004393986301149204) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712114389) (lf 1044912086343712780) (lf 16712114389) (lf 16712114389))) (node (node (lf 1220629) (lf 89620667269148) (lf 1220629) (lf 1220629)) (node (lf 16711688377) (lf 9298275991627431346204) (lf 16711688377) (lf 16711688377)) (node (lf 68725718491165) (lf 107764957872176) (lf 68725718491165) (lf 68725718491165)) (node (lf 68727329235005) (lf 882796790993436708) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506840682645) (lf 117660831105100) (lf 121506840682645) (lf 121506840682645)) (node (lf 1026937276495052932) (lf 954865381221695546) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040927463) (lf 1044957723861254236) (lf 16040927463) (lf 16040927463)) (node (lf 3326211) (lf 8707628905994274553894) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617319431) (lf 3359055) (lf 8560199075189475590194) (lf 2617319431)) (node (lf 7046897701) (lf 819740897712504856) (lf 7046897701) (lf 7046897701)) (node (lf 102157552558725185994768402) (lf 122606955520042) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13577380161132188991536) (lf 7748515291257270468616) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 5301723143) (lf 3539327) (lf 8707809069770579001418) (lf 5301723143)) (node (lf 16308986035) (lf 1117012562409111576) (lf 16308986035) (lf 16308986035)) (node (lf 999917328870719638) (lf 1044957719029415956) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880247) (lf 8707854071681992327180) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237015) (lf 963877534318641198) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 927837185985052718) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876645) (lf 1004411580500721714) (lf 876645) (lf 876645)) (node (lf 1153060609606910172) (lf 127550328537124) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1319063) (lf 1117010366271782998) (lf 1319063) (lf 1319063)) (node (lf 1630405) (lf 1080969471202000960) (lf 1630405) (lf 1630405)) (node (lf 16712016103) (lf 6567707497755597504520) (lf 16712016103) (lf 16712016103)) (node (lf 3195157) (lf 1044926379994873894) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1122313) (lf 3539291) (lf 8707773031077955321912) (lf 1122313)) (node (lf 15772016811) (lf 963865983540641816) (lf 15772016811) (lf 15772016811)) (node (lf 8929206032956583854226) (lf 1004411577682149384) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255332403) (lf 747674506507878412) (lf 8255332403) (lf 8255332403))) (node (node (lf 10035244958226898321416) (lf 1116999919636250640) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 65424633258023) (lf 9150404801462079504412) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398278219) (lf 108864469516324) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283577) (lf 81367887380500) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1946378259) (lf 1080963977066709046) (lf 1946378259) (lf 1946378259)) (node (lf 1564855) (lf 8855401021365870575662) (lf 1564855) (lf 1564855)) (node (lf 1892547) (lf 108856349286460) (lf 1892547) (lf 1892547)) (node (lf 2056383) (lf 1098979471933243428) (lf 2056383) (lf 2056383))) (node (node (lf 2214830097) (lf 79169937670160) (lf 2214830097) (lf 2214830097)) (node (lf 99739700883462732043010058) (lf 9150566950839874437184) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943819) (lf 990866690986508296) (lf 16040943819) (lf 16040943819)) (node (lf 3227941) (lf 990885382684377130) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 1044932977064558640) (lf 155653)) (node (lf 270361) (lf 1080943082922508304) (lf 270361) (lf 270361)) (node (lf 129207314768011) (lf 954876376337989708) (lf 129207314768011) (lf 129207314768011)) (node (lf 9224444023324234301610) (lf 6789149491433807593480) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731907717) (lf 3473761) (lf 909834881834975292) (lf 9731907717)) (node (lf 8633913991695749628042) (lf 100060658843672) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7852433491) (lf 1044940126038065160) (lf 7852433491) (lf 7852433491)) (node (lf 16443662515) (lf 891789696731217932) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956877) (lf 107214061027352) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957927) (lf 9297996768450533867548) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765696388745191309338) (lf 122609640030244) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1153058410315284664) (lf 1062930883168043028) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537361555) (lf 864793393975787578) (lf 10537361555) (lf 10537361555)) (node (lf 96718788228421268288241712) (lf 9298239972726016966702) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990851) (lf 1004413780731969604) (lf 1990851) (lf 1990851)) (node (lf 1958079) (lf 891820483057057828) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1335431) (lf 3522875) (lf 945863679390810160) (lf 1335431)) (node (lf 1368103) (lf 7822239221555506102288) (lf 1368103) (lf 1368103)) (node (lf 12249124504285601153092) (lf 1135043453861691468) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1957999) (lf 990866690986606600) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 3375473) (lf 1044956066809086012) (lf 11476885643)) (node (lf 96218744414351) (lf 963875879145439256) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045589) (lf 1004413776973873164) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028083) (lf 1044912086343614476) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 82814444134824463330082835) (lf 131952334995480) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 66524816023607) (lf 8043735265026314502172) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398229021) (lf 1004418176765280294) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846250171) (lf 8707773011286746021908) (lf 16846250171) (lf 16846250171))) (node (node (lf 51131384569877) (lf 963875879145439267) (lf 51131384569877) (lf 51131384569877)) (node (lf 1663171) (lf 8855392018564662329398) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 1004423676739420234) (lf 16443580645) (lf 16443580645)) (node (lf 17249018097) (lf 1044950569250865188) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483200005) (lf 3293509) (lf 1098999263142838320) (lf 2483200005)) (node (lf 7046750245) (lf 7896161305839299887120) (lf 7046750245) (lf 7046750245)) (node (lf 1974479) (lf 9298276022413756923988) (lf 1974479) (lf 1974479)) (node (lf 1974385) (lf 7453313342881852227592) (lf 1974385) (lf 1974385))) (node (node (lf 10537246859) (lf 3219847) (lf 8560235113882099269700) (lf 10537246859)) (node (lf 7583703057) (lf 1135020364117164056) (lf 7583703057) (lf 7583703057)) (node (lf 1098999269653250196) (lf 1004400583371014164) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9298276040563618513108) (lf 8117450174931155845132) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10182981046451145187346) (lf 1080953531236483100) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 32439015923739) (lf 837765193303277614) (lf 32439015923739) (lf 32439015923739)) (node (lf 138553297944788) (lf 122609640030256) (lf 138553297944788) (lf 138553297944788)) (node (lf 114852675792889672121417788) (lf 93461709930532) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 990879889489084564) (lf 136352529055820) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12027736546106338197510) (lf 8855392020763685584954) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911015) (lf 1099005867393450088) (lf 16040911015) (lf 16040911015)) (node (lf 3326217) (lf 909818389160394790) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4765048839) (lf 3162451) (lf 8560280139982768406578) (lf 4765048839)) (node (lf 7046897673) (lf 954848888546885656) (lf 7046897673) (lf 7046897673)) (node (lf 118211795902611) (lf 105012487553032) (lf 118211795902611) (lf 118211795902611)) (node (lf 16175177961) (lf 8560181037701221892104) (lf 16175177961) (lf 16175177961))) (node (node (lf 13892722831) (lf 783715955024183312) (lf 8707908158857985982556) (lf 13892722831)) (node (lf 16443138197) (lf 6862972507520915324956) (lf 16443138197) (lf 16443138197)) (node (lf 8120885333) (lf 122606686879780) (lf 8120885333) (lf 8120885333)) (node (lf 2039929) (lf 801722100888141844) (lf 2039929) (lf 2039929))) (node (node (lf 12282159239) (lf 1116999921649516590) (lf 12282159239) (lf 12282159239)) (node (lf 1423172670715281436) (lf 1116988373153185838) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 942187) (lf 882810542673657912) (lf 942187) (lf 942187)) (node (lf 1007727) (lf 909824986230177828) (lf 1007727) (lf 1007727))) (node (node (lf 1269903) (lf 1135026963804553306) (lf 1269903) (lf 1269903)) (node (lf 15637995657) (lf 9150512907644345892928) (lf 15637995657) (lf 15637995657)) (node (lf 1117024664621465828) (lf 8559955857719852957704) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3277083) (lf 7748542329347709157414) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 155655) (lf 3359023) (lf 945857082320945200) (lf 155655)) (node (lf 10805813393) (lf 6862891436130552741904) (lf 10805813393) (lf 10805813393)) (node (lf 1053962173196812426) (lf 981901273039798348) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727060930637) (lf 8560036922513145774088) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1812045835) (lf 3162467) (lf 1062957271447273532) (lf 1812045835)) (node (lf 15839084684) (lf 1135007169977434136) (lf 15839084684) (lf 15839084684)) (node (lf 51132995624981) (lf 860268902083624972) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315699) (lf 1044912086343516172) (lf 16846315699) (lf 16846315699))) (node (node (lf 10805715085) (lf 105564055535640) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669479) (lf 7896071240443822080028) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139083) (lf 127558314950692) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056315) (lf 891794094777925652) (lf 2056315) (lf 2056315))) (node (node (lf 12550627475) (lf 963877535123947578) (lf 12550627475) (lf 12550627475)) (node (lf 106115624272032) (lf 9150422830154240180278) (lf 106115624272032) (lf 106115624272032)) (node (lf 1876069) (lf 1044957722250641476) (lf 1876069) (lf 1876069)) (node (lf 8658067569) (lf 1044942872669356068) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597579) (lf 3350935) (lf 1098986069003108400) (lf 1597579)) (node (lf 100617059360903) (lf 7896044212248988041232) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695823) (lf 9150548944137946316878) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 6789203534629336137736) (lf 7449927727) (lf 7449927727))) (node (node (lf 1155085) (lf 3539313) (lf 1099005860212703292) (lf 1155085)) (node (lf 1071961176664260774) (lf 1135012667535654936) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510330785941) (lf 1044940126306500620) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549875) (lf 7453313345080875483148) (lf 16980549875) (lf 16980549875))) (node (node (lf 14161191059) (lf 138551552344088) (lf 14161191059) (lf 14161191059)) (node (lf 4362543129) (lf 8855401011470265925660) (lf 4362543129) (lf 4362543129)) (node (lf 6241820701) (lf 1062972118746890278) (lf 6241820701) (lf 6241820701)) (node (lf 68727732084845) (lf 8560280123490093989908) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127663781805736280084) (lf 1080969474624847936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11953940565911115702338) (lf 9298276005921082507318) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16443547845) (lf 1099000918181838922) (lf 16443547845) (lf 16443547845)) (node (lf 3162371) (lf 1062977062656868388) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3260743) (lf 990889780730888242) (lf 10000343173)) (node (lf 3825524745) (lf 8855401004873196158992) (lf 3825524745) (lf 3825524745)) (node (lf 16107815056) (lf 9150666042126304673878) (lf 16107815056) (lf 16107815056)) (node (lf 62129722695729) (lf 8707691939896383438856) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10537246853) (lf 3441021) (lf 8707854102468317904964) (lf 10537246853)) (node (lf 11289668611578869858322) (lf 1117009263874179096) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 5839151127) (lf 1004410478975811604) (lf 5839151127) (lf 5839151127)) (node (lf 7986798647) (lf 7453376395475658784780) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537312403) (lf 1135014318951071772) (lf 10537312403) (lf 10537312403)) (node (lf 102816351084699) (lf 7600923345159537033262) (lf 102816351084699) (lf 102816351084699)) (node (lf 138553297895580) (lf 127558314950704) (lf 138553297895580) (lf 138553297895580)) (node (lf 141304224719085) (lf 101158828245028) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 270363) (lf 1117005970372755534) (lf 270363) (lf 270363)) (node (lf 13893165191) (lf 9150666026733141884986) (lf 13893165191) (lf 13893165191)) (node (lf 9076870068535266164902) (lf 7231754255613330292744) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375377) (lf 801731997163995174) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355786375) (lf 3342675) (lf 1098979471933276216) (lf 13355786375)) (node (lf 32438747488267) (lf 1116978477548142616) (lf 32438747488267) (lf 32438747488267)) (node (lf 133605361377491) (lf 1004396184519131144) (lf 133605361377491) (lf 133605361377491)) (node (lf 1990771) (lf 8560235080896750436360) (lf 1990771) (lf 1990771))) (node (node (lf 13892706439) (lf 878304191582781456) (lf 13892706439) (lf 13892706439)) (node (lf 134152768077972) (lf 7822203199355556839452) (lf 134152768077972) (lf 134152768077972)) (node (lf 8120885273) (lf 105015306240036) (lf 8120885273) (lf 8120885273)) (node (lf 8658034793) (lf 891794094777729044) (lf 8658034793) (lf 8658034793))) (node (node (lf 1677910037) (lf 878304194132918326) (lf 1677910037) (lf 1677910037)) (node (lf 1564735) (lf 9150512897748741242926) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 945860937456959544) (lf 1892581) (lf 1892581)) (node (lf 2105591) (lf 1098976173398310948) (lf 2105591) (lf 2105591))) (node (node (lf 1564823) (lf 1135039060579942512) (lf 1564823) (lf 1564823)) (node (lf 127556637982856) (lf 9150539929242110165056) (lf 127556637982856) (lf 127556637982856)) (node (lf 7449960523) (lf 801715503818375176) (lf 7449960523) (lf 7449960523)) (node (lf 3522845) (lf 9002920926362240368678) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277107) (lf 1098979471933243440) (lf 77978150488493595035746308)) (node (lf 303139) (lf 9297861653864642740240) (lf 303139) (lf 303139)) (node (lf 42336231399437) (lf 981902372551442508) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091627) (lf 8560054936911655288840) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2885902347) (lf 3342691) (lf 1044943972181000252) (lf 2885902347)) (node (lf 1433647) (lf 963872580610506776) (lf 1433647) (lf 1433647)) (node (lf 6241820741) (lf 860280996711710732) (lf 6241820741) (lf 6241820741)) (node (lf 68727329415253) (lf 8560036924712169029644) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1543675923) (lf 113262784528408) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 9298023790048298139676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675162) (lf 134155384815652) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255135803) (lf 7748515297854340235284) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698373275) (lf 1116999922454822970) (lf 14698373275) (lf 14698373275)) (node (lf 1153027620231119008) (lf 8855301946572114755638) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047258149) (lf 1004413780866187334) (lf 7047258149) (lf 7047258149)) (node (lf 1056889) (lf 945864778902454308) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1089541) (lf 3473729) (lf 1044946171204288560) (lf 1089541)) (node (lf 819750800901554310) (lf 8855301925681393827856) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1504245711217672206) (lf 9298276019115222040654) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 16175194319) (lf 7453286321284087955464) (lf 16175194319) (lf 16175194319))) (node (node (lf 42333143965709) (lf 3277173) (lf 8707755023276515573828) (lf 42333143965709)) (node (lf 4362477615) (lf 119852807847960) (lf 4362477615) (lf 4362477615)) (node (lf 134705007206597) (lf 1099000914021089292) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980582645) (lf 8707691942095406694412) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161240211) (lf 837759151358033948) (lf 14161240211) (lf 14161240211)) (node (lf 12953526455) (lf 9298140883638609985564) (lf 12953526455) (lf 12953526455)) (node (lf 68725718556749) (lf 105015708942384) (lf 68725718556749) (lf 68725718556749)) (node (lf 70926889492541) (lf 91262686642212) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 121506572230805) (lf 1135014321366990912) (lf 121506572230805) (lf 121506572230805)) (node (lf 97926681115943859833552900) (lf 8855301948771138011194) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 1098993765584617535) (lf 7047274535) (lf 7047274535)) (node (lf 3285391) (lf 765703200144965670) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 3375437) (lf 8560181060790966075442) (lf 13221666949)) (node (lf 3288637449) (lf 9298239956233342550032) (lf 3288637449) (lf 3288637449)) (node (lf 63228026216531) (lf 9298276037806919712880) (lf 63228026216531) (lf 63228026216531)) (node (lf 13577312605488510992432) (lf 1044909887320457224) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3154255887) (lf 3383707) (lf 9003074065242245660740) (lf 3154255887)) (node (lf 12282388627) (lf 1117010363385823256) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 1004418175557320724) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130775) (lf 8707773006888699510796) (lf 16712130775) (lf 16712130775))) (node (node (lf 14295474325) (lf 878307492130979886) (lf 14295474325) (lf 14295474325)) (node (lf 1126004372998078634) (lf 8855301942174068244526) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 761889) (lf 860288695843356722) (lf 761889) (lf 761889)) (node (lf 9445872513900345131228) (lf 111055640854564) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 188431) (lf 1117009268907638868) (lf 188431) (lf 188431)) (node (lf 127008023109831) (lf 954868679756578880) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860044900) (lf 666607514057605128) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522833) (lf 8560118003799113007142) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355901063) (lf 3440987) (lf 8707746009480191049784) (lf 13355901063)) (node (lf 10994736881380117200906) (lf 95662612267032) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8929206034056162730178) (lf 860288693024784392) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7852679219) (lf 9003056017858387312648) (lf 7852679219) (lf 7852679219))) (node (node (lf 9346855575561) (lf 963877532305375248) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 819740899189112860) (lf 1499191) (lf 1499191)) (node (lf 991257) (lf 12818284580) (lf 991257) (lf 991257)) (node (lf 136905775554745) (lf 747678905225494548) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3825410057) (lf 927848737836482614) (lf 3825410057) (lf 3825410057)) (node (lf 516143) (lf 9150539919346505515054) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 1098983324787834936) (lf 1876131) (lf 1876131)) (node (lf 2056439) (lf 990893079265738788) (lf 2056439) (lf 2056439))) (node (node (lf 8191210140627507527822) (lf 819734300642705424) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 43435877294091) (lf 9150548936441364922432) (lf 43435877294091) (lf 43435877294091)) (node (lf 16846266603) (lf 891787497707962376) (lf 16846266603) (lf 16846266603)) (node (lf 3522847) (lf 93462515286058) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 120952453562416) (lf 1335429)) (node (lf 1368227) (lf 7895990169053459496976) (lf 1368227) (lf 1368227)) (node (lf 59929625468997) (lf 1117012562409111628) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175177957) (lf 882780298319101960) (lf 16175177957) (lf 16175177957))) (node (node (lf 11476770955) (lf 3195245) (lf 1062960569982206012) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 1135009369000722456) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5704818709) (lf 882810539720867852) (lf 5704818709) (lf 5704818709)) (node (lf 13724936103172250681428) (lf 891789696731316236) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5570224147) (lf 116561319460888) (lf 5570224147) (lf 5570224147)) (node (lf 9076653868811560468630) (lf 981870486714155036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869909) (lf 1004403883113906214) (lf 6241869909) (lf 6241869909)) (node (lf 16980598971) (lf 9002893894868871446548) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537051025421) (lf 107215269232704) (lf 33537051025421) (lf 33537051025421)) (node (lf 614467) (lf 1080963973643862070) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 1044957722384859206) (lf 7852564549) (lf 7852564549)) (node (lf 1056833) (lf 990902974870536228) (lf 1056833) (lf 1056833)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 1062964968028782640) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 963849490866470928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714443) (lf 9298122900026426048596) (lf 16040714443) (lf 16040714443)) (node (lf 16040911055) (lf 9002812823478508863496) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887797112474035109892) (lf 3424633) (lf 8560199085085080240196) (lf 9887797112474035109892)) (node (lf 62126769446959) (lf 954876376337989656) (lf 62126769446959) (lf 62126769446959)) (node (lf 1098999269653364932) (lf 860280997248581652) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664461525) (lf 1062926485121630220) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15944596496389) (lf 927848736091652124) (lf 15944596496389) (lf 15944596496389)) (node (lf 136352328261814) (lf 7084369475098456277038) (lf 136352328261814) (lf 136352328261814)) (node (lf 139103053766869) (lf 122608700391472) (lf 139103053766869) (lf 139103053766869)) (node (lf 68726792364093) (lf 909818389160312868) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506840682637) (lf 119857706909772) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 963872580610654266) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 1062970465587003455) (lf 16577798375) (lf 16577798375)) (node (lf 3482023) (lf 801731996492890150) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764803079) (lf 3408207) (lf 9002920932959310135346) (lf 4764803079)) (node (lf 7046733833) (lf 837755296490422296) (lf 7046733833) (lf 7046733833)) (node (lf 102158438002440724053245970) (lf 122609103093823) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507192107241) (lf 8117450172732132589576) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5301985295) (lf 107215269134371) (lf 8560280153176907939914) (lf 5301985295)) (node (lf 16308920467) (lf 1135026961187029016) (lf 16308920467) (lf 16308920467)) (node (lf 1108007568553951382) (lf 1062954525352886292) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781975) (lf 9003001976861882023948) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691192343) (lf 981880387217866798) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026781) (lf 954858784151928878) (lf 35738222026781) (lf 35738222026781)) (node (lf 942181) (lf 1004418177570586674) (lf 942181) (lf 942181)) (node (lf 1139548161054703836) (lf 129749620228132) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1319055) (lf 1117010368419266646) (lf 1319055) (lf 1319055)) (node (lf 15637995717) (lf 1116998268757835840) (lf 15637995717) (lf 15637995717)) (node (lf 136905372803301) (lf 6789068426640514777096) (lf 136905372803301) (lf 136905372803301)) (node (lf 3277077) (lf 1098969576328626214) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1140924423) (lf 3318163) (lf 8560235107285029503032) (lf 1140924423)) (node (lf 12550758539) (lf 1080959575597105176) (lf 12550758539) (lf 12550758539)) (node (lf 8929206034056095482002) (lf 1004413776705437704) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7718199347) (lf 76969035464716) (lf 7718199347) (lf 7718199347))) (node (node (lf 10035244966473436872716) (lf 1134996725959720976) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 93694038668630720082395158) (lf 837755297698627612) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 50033349713947) (lf 122608834625572) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905641238713) (lf 882786895388868628) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3959660571) (lf 1080971125167358006) (lf 3959660571) (lf 3959660571)) (node (lf 1564847) (lf 9150548926545760272430) (lf 1564847) (lf 1564847)) (node (lf 1892515) (lf 122608834625596) (lf 1892515) (lf 1892515)) (node (lf 2023663) (lf 107756703416356) (lf 2023663) (lf 2023663))) (node (node (lf 4362346525) (lf 927820693310210064) (lf 4362346525) (lf 4362346525)) (node (lf 99740291179273090748661770) (lf 9298140903429819285568) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943787) (lf 1044909887320260616) (lf 16040943787) (lf 16040943787)) (node (lf 3260709) (lf 1098971775351881770) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 286725) (lf 3244331) (lf 101159096746032) (lf 286725)) (node (lf 4362346513) (lf 1116971880478343184) (lf 4362346513) (lf 4362346513)) (node (lf 1053962173398212802) (lf 963883575726948428) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1941613) (lf 747672308961034248) (lf 1941613) (lf 1941613))) (node (node (lf 79174032212100) (lf 3490145) (lf 945863679390810172) (lf 79174032212100)) (node (lf 15906201741) (lf 954863182198259736) (lf 15906201741) (lf 15906201741)) (node (lf 5704933397) (lf 1044957718224109576) (lf 5704933397) (lf 5704933397)) (node (lf 16577880275) (lf 909804095509135372) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956873) (lf 107214597963800) (lf 9731956873) (lf 9731956873)) (node (lf 101717107957911) (lf 864776895462899740) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 120959097602084) (lf 121510733439179) (lf 121510733439179)) (node (lf 1121531563521933496) (lf 1098959680723877908) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10537361547) (lf 878307492936286266) (lf 10537361547) (lf 10537361547)) (node (lf 96718788228421268288241696) (lf 9298276001523035996206) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990819) (lf 945863679390810175) (lf 1990819) (lf 1990819)) (node (lf 9445859000902036996286) (lf 909834881834975268) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1597575) (lf 3244349) (lf 990899676335603760) (lf 1597575)) (node (lf 3691372583) (lf 9150404794865009737744) (lf 3691372583) (lf 3691372583)) (node (lf 12249052438445024641036) (lf 7896161339924160348238) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7584211023) (lf 1044909887320358920) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624369291) (lf 3457393) (lf 1062970465587003452) (lf 13624369291)) (node (lf 131403384971431) (lf 981890277923356696) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135043605) (lf 1004418175020449804) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641320661) (lf 1062926485121531916) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10134659219) (lf 131954482479128) (lf 10134659219) (lf 10134659219)) (node (lf 3825655833) (lf 8855392004271011168284) (lf 3825655833) (lf 3825655833)) (node (lf 68725718605853) (lf 1004423674323501094) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846119099) (lf 8117513229723985657876) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569869) (lf 963877535526600768) (lf 51131384569869) (lf 51131384569869)) (node (lf 1728707) (lf 9150539923744552026166) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 1044946177043005514) (lf 15638241477) (lf 15638241477)) (node (lf 17249018049) (lf 1098993765584617508) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 1062977062656868400) (lf 4630683653)) (node (lf 3825606695) (lf 8855391997673941401616) (lf 3825606695) (lf 3825606695)) (node (lf 1695889) (lf 8855419057754612645974) (lf 1695889) (lf 1695889)) (node (lf 62129856946281) (lf 7748461248061741924360) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 86321394720901) (lf 3375485) (lf 8707809066472044118084) (lf 86321394720901)) (node (lf 62126769446929) (lf 963886874261880856) (lf 62126769446929) (lf 62126769446929)) (node (lf 1761367) (lf 860288693830090772) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 8560172032700990390284) (lf 2023543) (lf 2023543))) (node (node (lf 10182981044251920580612) (lf 1080971123422527516) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 67623924949035) (lf 7822257252446690033710) (lf 67623924949035) (lf 67623924949035)) (node (lf 121510666338460) (lf 120959097602096) (lf 121510666338460) (lf 121510666338460)) (node (lf 139105067245805) (lf 93462515236900) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 990879889489084556) (lf 138549404860492) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12027736550504384708614) (lf 9298113878533520130106) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781959) (lf 630578717038575624) (lf 16577781959) (lf 16577781959)) (node (lf 3244301) (lf 990883183661023270) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9597689991) (lf 3195219) (lf 9003001997752602951730) (lf 9597689991)) (node (lf 10920940896786848202788) (lf 963856087935844376) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 133605361361107) (lf 122604673597448) (lf 133605361361107) (lf 133605361361107)) (node (lf 17248952557) (lf 8117477194329896861704) (lf 17248952557) (lf 17248952557))) (node (node (lf 11745222795) (lf 878297594512916496) (lf 9003056064037875679324) (lf 11745222795)) (node (lf 16443187349) (lf 7084333436405832597532) (lf 16443187349) (lf 16443187349)) (node (lf 5839167513) (lf 105014769303588) (lf 5839167513) (lf 5839167513)) (node (lf 8658034805) (lf 828743699055018004) (lf 8658034805) (lf 8658034805))) (node (node (lf 14429642887) (lf 1135002774548742190) (lf 14429642887) (lf 14429642887)) (node (lf 1423205656265465914) (lf 1135002771931103278) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 876579) (lf 1004410481391730744) (lf 876579) (lf 876579)) (node (lf 974959) (lf 945853783786012708) (lf 974959) (lf 974959))) (node (node (lf 1564827) (lf 1135026965952036954) (lf 1564827) (lf 1564827)) (node (lf 1908933) (lf 9298086860234290741312) (lf 1908933) (lf 1908933)) (node (lf 1925227) (lf 9002677715489687502856) (lf 1925227) (lf 1925227)) (node (lf 3375389) (lf 8117477210822571278374) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 286727) (lf 3506479) (lf 990893079265738800) (lf 286727)) (node (lf 12953329821) (lf 7084252365015470014480) (lf 12953329821) (lf 12953329821)) (node (lf 8634058124478159274122) (lf 1080980466318344268) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314408036) (lf 8707610875103090622472) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2885787659) (lf 3195235) (lf 1098986069003108412) (lf 2885787659)) (node (lf 15839084684) (lf 864793387331960856) (lf 15839084684) (lf 15839084684)) (node (lf 64327135158341) (lf 105012755988492) (lf 64327135158341) (lf 64327135158341)) (node (lf 16309182643) (lf 1062926485121433612) (lf 16309182643) (lf 16309182643))) (node (node (lf 10805715081) (lf 107215269134360) (lf 10805715081) (lf 10805715081)) (node (lf 100617327796375) (lf 8043645193033766928412) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 129755190755364) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615707) (lf 1044916484390223892) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111123) (lf 981891933633462330) (lf 14698111123) (lf 14698111123)) (node (lf 140750441922744) (lf 864791189114060854) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315726437) (lf 1062972120760156228) (lf 7315726437) (lf 7315726437)) (node (lf 1056893) (lf 1062957271447273508) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1335443) (lf 3375425) (lf 1044943972181000240) (lf 1335443)) (node (lf 127005875364007) (lf 9297996761853464100880) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028197556295) (lf 9298122896727891165262) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449731119) (lf 801715504489578504) (lf 7449731119) (lf 7449731119))) (node (node (lf 15944059559947) (lf 3178869) (lf 7453376426261984362564) (lf 15944059559947)) (node (lf 1071961176664260750) (lf 113254932774936) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704470319301) (lf 1044957718492545036) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662549) (lf 7748461250260765179916) (lf 16443662549) (lf 16443662549))) (node (node (lf 12013723795) (lf 783715955829489692) (lf 12013723795) (lf 12013723795)) (node (lf 8120705081) (lf 9150548916650155622428) (lf 8120705081) (lf 8120705081)) (node (lf 8389369933) (lf 1099000915765919782) (lf 8389369933) (lf 8389369933)) (node (lf 68727732084797) (lf 8707854076080038838292) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 85837127663781805736280076) (lf 1080971125838446656) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11953868503918561476612) (lf 864793388137316410) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1099008067021611204) (lf 1004423677276291154) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3187075) (lf 1099005860212703268) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3342663) (lf 8560172053591711318066) (lf 13221568645)) (node (lf 7046897703) (lf 9150548910053085855760) (lf 7046897703) (lf 7046897703)) (node (lf 1728595) (lf 9298239994716249522262) (lf 1728595) (lf 1728595)) (node (lf 70926084186161) (lf 9002839845076273135624) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 702640716170477700) (lf 3506557) (lf 9003002007648207601732) (lf 702640716170477700)) (node (lf 11289920813158002606098) (lf 1135023662652096536) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7986667591) (lf 1004411578487455764) (lf 7986667591) (lf 7986667591)) (node (lf 7986667575) (lf 8707754992490189996044) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108525670547) (lf 819750800632234030) (lf 117108525670547) (lf 117108525670547)) (node (lf 138001260109995) (lf 7822284274044454305838) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827035) (lf 129757338239024) (lf 1827035) (lf 1827035)) (node (lf 141304224719069) (lf 4026925092) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 270359) (lf 1135020368882270286) (lf 270359) (lf 270359)) (node (lf 15503909063) (lf 9298239979323086733370) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 7453115184498247565320) (lf 1908841) (lf 1908841)) (node (lf 3440913) (lf 7231925408891845099558) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208351879) (lf 3211609) (lf 7453367412465659838520) (lf 11208351879)) (node (lf 10994520702000933650442) (lf 1134992876326060056) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 120410953375891) (lf 105012487651336) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986913395) (lf 9002956938666584981512) (lf 7986913395) (lf 7986913395))) (node (node (lf 13892968591) (lf 864780748316999696) (lf 13892968591) (lf 13892968591)) (node (lf 134152768077972) (lf 8855220867485170778140) (lf 134152768077972) (lf 134152768077972)) (node (lf 991317) (lf 122607492284452) (lf 991317) (lf 991317)) (node (lf 8121032761) (lf 945837291111481364) (lf 8121032761) (lf 8121032761))) (node (node (lf 2214797333) (lf 864791194952532022) (lf 2214797333) (lf 2214797333)) (node (lf 532543) (lf 9298086850338686091310) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 1004418177973239864) (lf 1925349) (lf 1925349)) (node (lf 2105583) (lf 101159096746020) (lf 2105583) (lf 2105583))) (node (node (lf 1826967) (lf 1135043458626453624) (lf 1826967) (lf 1826967)) (node (lf 1663051) (lf 9298113881832055013440) (lf 1663051) (lf 1663051)) (node (lf 8255266891) (lf 828737101985251336) (lf 8255266891) (lf 8255266891)) (node (lf 3359007) (lf 8560280133385698639910) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3309875) (lf 107756703416368) (lf 1106053)) (node (lf 319523) (lf 7084333429808762830864) (lf 319523) (lf 319523)) (node (lf 59929625469003) (lf 1080981565829988428) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175177963) (lf 801715503818473480) (lf 16175177963) (lf 16175177963))) (node (node (lf 5033517067) (lf 3178857) (lf 1098987168514752572) (lf 5033517067)) (node (lf 26941189349415) (lf 981886979388424216) (lf 26941189349415) (lf 26941189349415)) (node (lf 7852499029) (lf 122604942131212) (lf 7852499029) (lf 7852499029)) (node (lf 68727597867093) (lf 828739301008605196) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1812111379) (lf 116553869975576) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 927827290380402716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 1004396186532397094) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599027) (lf 8117450179329202356244) (lf 16980599027) (lf 16980599027))) (node (node (lf 8043618171440365453450) (lf 1135009371618508858) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1597507) (lf 9150449851752004452406) (lf 1597507) (lf 1597507)) (node (lf 7852630117) (lf 1004418178912763974) (lf 7852630117) (lf 7852630117)) (node (lf 8658034753) (lf 1044943972181000228) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 872488965) (lf 3506497) (lf 1062960569982206000) (lf 872488965)) (node (lf 1035927981531652258) (lf 9150449830861283524624) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1504262753983479822) (lf 8043744303011894837332) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16175194287) (lf 7748434226463977652232) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887580933094851559428) (lf 3309941) (lf 9002902928456405270596) (lf 9887580933094851559428)) (node (lf 3288719377) (lf 131948912148504) (lf 3288719377) (lf 3288719377)) (node (lf 121510330671253) (lf 105013292859412) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641205973) (lf 882782497342455820) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14161436819) (lf 864780749122306076) (lf 14161436819) (lf 14161436819)) (node (lf 16711622839) (lf 9150666010240467468316) (lf 16711622839) (lf 16711622839)) (node (lf 51132995575837) (lf 122607894986800) (lf 51132995575837) (lf 51132995575837)) (node (lf 68727329366109) (lf 828753594659684388) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506572230797) (lf 116553870311459) (lf 121506572230797) (lf 121506572230797)) (node (lf 15369674949) (lf 9150449853951027707962) (lf 15369674949) (lf 15369674949)) (node (lf 7449927751) (lf 1098993770618060882) (lf 7449927751) (lf 7449927751)) (node (lf 3293443) (lf 7231889380094826070054) (lf 3293443) (lf 3293443)))) (node (node (node (lf 882786900221427845) (lf 3391821) (lf 9002902918560800620594) (lf 882786900221427845)) (node (lf 7046832165) (lf 9298275985030361579536) (lf 7046832165) (lf 7046832165)) (node (lf 50033618214931) (lf 14965792804) (lf 50033618214931) (lf 50033618214931)) (node (lf 13577380161132323242032) (lf 1098953083654209544) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 5301739535) (lf 3473791) (lf 8707773038774536716358) (lf 5301739535)) (node (lf 16308953267) (lf 1135024762163740696) (lf 16308953267) (lf 16308953267)) (node (lf 135804116164759) (lf 1004423673115541524) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130743) (lf 8707809035685718540300) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295408773) (lf 95668450983982) (lf 14295408773) (lf 14295408773)) (node (lf 1126004372998078618) (lf 9150449847353957941294) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 193522637176864) (lf 1004403883919212594) (lf 193522637176864) (lf 193522637176864)) (node (lf 1153060609606975724) (lf 115454224236580) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10551816850932691550222) (lf 981902379597906006) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 118211393151111) (lf 963875879145537600) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905372803303) (lf 6124985639985762959368) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391763) (lf 882796790993616934) (lf 3391763) (lf 3391763)))) (node (node (node (lf 13356032135) (lf 3473755) (lf 9002893914660080746552) (lf 13356032135)) (node (lf 12550791339) (lf 927837185984806936) (lf 12550791339) (lf 12550791339)) (node (lf 8043744303020015894674) (lf 1004403881100640264) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986896979) (lf 666609713886167052) (lf 7986896979) (lf 7986896979))) (node (node (lf 26939175837705) (lf 981891930814890000) (lf 26939175837705) (lf 26939175837705)) (node (lf 65424767508519) (lf 7822239228152575868956) (lf 65424767508519) (lf 65424767508519)) (node (lf 1549304248285167640) (lf 107764957872164) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 136905775456441) (lf 8707610881700160389140) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 84626873552489231146975240) (lf 963877534855512118) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1581247) (lf 9298113871936450363438) (lf 1581247) (lf 1581247)) (node (lf 1925351) (lf 1099000916973879352) (lf 1925351) (lf 1925351)) (node (lf 2056431) (lf 1044936275599491108) (lf 2056431) (lf 2056431))) (node (node (lf 1318945) (lf 837748699420622864) (lf 1318945) (lf 1318945)) (node (lf 58829979623499) (lf 9298122889031309770816) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726091) (lf 909801896485879816) (lf 15906726091) (lf 15906726091)) (node (lf 3178789) (lf 801734196187250730) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 127550328635440) (lf 1597573)) (node (lf 1400995) (lf 8855220860888101011472) (lf 1400995) (lf 1400995)) (node (lf 51132458639373) (lf 1135026961187029068) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980517101) (lf 891787497708060680) (lf 16980517101) (lf 16980517101))) (node (node (lf 13624254603) (lf 3244397) (lf 990907372917112892) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 105558217064472) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7852433429) (lf 1004410478438940684) (lf 7852433429) (lf 7852433429)) (node (lf 13724918087124272316500) (lf 909804095509233676) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3422773267) (lf 117658683621400) (lf 3422773267) (lf 3422773267)) (node (lf 1515577) (lf 1080949679992700956) (lf 1515577) (lf 1515577)) (node (lf 6241869901) (lf 1004410480183771174) (lf 6241869901) (lf 6241869901)) (node (lf 16846315739) (lf 7748542319452104507412) (lf 16846315739) (lf 16846315739))) (node (node (lf 33537319477269) (lf 927847087293972544) (lf 33537319477269) (lf 33537319477269)) (node (lf 680003) (lf 1116992771199696950) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 1062972120894373958) (lf 7852564517) (lf 7852564517)) (node (lf 17249050873) (lf 1044946171204288548) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409392645) (lf 3195205) (lf 1098993765584617520) (lf 1409392645)) (node (lf 3288653861) (lf 1080943082922934288) (lf 3288653861) (lf 3288653861)) (node (lf 13893197967) (lf 9150566961834990714964) (lf 13893197967) (lf 13893197967)) (node (lf 16040911023) (lf 828737102253850632) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887797112474236461060) (lf 3449251) (lf 8707773037675025088580) (lf 9887797112474236461060)) (node (lf 62125695688721) (lf 963883575726948376) (lf 62125695688721) (lf 62125695688721)) (node (lf 990909030104334484) (lf 105013292957716) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980549861) (lf 7305793435686459179020) (lf 16980549861) (lf 16980549861))) (node (node (lf 46731190542357) (lf 963877533110681628) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 7822239238048180518958) (lf 1531963) (lf 1531963)) (node (lf 121510733455517) (lf 122608834625584) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792889672658419804) (lf 990883183660941348) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506572181645) (lf 131952334995532) (lf 121506572181645) (lf 121506572181645)) (node (lf 47834057990151) (lf 1080966172667117626) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257863) (lf 1062972122370768988) (lf 15638257863) (lf 15638257863)) (node (lf 3383707) (lf 828753594659766310) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2617368583) (lf 3457359) (lf 8117513246216660074546) (lf 2617368583)) (node (lf 3825606665) (lf 864776894657298456) (lf 3825606665) (lf 3825606665)) (node (lf 102158438020455122562727954) (lf 127558314950719) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194349) (lf 8560172030501967134728) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956875) (lf 107212047581200) (lf 8707854105766852788298) (lf 9731956875)) (node (lf 8929061901273685835922) (lf 1117024657037197336) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553853078) (lf 1062972117538930708) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577781943) (lf 8707908114877520871436) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838921751) (lf 1080959579020197934) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311931) (lf 963865983540887598) (lf 68723839311931) (lf 68723839311931)) (node (lf 827459) (lf 1004423675128807474) (lf 827459) (lf 827459)) (node (lf 1153060609204256988) (lf 134148203610148) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1564833) (lf 1135024766928781398) (lf 1564833) (lf 1564833)) (node (lf 13356277897) (lf 1135012667535753280) (lf 13356277897) (lf 13356277897)) (node (lf 16175145189) (lf 666607515668217864) (lf 16175145189) (lf 16175145189)) (node (lf 3293461) (lf 7453367402570055188518) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1677860873) (lf 3375457) (lf 8560280143281303289912) (lf 1677860873)) (node (lf 15772115115) (lf 1116988373152940056) (lf 15772115115) (lf 15772115115)) (node (lf 1744981) (lf 1004418174752014344) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 801717702841630732) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035244966473436872712) (lf 1135014318145765392) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 93696104730989123407855654) (lf 7822257242551085383708) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696388745191374922) (lf 111063492804644) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 141303956185273) (lf 909808493555744788) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6107144219) (lf 1116999922186387510) (lf 6107144219) (lf 6107144219)) (node (lf 1581121) (lf 9298122879135705120814) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 122609640030268) (lf 1990891) (lf 1990891)) (node (lf 2023647) (lf 120952453562404) (lf 2023647) (lf 2023647))) (node (node (lf 270365) (lf 954842291477086224) (lf 270365) (lf 270365)) (node (lf 99740291233316286277107722) (lf 9150666030031676768320) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250187) (lf 1062924286098178056) (lf 16846250187) (lf 16846250187)) (node (lf 3309861) (lf 8560181056392919564330) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p35741 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x489c34f52318c6e19aa917c27706a548b60c481c0a4571a7c914c3b3244f211445b522582322e5a911c20f072548863ef88b6a43f16ac1dd46158c2a186c2c5521d80d601dc1f642a98f0e0aa40fa521b80ee172c1ec521984421c7438b82dea42f03ac073803287670e641d952158af6009c11c52139e0240740d08ea2a1ef064487b5211890a127c24d8f14a41f1c6c2a0875888f30e9c23c520d83fa0d74905c17d035948260ff888b035a1fb641d87eca40f1c741aa52058c6618c42c548bd917e22f2541c33306520cbc541520386660cbc4875201819607228ffc5c10bc947f6035804d010d47ee78e848721912e5e1cc8047028e1fa41d944798d1e11e2545cb97151547e61d383a1098547ae8f58948830f061c06281c0a3ef1e8430f8756a3eb154436e83cf09bd47ce2a8910323b21b7426f503fa05a3c1c248903e88f304dc23c51f1959a01fc52451ef8f42455c8ea858aa3db26c4196892aa3d726c41ae8994a3d30e94301858aa3cf15ec013823a86af0de41ab4b97865a0c9c5cb4a8b95160c8455551e5825a11ea8f1c01f004e021a8f0d1d523b1477e026815923bb008c04351db83220d628ecc06b0475475e2a7855108e947562e485c50f0d474e13b8354859f086c16751d1874e04b423c51cf8e3a0d5a8e6cbdd16420d745e051578f42455a1c8c7a30721472e1d384788f8721f43e150fb8f021dfc87d51c9843a170411b485181aa0dcc314879922d61964406c8511019471e06a82a086b30de41ac51c586f21c741ac42b186fa0ac28e1c377041e0e3276dc5eb0be242fa76ac2ad1da718fc31d858a9d93132427b43af87320eba220c3ed08820f62762ced31d923b142098eda9d933b4c76a84111d913b5620b8ed39daa3b4c20e8ec0a3833be40b88e18a37f1dd43b58708a37b1e343a147b9873a17c43dc91baa19b106420a90cca377086404b8274a37316641da4805884216642f583990432023c0218275100a0ed2422c87d108946de08d8045092644dc8add131028d1f7e43e87de910f0ccc34f47e9908e1f8641687e085db1e741ae81fd03020dc443f8881110e2354465888910421fa441b915b035a43a4164813b063e0bb2881c5cb220546d62d185c122ed46ce3148375057e035414f51b18f460e4a8d7c791070d46b63cc8556a35708441c9475f819603143af806f006546a62cb87390c25469e88c87f6a34b19d424f8119028e0b3c40887d8a34745dc3cf8786a3430e8c2a9855107b1467e37b86ff0f0d46760b8849f028d466e04b82729023230c408519982e23bf250bc2b90586285a86ad1990b3e166c86a51999f1e165c7c8519784aa092479d51959ea2090c7e151938b161a943115191826e11f2180c3730601463e27184eb156145761b7915ca31b0e8c03880ef07b1462e1829102a313138c2758acea30f027c20451858316061c20451838aa24424019818503e9460646a880ca2ff3b8c1218ef4a2fb155c0d5917b910245e646587e8a2ef1c6438b858a8473087411c5175813e102a881c21d22050e561bb87a706720e528b9c377072945c62d286fd0bc945be0bf8504a2db18a415c8658a2d718a411382a0a2d3027c20651678e3e119c28a51658a821d728b1c20b22ba45862ab883722bf2224443515d84160e2a8adc71503020d228acc3790e4a455e3188786a2ab153c1bc87270f0d454e2ed87008397038c1088110839307240ec81caa2a3129c08c8148a29f0cb41938b8ea29b16e403283c6a2971fe43e0c8c50f81452608580ce8a971cac2a55147889e12f2385c71d0f0d1c1e385876d0e0d45163d08754844708540208222a287085411151418762184c89fc841113f22ec44f513d8e721a82402d13d10091ed63da88b50d4144f6461883ca27716142b883baa273124c08d8148a26f167c11151358dc205a426e5133829244c63fe87dd91461f72897c6f30df21e1a896c6370561449e1d29126a25717041858073047544a62f484170c25449e30180a9081544963928354a247162c32186810f0d4486094812703e9447e1be8641056144761be82aea1df154c32084428ebf06cc0dc80c503ea049c877475d8eba1dac3af50ef843a033c01981b3037243ba88dc7690cb2234c428c8d51149212646188508f5f1ebc4245115800e001488a485991522162429c3a110a544664618804a22f105c81348698f6a21a244cc5b307891ec63d88898a22b0d0433a82d0902b1ed440a484b8f62212a3dcc3fd0f72202a889c61310a2230c44d48538b5a12ec1dd42ab86fa0aaa3dcc7b910a5444640988079176201a887c20500fe155c886c101221722143e8c8a90fa144260b181670065441e0b2816100650e4e1bb8392a20b1c6c0c58514a20701dc11d47bf90422354463438986de0e223dec6290f320354104855710fe22143df87bd10e21f44453850501fa106c32b510189e213bc2718ad4a0f3076c0f181c6a0df41bc838841520f141be20c841f20dd43fe55c84eb183141ee0c3818b081941d683a907b084241ba83ac41b082a41d287ec421210943ee0da81bb03e943e60ee81e5038d43de3b9876b04fa0d6287ac7730ed606241ab50f3a1e626bc47882bf12a943ce8798961057623e2879c2bd058e239a878c06f21df01cc0fa50ed80a60eea793c483092a3c9a875c399093a0eba874c20b070d) (ReplayFast.packedGroup 6 0x1dbc15852b583124ad2964d2c9083e106481152c9a04e105481952c78c020a12962c72506b14b0e06a8629238d4b060be835d035d18b60fd92bd06c218b295fc0d5057603f295ec5330f1e155a95dc2770ed61dbc1ac81e5251d4ae644288a30fa221fc8c082c501aa18a48b692b791ae094407f52b584ee4ace947877706b14ac60be92af8e220d2a956c79107121d14955c895106149363cc924d24894aa64008846a54f46043e652a58e2a0fc428252a3a20e0c6a950c0dd08714a7e3938518a53b18742c5529b8192030c01946cd8a32145c230854c8c5b1c440be83710a661e3c0ff887f110220848bc889506960d240d681af0e8a1d0c8c9808f0bd619d408c80b50c22226c88c88110fe609cc16786cd0c5a223294cc2c724d54a5e15d80d525254a5602880cea5270e2493880fca523038c947c2772239233e306878d0a7605fc38783f10e8a233c282528d8e8a1fb63f688d0a517060438a834aa51306042825287850a0a32942c26b05194a0e0358238a50349342ab527f8b8208e293ec18b0a2d49ee3878504919f20b44675279832a1c9c28b5277827e06b232dc77d09bd195632d87630ca949d60ff8556a4e71e6c1c452718fa620da937c0e3223949b63ce8388a4d71e748b08388a4d3228c32c52678e36145a932c8391159498e3138658a4c3155c92fd15f1155497642d87cca4b718dc88e52598c82447292bc62f054140fe908903ea4ab03fc8dc8658a4a721a442152518e1e140a927c6270ca149363a288951101492e9229249a21603fa917c2511eb5480e7af86731ead47ee42287e4a3e71eec43f51ef841e45ca8f6c06700d207d28f0c5a30bc944368869244a3a7075c44751c781fa195c8dcc7d5115946de0108086a36b167491551af8b4647fa8d2c3c909bd467606b80fea3373d442ce8f5ea32f011c91551958c6e0ab28c9c7430b2e1d128bec21d23dd1d7e028875e85530df415442ed8a460bb28b5c5a9232545061cc91408f7b147c3de42af843a0aba76ac37d1da9458e10e91e0a2af086c8d2515383fe45f28a8c21d23e544f690891fa90a30b144285137a32e4652875c039233943a62cf913ca19b0ae48b54a8b86de458a50bc379245d236e20d90cc8e331c648ab47b9812e1ee246cd20323d9235e1ba91c691ab0df48e948d395062a2a465c2c5142d232610e91b4918b0dbc8d748c3842a46da45dc399237122d62f8919a91330e6c44c48a9808a44da453c59f22852226023915090fb1b4c8a942cd84360b321c5c36f07150a7e1ba829e84e308641384275843209d2139c21904e510061ce840087830e6c1e043c787360f1a181c37306050a861ba82a087fb0e741fe42ff86e60bfa17ec37305f90a8e1ba82a2853b0dd414e426f843209ba168c21b05a121e61b790e8870f0dbc1c3438586de0e121d8c399076120ee02390ea875b0e641d643b587320ed222ec39f08b90f0e1cd83c2878b0e6c1e24459873e116222dc39f08b51f5e41d87d6907320ec41c48259076209240fc83b103d1f5641d87d483af22240eb47eb91121faa430c88910c120b644488788fa722243e94015905a0052415c82d1055200641688008f9720b43e547c5905a1f1240cc82d10311ede43e87b68f9321f43e4486b90fa21aa451c8a9114d217e454885e824b232c092489591962322439c8cb10e5215e4658856911b235444647bb91aa1eea438c8d510e1216e46a885a9043235441041839146060a449c8a3116920a64518828904f22ec41347c791761f1a437c8c510dd1fce46187f28f5b230c3d64865918621923b4c8d70ed1224646d8768911f23643b4488d91a61da22b5c8910ad51fd6447856a8fe722342b547ef912a15aa3f2c8930ad5075e3f981d68faf1fd40eb47bb8fde075a0c1c7e5030504963eb8124802b1eec00a47b78f6e00523d9c7b300291eb63d68014a48f015425b83ba86930dc41a4434b86e20d2a1fdc39d07f50ffe1ce83fe88bf0e7c22f4f27893a3c9a90fc3a1243d481e1bc920687230ddc1c851d9843a4762876c3a121d947a610f91e8a39f0de48e751e5874e47928c5c5cb2315491610491aca4871e748ae51bb8be246ea8c2c3a52309461e1d29186a3231a3c8c85169874a45a290dc59b044545d61d29174a29b0e6c8a6513b80a644ea8b3c54f22cd44b61be912ca24b0de489251058a824412156c37d05590ace1be82b28887154c22145118a9e14421ddc3a10775103e1d2840e88130e942044407874a101a18bc37b062d0c6e1bd831a863b0dec18e4475874e11d21adc37906b50d561bc835486a70de41a9423b843a08ea11bc21d046d08f610e823c88fb0e9c23e4477874e11da11ac21d046913862a884e089bf154426f44dd8aa2137218ac37b06290c661bd831885bf088416f4285843e0a121ecc3a307b1102e1d2840a881b0e94206447b874e11ea26cc55109b1136e2a884da871f0ddc1c7438d86ee0e3228cc54f0a3114562a785148a27153c28945178a9e145a83dc3a520f5479e1d1921aa3af0e9c8eb45898b12479a920c20f236144d62a89134a2570874895485380aa214a91fcee302e237aa91ec8af0d3d22fe44187e3917e1f8a157c23504761714157523b855603ac0718086a473142c0fa47f18fe2075a91bc047076548d60a492338fd20eca401c8bf1005206e45f881aa44f)) (q (ReplayFast.packedGroup 6 0x1c029ecc6751a514f5e1bd837d0776005c11a53d586f60df49e9c5cb00ee08f29e8c5e30e014f3e2fb9168a79b008406753cb809216841da8847279320048a153c78876449a9e2c5950092120c9e1d2f922854efe2839168a73305cc0a34d298dd2127c34f4ce38b5a4efa634cc691a524e6467153c18d061b129dfc4b521d94ef634f93bb89da11729dcc37906f64ede09b868f05bd4ed62fb8622a767169c8764c6987d631a2888c7c701753466001800504ea44441684c6998d234629d8cbff06562e52634cce304aa31a2443c67502324ec4167881710221f7c4578887028d4ec61938329275f051c910869e8c23193430853ad811e02f23e3c7c70ff54e762d5939ca75716cc02e83c6a7531dcc3c08708a74f19f49d2c12308b94e8e3b987810e094e868a1869f273f224c3fe539d809e0eea9cdc6750d3d4e6612b8d18a72f1a0c8f253958ee61e04380539386f60df49c8c06b04694cee314933aa71f0dc4388888ca71b1e6c10382c725254e2e10f821d05591a3623884e08d131a3434453898e221d12991c033242e4c8a3dec2bf0f794e1e35586bd1da54b6606e92d88ad721a42b553858eda1df43355383951e1aec27a8bb6839b457c4168557039a14129c0c1950e4e14529bfc79f0d661c129bdc0df01c200ca9b5d27107150d260be871106914bee36f831ca1bf1e3c29085569797082497d4afb8d9e057c1814a5b8422038c17f936922391da629d928c85ff296c9bd87990ed207fc0cc9377066a0c7c1088bad15f6038c86f936b044a09ac05691b125764d5c5e58ae3151a2a742e986cb02fa155c8a988830276206c45e82ff0de20b249bec69305e12f2e3068bcb15214dee3b481ff04222eb457d92f304d6437c05691b115c214cc95d8bcb1531296e3b481ff04222eb457d92f301c6437c9b582a7015a46c452d8adf15c21e54299928d251e2a6252dc76903fe066410880e321be4dac9bb8335175a2bec97980ad23620ddc3cc83930ee24aec9ab8a5b0ba64dec8ff912b0b8245c42b881f5047605e401182df05e204ec8a9537b850e042c9bc4a5b95c64a3454d4769a6ee0cd41088bad15f64bcc86f91b107261da40658a6e8ed31e240658a6d14b60dcc3658a6b26f629b42e992bb14ba1c443b48627088e298a3b4c65111461da29bdc60d14c14de68238e7304aa3eb29bbc21107194c9e12c8f5a979b16841d94bad86762e363d3917295f74de427a8bad0f1e081410880e321be02749b5822504d6087c05692f30196032495d933707260e343b683350b12440c5c68afb02ba155c441881b06061b3c9b28b2e971b4cdc1028bcd171a18345e08bcb82fa0d849934b8d8f1e08149468b8d267e0574441881b06061b3c9b28bcaa51b0d849464bcd979a0d849bb5327a64e4ac29bcc211063e0e329bbcb37179a14cc958817d264d4dd69ba93771eee0954808537784c609747a653759c32392c12b8deea6e704d40194bada1be4dcc0658baca6e708443c48392975b0844071936b044a2eb49b8c33507194dbe27a84eb18a14db6883803305aa0c629b5c2b126d31dbc1c9536785b20d5a5d6c0e304220e4c3b782b1220616241c6831f0f4e1db410290df013a087c8d880c909ea2cec5d68c2502ba14c42ab888310360c0c3678c5126cb442426f534983fe4d229b1c32b02ba4d863658302a4c7174c931535f82d213829a8c52114dd437e0e591ab0f52038c3b782b104224d448d8827b071a0cd48ec856d0c460a4a85dcec511b642ec21090dea6bb13d487f4135826a04c40fa535b89d2299a59ac52f0a62147c59a535988c213629abd3570a5e14cc5305357957614c4537535582aa070245fc8bf02ed4d4e29785310a522ca29a8d11d05561dbc31f9173066a47629a7c379031207d29a6c18906b14d2e571852115b549b6105926ca5131c54944534982fa1c54291834b264f4c9c0d752f783f61e3405a92f6a5cb223497252bd816a07ec95e9347a21603f28c1c18923054d1613b8358a38f1e6410491c6a68703ac11682b0a683118426e532d8c824cb299fc1ff25794cf63878744a6770afc32b5339a64e06b299bc5330a5e2c8299ac85f110922460b484de903f207c44852818f1e4a02999d21705614cc61d383a50a254cbe2758c48a65b03bc158532b83120712994c7d710c5497692e80fe8fdb1fb40d753278fd6208a946c17d0e224a340d75325858a01fc924532384f24472990c37110421eec1a4815b05920c6298fc46122694c7613b925981de496298dc09100860ec498cc0bb262f1f2c42347b78f6e202a98ac77b0eb54c4e029921ea5af0de496b5311809a47b4019530f809a4c368f68086a4d7082c935530b832a0d5a984c13f03554c1e2ab910b257d4c164398880a60701fc07f530187124bfe0d792fd8fd620da97dc0d701f94be695483b2a38f189c06b91c6a5ef183496152bba57609dc1c981d903ba4aca97ac777251d4bce3d491aaa30709dc8e240c7818e460a978c26b255f05f495752ef8c5243344068656a5db181c14952af86c24aba8d8c21123614bae0c581c6a5d3089418d52e790e62172972c8a50cad4b8e0c491c4a5c33a8c74d84111d3d4b7e20a902aa5bb1b643c352db87e24b663178436a5af1c841ab86898d121e1a96ac20f25a71ea41c952d18c5e0a7a967c7b10ff14b3683d8442a597) (q (ReplayFast.packedGroup 6 0xa6404a86790cf61e6c0cf82f923a5004602485a105d20bc48a187ff108a0044a068cc2802301242d091430ff6227c3fb88112232201c24e8011197a4f7ca05940f19a233742f3856f0afe32fc20986130c221cac66c86fd0d8900461a0818304e209bc2b2801105a1060e3f2826c823f0d04414836504061e441c58837105e075c446811f012a1c3c0c1481386f20ddc0a08363151d201e2d093f88fcb0a5c65f443b907223021f2c05b19ee323c3f28cf519e233b41f28cb705ce344c2ce8675093610ec67393df2816503c67f8d0f0bce104c39c91a90d421f7644988a0887733c41738d13093619d42ce805119ea1dec1bc8773068210ec00281130246340c3ee86a1116e21141da8807037e05543ac8bc6900f33d41a08cf105ce1dec1bc877302b212b468387590a622c123eec37906ee1cec68381bf095a2bfc1b18bb288770d0433a82d1102e204c408886b100e22bc35087390e76343c68391bb19fe4f3c27c850708be340a1f2ccf519da04ec178843b0332011c08c849d02921f643ee881110860f94673834105a215741d9443b893a046467a826d06f20df41f28ce7068210ec33e8d0319d20a5c5a38ae50956069468348198c0e0a2a21dccf502320f946738341008e0e64136821706f20dec1be82d1102e204c40c87df100e10ec0a491bb1a06069467f8d070a0e12ac9e7916917162d1c68785e7045616643f743e5a7be502ca078cff1a1e179c209859907c910ee67a884710da117422f84f9087622ec6878599076522ee27c8753279e341c27d8cfe887709b41bc837d06ee10ec687940b19ce33a41a0829716922b941b18b42887722ec2098cff230e10ec2648cfa812748a4350405f842e024c02f8014971315bc2bf86c487032bd45c7835d1711019618f82ea80b74ee46a1805b19ee323c68180651a260b941718cb719e233d46a884911aca339c97c8ce904da0de41be8377052e0e045a18b4f15ce0d843608b58a5f332dc420c047033248d21f2c04706f20ddc1da884710821f8444f81490c260d8c1f24d65808e0de41bb93df2816503c67f8d0f19d2179c2098381076a211c42087e1113e052430983e586c24e0c5d940659a864ee402d8c8f19ee01949fa8cb706f20dec16f81131a06123c33983e50d3e011c6b288430765359602387dd10d2202e9dd814687cb011c247922880cb4ee4681848f0ce615fca078ce707ca343c6b2880b0d4222bc432845f09f245a467f80970be20192405d3b91a06123c2bf940f19ce0b742c2826d06f20df4674829719ea1cec683880b012e33fc9e792f906be0d8c5a3853f15c94be61bc837d06ee2d0c5a783610a7e2b9a405c26d052e0e64110821706f20df41bb880b16860d8457381bf018a033465b8033008e052402c87ad0fb1202e136829707020d7c1b18cf104de0b844058cb70fbe011c0a44d65a80232dc1708cf10fcb09b42afc24719d1019688c940f19ce019413643e58afe503c67393b91a06123c339826d0bd60f940088cf50e721a84457911900cb019413943e58afe503c67385eb2772340c247867319ea1ce4350855f116621ac44f845f07ca46a22afc39904da085c3f285b90b6a33ec1f08d0a87cb13e4209916919fd019614b8ce880b7350c02d859d19ed016e6a193b906f20dec67b8d130d0a0b7c17281131a0632dc24880470b2616642ae855f04da085c1718d0b191e343c678940b19ce4e643ec886508be13e49e78cff012e1eb402d806518ca0f9467d4d4384da350c2d0859f1ac936de24393989b23006c01480ce9aab0ecc929845c9a8709b41208d429aa3044ca014d439a763554136823f197e09b411f8d431aa20b8c69a4d4384da08fc02493b92286350c339849302361fdc3ff87fd10ca1f7c449845d028e13b434f4d659b220b8c6b24d3b84da08fc69d4d5584da0b846aa8d65848235926aac2e105ca4ee41648db71aaa012497c88a69aab09b41208d54a81f0de41be93e89b6f126c2418db6a81b12741d9540b86f20df42fc93e8a81313ec1ff4d1986823462651cc9527be328aa03c683239535d608d81469aab35d41728d5498d30de41be93fe84db31a41bd837d239209b2a02c57f0509500e08d837906f64ee416f86851b6d500608c811b19da4ee468153ff85260a242fc8284a7fb0dec1be91c8a7ab15dc311426d98d209b49ea53fb85e64fd417553f980924f0a9fbc5a90d8a15fc31153f586f20dec9f9c12b05bd4fc616382bf169d4f569ea939307d92e9e5f68321174d4fbe2fb9174a7db16a43a986c4a44b129c91251fba3f60eca9f5c37906f60df411a802305be15e411b53e9813a0a129efc37906fa4f5e30180a9050909b6634837b06fa09b42b682369ae3331c9ae8ab29adb005c1dd4d698e02331a698c01b0775331e26384e921fd09b663493d503da0de43b9837b0f020df41bb93d707d20f9c26f8235046e4f6c02c8021004615dc2bc85b10e120a1416f88d31a6235546b48d7118ea331c6b693df0cfa09b2663c4b1095e331c6ba811927b24e9691090ea84db0e6c23f83c7109e2134434826d198e12c49d28d6c84db08641bc837d007204640b88015152a09b453d53d98b224f629f3c3c708ba4f96434884ca7c7147c56d47bd83021c543de53e189d62b6a9efcd69099235b29eeca4f09d6281a9edc77306f61e041bb833d0d76) (ReplayFast.packedGroup 6 0x106c20c8dc31b765044a0eccdb28370fa40b88c86a83350246818dc308460fa46dd8889190d4d8e27a8c2ca6bb15449ae4c29985213b461347b390d21eca958c2ff282e05c427d8cdb198e36c2444c2ff096e21d60b88cda9077066441d467b85a213d417f42d18ee215443bf870121fd017e33a87e10b3a0e6444481190d421a7c0fc817f0cf60b4416785270a060d840ae887510f6206c41287d726c6017c958541785fe1dc42a8877f0a9e1c0427a932e88a3129c247845119b550563bc87710a9e1d5c2a252e1895e3592562cac51b611ed63da8842a443153c98992e10a8a151c6c6872b0332167435092211111504e3a9854f09721512a08c5ab248d503e20a83b4a81707840f4854f1aa14b862a8854f08fe129c2498d8d1b62487c00d8476a4d3153c2748b32998f12c477f4adb8aa2153c2a98409080e00a42bf847c9593153c2a4440f8a9e154c0548603081d2b1626483e31b3920ee3958548891710c421791d288a33bfc6d842ff88a21cac24582ff0a9e15142a4847f03322b1456484b5097212ac6c68cdb1b62011c41d811b25c12b162a7848b08a21cac2a282ff158a340c6d48cc70d76153c6b483f115b535a62a99268998f0bfc3b8877f0aa635a2562c48b0a9e1144395854505fe502c6e1445189160bfc5628dc308a2331ca05d4031b1a12a46d884c907b63672663c451158a0bfc3bc877115761d5c3598cc688a32b1424582ff0ef21dc42a7854528162ad455884511b62475c3418756a817153c2a28dc30ef21dc4a018d8d281236a420d8caf19c61d5aa04c54f0aa6102420380190ade0eeaa01d2ab082636a2a00c7630aad4f7606c80db0f5933764498698958b153c2a98d031b52337456e8ac507e22aea66ecd031b52122c3a982ff0ee21dfc2a98cdd1ad31c046b483f124d313a45614d698a9e0bfc3b8877f0e022b6a66ec2ff15931dc43bf8d6894d3153c2a98a6114d20fc45314a97858e49a2245c48b1b76153c5648cdd152e07840f482e70389122e9ee8cdb1b8a36ec2a78ac919ba055477f8d811b621cec2458acea7bb36ec2a78ac919ba07840f4813b03894f262a8854f1a754ef620f83b495b713a456d5383a70629a2564ca971b761de43b881e103d21d6417381c515914eee91086a0a73307840f4854f15b6148c28e8a6d159a4d2e0aa81c4952f1dc454b934b0ef21d629c1c51f14c14d2e6dd934b0a42147c55d534b9b76153c56e852f15692a5e6dd854f152e2b2466eccdd0a4614cc56e4ac98a9e1b0435691d71b621204564852314c92a5e6b98dbb0ef207bc3b881e103d21dfc2a78d8122e6071c0e2815505ca3bfc18c83571b622a5c3ad93cf1b52120427d8ac8952f153c9a58aa7152e0d7c56e534b8a9e148428e8aad151a2b3c19286bb26954d7e36087790ee21d629a8d2ab1b514b4606e92d0a603147c60552f987e2302a6a6cd4d0aad4b863f48142a59306fc30f8548a557153c2a991871a0632bc2108dc2a4d31e6c313820723cb47941c551a98f3249146a6d25f0cb10bfe2a887830ee20bfc8d48ad285ff15443c181f31a9a0b1415c82c3140229ec55282ff223947969348834a35319ac2a98551157e153c5688d0315660fc46d4515ba5561d0a899c47f09063bfc6534d299a5232ba889c12d08f93bfe2a8854f1a85359634191d69aa307042a34d43825a11da69dc3a7232134a66488257192d344e17a82ce9a1f32848f38c929a07153c2a98cff8bee101a67dc411083e329267bc727032a0d6267ac36306c22a3a676d2c925c1339e73b8eff082a3bf233dc67b0e220b4266ed35114d133663d287088e171e843854cd189ea4f72435c5911a51202e3ef886b1015330e0488419281132fe0a4845f10ca1f6240bc86b102d32f622e8cb7801a0f1a658d3e508b13266227851b193132b69e4886c99531c6c2884c998a2213ec20c8c0c9187085424986730236230c64c88a8994706848999142993b17dc2054c998fee1ff443288932779325627a8ab0991f1a64646c60d0ba92e2e10a88a8969315dc11c4b058c061032572c2631ebd230612a8f0291770e7c090808d0f5922862a2818b0a99204e0c585188fdf0c1411d47e58e3a1d5a39ad15b24351cce3ba876d0cf31afc3ab43e58dc24d7a1b6c0910bd2106c88983fc859b010401d8dcc859709f40c88352833f048c168819f228509d60228341023209d44049119102a1fdc168855d228509c628391e484df01245e6422988fe4f0a008c3e504520044115c47f100d08a669d83e4833f20443fb418383fa4c0204ac1230129047e2d080492285025633e845e80230f94008826d047e34e2008c3e500b609b40088c9d1932323402485a10232450c3fb87ff0ffa1fec40088110fbe2114414889f05d20bc408f82d10cda025465881830dfa091465641838b524fb43628ca90e5606941b440959022446404a8ca3082612741da411f8232047c24e8148823f0d046518c9502320e641bd837d06ee06941b0835d1952060c658875317322d64165811e8307104c2f48612823f09b410b837906fa08ac11487ef0f5a179c044828480230f9402d80111a750256414831f023209b41b683410bd6060c16882cd04e209d439a87330cf20be414b829b05320254447881303ae07e408f4183823209b41b683410bd609c413a82d106ce0da4166860f0536)))) (q (q (ReplayFast.packedGroup 6 0x7042a44229848a32e210bc0ad03c207a4114821719ae334c0e182d087fb15442a985b50b6632ec8f38cce85a31064670805f0ee21dfc38086e9183a148c590421784520ff410b8cdb19ba10641684d5f8aa243fa60ec54f183933761fe8229042e336c20c8cc700be1ba46dc84fb0aa2153c2748c1499b7017c6d68cdd0dd2336a66ec7710efe1c0266dccc71b4615442a783db1b2a1324624851f183132f62a885530b6a16cc69191e71b2930fe99484368ac315942b08cbc985b15442a985b50b66128668f91e71b050fe612b8d3c842f0ff4114805f0ee21dfc38084a11b0a364c3748cdb1a3e30b42da82170dd2125c2c8839d09f6362468683f90cda30fa66dcd930dd2125c2c8839d0aa2153c2a991e71b0616cc61684fb1b120e9c8c88d0d1ab20fe4336821b187f1fcc91e4c2d8aa2153c9f08c4889431dfc11487710e020ff402f8c3f0dd212846164c3f80be30fc2da85b3198530fe02f80430b2612549de883d1b5a1ebc3bf87710e021e0c6168c3f025a34342bc8cdb074e161c1de8cdd1a5e48741f6804d26464a0a66ec4e92299336e02f8cc31b420f8c1288c8a987f15442a784bd1b7213ec2748c368943010c2c9854f0ac616d42d98cc319b6128425e93bd187e210c2908cdc99b7010c77f847f244e4ef2661c5510aa634bc8f38da0985b107c0218593073215442a78cdb1b5a12549de883d1092330c6af83a72322358c10d87f3183a0fe62a8855307f230b42758d689abf153c25e8db909f630fa686c5510a9e444a661c5510a9e15943368cc3222636e266dc0430b26153c25093bd1086224c56484bd187e14843514ac98942164c2a8854f025a11f4336869e87fb08a402f85510a9e36946e0859107fa11fc5648cdb1b1634346d783a72322357c33a86e9245534366d2822907fa451c66dc05f1b821dc43bf8cc71b5e1c0437485510aa6321c2648d9923ce0f7c69382511901321e2a8854f0aa6312461683f118312b2623f89b70002001402180371b16320466383df1b5e366433984c927cd0ff61fe8043006e362c22bc3e919010ff66e08eff1b5e19cc02f85911b4a02446438ac91932362c24784150aa2153c2a98c0b181a30141da845707f20ff441e4c9980aa487a643ceff1b5e36fc20d8dc100be1dc43bf8701090a1ba46084ac9842a34224dbc5510aa616d42d98d2723ce3662114c229190e214c6868c99136e362a1fec849073a2b241fe49b7882a010c02f85931aca36bc048839d0aa2153c2a98cdb1816303460289b7076a115422b83f9107a2b263d687f300b20efc5644cdb9aca120c6d74c999a1a326424a8419015a336a64cc4191aca02b43bc81e103d2153c6c484fb193214b40e38b1c9a1b35940568da31b4a361420f848919b707840f4854f181a148c0e38b18990f359405681e103d2153c66b8cd30386335427d8c8709022c92643ccd319ae359466a87790a5a3262114c05f0452335c6438cd2995f095c6604c878122106465c804118be1ffc3e480bd034e332a62fc5950445301e3d885d4959316c48d08d98958b095c6a04229896612ec23f805f045233e46848d051a02164c02193bd08a313ec41e8865012a0b94677422980be11fc25d84b3015a15440f081e90a9e071c1148d891b0a362c6bc84fb034e2cac35d9268845301042ca93c280bf48846c68d0d0b42017c6578043045211424dcd253012919ee3f0814885ff153c2a9918680bf48846c6845108fe017c17f854f0aa635846dd84b90956336c6d8804702e2046c6438ac90332461c6d48ac50cf60f8c6ce88890fb20522444c7af10ca117422d856307e20f0233dc4511ac236ec5648ac50aa6153c8c38da90a8648846c6805f0972336c02384ab1b620bfc62f85511112305460d89b9180e20f427e867a958b11446b08dbb05fe017c25c8cdb02e2321c2558ac4959335846dd92211b1a114402f82ff1ae6370c56486b328064d72564cd61159236ea6b9c54f0ea615226b0cd732556222442387e10a3648846c6845108fe15442a78cdb097e011c1d391911ac204646c081a502914ac62b283fe9ae7114402f81ef0ee207843bf82e505ce1aec6b991730632234a444d2211b1a114423f8889075d4aae9108d8d08224d42910c45100be0bfc25d941c9b8b13d42a884eb1875354667181e103d2153c4298d5088a3017c2288d8d1b8a214c66d4dc588a23634a0d82fe88a3017c6b28db109061142444c0491a19114617f85510a9e13ac61b8451187a14842a28dba8cf708141cf811b02da4f743eb888b21bd114617f84eb0aa213d461d86b500bf15442a78dc50cf622246c692ab0b3a500c6d48dc3082210546dd8caf00be11442a38545033206fc3958cdb008e21d46d883a72322475c6b0866d244121d633993bb2271017e17f805f190e21d44448d8d00be321c01e847f0cf64aac6d48415195e10446dd8dc50b3a0bfc2a784ad037e36c42a486730e560ecc421889309ea1a6202fc8891b1a19ec9558da9082a32bc2088dbb2806370c2a785530216113496488891b1a505c23f8dc50b3a0bfc62f85510a9e336c26191f9008e113c8c883b31ac220f442388431022224c02f48898cf6153c2a99419195e461c6d492b11b86105c6dd941511120fa464352b18aa619ec2a79419195e461c6d4931307d2321c95888891b75506617f94191b52) (ReplayFast.packedGroup 6 0x314e5348c9300a600246918c53262634b420b87710efe173c1dd85710b5a475c3808d2f094a34942428c1098a7002469189b70ee21dfc2e783e918a6331c25d8d250e0212942648c8698a731ac4db85510a9e173c114817118a612bc69284c909f62b42629c7710aa21dfc2a785cf0e0212949f190fe94d3002469181e103d2173c05680030276314c69381c307d2068c635817114d1314e2e78003027602b40048d23136e1dc43bf8c1d28161c04252856b8952314c6434009936e0e6c1ef85cf081e345c10c82ff1926000c2468cbd1a0634b42c785eb0012502425a84a91a5e349408d84c90ce615ac22e4009881e345c6818d2d0bd60bfc649808f000600fc0048d1e997b173c17f8c930006349c2078d17091a32f468f8593008e0ecc17f884719261f2c20f81a3275932f609d8d2703c207a42a782ff1926070c0d183e918d632be0b8938298a7132469248a9842a22a48d388b4894b1ba4697448d891a129424e849f1b251296243848d08fe359424e8d88891b129423f857123ae16b424685ab282912961f4847f0aa2153c62984a51a6211da252c4a518fe124c60e8c8a894b09742438d04891b12346e084931b5d1236252848d1b71314e23f8c531aca126424f8dc098a712642438dae936f26dc616c5510aa6333a4dbc9b704ba335a250c5510aa61282599c5ad21d926de1f18d3f07c6095c67e4811809602748a44559823636da244c4930d3d0ff667e82571a7d0f7e2d985b51a1e0ff466183df185a33ac24443df87be16cc2da83fd19861ba43bf85cf0ee21c04687855904522b3425b88108ab30f7c2d985b507fa330c374877f0b9e1dc43808d0f0ab220442548acc90234e644db455987be16cc2da83fd19861ba468785590ac61a7c45b87df19ba122408d8d3687bf1dfc2e7877107fa1c046878cc50b6616d42d88dc51a262ccc09d81711022130c66b83df1a4201ac3f74b338b6a16cc6898cdd0efe173c3b883fd0e02343c6e28cc30dd21de42a78003045232bc244815519d630b425b82ff136e1d6465e84fb1abe2ccc29d8c5299d71ba42ac856319d5344e2d985b507fa330c3748d0f0ab2158c2a8854f0b9e0e9c8c88811045212246638ceb185920462d985b507fa330c3748d0f0ab2158c34f88af102216c40b88cd71a3a30b41ef8d211ab6476408c8d129a3b1ba42ac8563232d0ff668785b30b6a15642b185b10aa2153c68e8cdd074e46443048d65095e1a0c1fe8c2d08fa011c089802307662e5c8d0883d02e2348463d8d5b1022354269bc045028d347668e844f1a1e33142d985b50ab2158c2d881ef03d20b9c171848907fa04e4022811b1a6e051c3ec881104ba335c1ef8d211ab6354668991d89a6f01141d0878303e605c466b83df009e34846be821d00d64a0c6518033195e027488e4d1d985a4f142444d118d661522687c5b30b6a11fc6888cc31aca343c66e8483185934462d985b50b9e121424b849f19ba26dc66d82289a1f11fc2d985b50b9e359466e84870902000c4db8ce3195d33162da85b3198a096c2444ceb809248aa66ec5510aa634948f38d9699af15442a98c7b23ce31aa662c5510aa635ac8f38d1c996f1fdc4534caf8aa2154c687454b848a097463544898aa2154c66b44518452000c02f854f0c12152c6828c91279e214ca098d0119f234242c98411091211441d6489d84ae0974638489b91121ebc65b46138f8a213a308c4c9189118262598efe8a9708a402f825704b60b9c69b4455821647f2229c3a723220bc2114ccb9195e017a10bccd51a76331205fc209221902f62558d648013108400440378c121752004d1410e5602f2001c0031a06000c2078007815a0a32001c05f0006095c10b82290006001c020805f0b2a08546a08d4f2436106c2f4809119b6152c23f84b70972184a003c04100be1654a0880091a7a001c423880118bd002612b805e800f336ca098cbb1b4636b424783b28007085c11480bf0086358402f87830ee219ac66d8d111a0a00dc2c780430012000c00385511b0a34f461685e908361934308889b10921fcc1ff867308aa114c6c984b9187100de2c78037000234046758c670bd2106c32683df0c2233f42d9889c817f33746888217045250446a88cf91ad202fc6804d51842e08a46a88d611ad310546804d61a82233e26a8c2170452504467c8d01042e017c6a88591012235826a8c229042e017c3c187711aa219aca0894131b5a364c0488593082a358630f80bd8a9e15142a4847f03320ed498b80bc9aa3085c1148cdd1a223544a098dac9aa3354420a80be9aa35044a098d92817f017c2c980910aa602fc226847f01e64c641da40bf80be164c65d88470f9602fa66ec607180f02b414947c9980e20fa309c39d0fee1ffc422940f1b12364c61686730fe5152e2a787ff0ff61f2444f80bd0c2606642a540bf8a9e154c2a3844d033203cc05f4cdb895a3bfa66bc5b50b66333e67291e719f932ee20a83b08453085c6698229015a502c65d8ccd00be10540488551199e1b943748ce109563354264935d1565333e666804300be164c1d8883f0f62211c3e583fd0aa6175432280bb889a03cc05d4cbb815a017c3b8877f183a3384a0587010dd212a464384c919a9307625a8d50913b226c44e87af0f620f1c27485d48453017c66785530aa2479c1148cba85a3)) (q (ReplayFast.packedGroup 6 0x8743af4875892621d20cfc67d033d1cd602087349a3f4e2c9914d1d857e4b0a68bc2072525321e36c8c86994701046514d13840e4a5a687d39322c533ee24d8c92951716ec545471384121c4a675c593246d1c2e1bc870a99cb037496d4cdd83024a92667c207257d33161049298997b0dd48664c9b8b42326a65dc7a922e5115e23f8456859b0124166468d8db21a321a4c361069122d610c88b490f31e7443c4caf89664e5a655c54f220900260048d2a993701241d84997993632ac4cb835d129532ae1af83631269326e4c289b306c224da139d37504a609846fe408f811e17ac1394c938b3a0eca648c5070819321e2c38585221200cc1e884de91231b844484c6f8b7616f43c34c158a7e305262ec6cb0601316e13b8cf698b3027404c911c98a7155c99a8438982b11845644b2b8052006c08681bd019d2b260c58514958b1df43bb869124092a2e2f985a30b1501c603881f494d34dd4533c25f04ca4c9a21ac0d7086928f619b8236924309b4121823f18dd247e48f89210b15276e0fe8207040627c244dc4eb13b5226644c841d0826426a44cd089082e42123e5c6030152150420646398c72162a389c2bf01aa4d1c92246ed8f3a2a2a33bc0d70c4e10e2325c76f0eee1d52309c79f0e0115ae28f9244894b1aec383448d8c4e46a222bc487093e12746c98d651b110fe60fe92c0801f19d4167400b80164b841fc800f183a36ba007c3f9136e003c00583df0b9e13242a881e103d2307442982290386123422b83e9190205c4533448d845215441f48c8102e22aca22bccab007e02d422b805d02e20f1c309808087f326dc007800b03c207a428d83f90992214c0e1845588a215442a785310a463052228c5510a9e2c6c28f8b2a87f3146c007800b25c207840f485cf194e000c09d81c30346153c1f48caf18fd022e2908aba801f173c00589b725c2003c2d692e119c6214c045822900a60eec17f84c907d215442a783f918fa05c4559851f15a10fe62a8854f09f63054568852f09ea312c3598c86811708a417f85510a9e154c6d78da509920fa4640817115662b441f88abe8017022c2e7800b0452182400180bb0b2626dc1fc8c9b194e3244899867d024613240248d5487f3173c0058229136e00241de845507d90b46432845c817313249d3408b8b9e002c1728228801702ec005808b279202e408d8d0504b60b8c6b740b9891a164c5cb408b801602ec2468593172e044c045808d823604646ae408b8aa2153c031c68308f9002e00483f9017612342c980470766211c3e585510a9e0b4405e868308fa006c03180f30016042c56d8d49192e33b46a081a3012202e2031c06b010d002e05d848d0b26011c1d9883f0f620f7c00584f50ba9002e1fc810b01e626dc05d848d05a202f42e7816f02da164c02383b3108e1f2c41e87af0c9634a412b800b15b6011c684806319f602e2005c00b011e022c04680911132114461f840f18b51146046809118ba30fa168c9b708a212941fc80bb091a0b444db4561958a3402168c593008e0ecc41f87b102de20f43d783df07820f1c0308561001a13d42ea86270f32155c43f885b086e191409d84bf10ca15442a7856b02160b4460a845b082a329a168c1e103d2153c1f8935d0d660b422b5c553089915862c983df0aa2153c27a8c370baa1e64313855710fe216c97c843689fb0b1407f44a5891a04ec2a8854f0a3612fc2529301186d12964db84518992003a1fcc9b7077a173c1f640bb87f233e2031cc9103463422007cd0504ae3512004c9b7077a15442a785cf0012348c2b58d1f07da164c534847f001e0e9c8c88d1b00c60ecc42388430f96224c05d822927b234bc05e86831a4e11f4208801b004611446498091034602e4079808688a3153c0078551074e464468d8a6908fe26dc2b58d1f0b26173c03183b31086224c05d822927b234bc341847d00460ef41f6801b075b042c04340bb99b612cc6938d2f094a2b22031c04919c9003e534847f0ad6347c2c989b707be3494264800f10ce21a44258843078e00041d9400f936e34942648a6908fe173c0048d23001e324c001811b08ba116c33b871309fa26dc0048d2307be15ac68f85930b9e000c01f8cbb107a1ebc1e0842f078e0184031883f0f62211c3e58415012231642a980bb0aa20f7c322844b0baa28f4376820923a5003e4db84c914d211fc2b58d1f0b260ef42e783ed0012348c1ef85530216003c209844d1a5a191444d883d112e0ecc2ea804708a21292007c9b7077a173c2b583ed02161324534847f1a3e164c0048d2318b20e6c1ef85510aa60eb441e883f0f5e21243d883c707821584007800b00c6018421787f307fe19dc38984fd089a28f432282090baa075c376888e94d315ac68f85930012348c4db85510a9e314c6498a691a4e125420883ad1086224c65e8d25099213ec61b4cbd8aa2153c2e783a723223bfc6b28d1b197a08a2629c56b1a3e164c4db85cf0012348c2a8854f000600fc65d8415091a210c4498c531a4a0e9c8c88d651a3632f69ec8d2e98a713246054a698ad6347c2c989b7077a173c1f683df0a9e154c085844d0a8e19140cc81bf0452123402383b3108e20fc3f087b10baa129427a80bd0286046c692456b8012348c4db87710efe173c5348c9318a6349c6718701094a15ac635d3132829) (q (ReplayFast.packedGroup 6 0x527e27a84ef285151963c2878325360424a32912105e152761d183a107d9526e13c80c30519526609b84c2a92f09dc16d9206a92b0b7c178549384ee0a2aa46c63f291a1ab4a3f54918eee1df4019947f0d5a0b74178812d0d21523e42b8880a91b1ddc3b787570cf21ab47695461a6821522a26c277269951160c7944c88d7030c06483a107763b4c94d82dd08d52f46a30892a96072f441af836316052f4659d835d17a150c6a18948288cf119c2a653218a5e155a85fca0d147142ee3c287830bfa0a14a2280a103e93b16957882322be4cfa46dcec52176236c211841f217d4bc610f8288a4ef4c8443f4a2982aa072229cc53924ed283e41092f0941b2834507836114511efe3df92aea917170c32154898d5a0bc2a28c7770ede1ab43ac877d26160b6ca288690a90f012c0674a0d86be0d8c50653f1a7e22fac15d8b72a90b28cc52382bd1435520e2f98622961f1484587548189ea237aa3fc5f328fb18842c5547b912a1cfaa2bd457006503e607c8556a8f30f244485477826e11eaa37d46f051551d63bb877d284b0b4ca12835698a71e3c6295473803e00b406751238f0a1ddc3c1876f0efa0a2c3ab821f0d5a18e42fe912287af0f5c03c53278efa4c9c31c547189d62df2a37c09d019d51b609684bca8d7007401580cea8d30f3403c53cd802e4f329ccc7770ede4e62a33c14d03815196081945725350a8e06e82a2a8c7506c1928906a8c326c4191897ea8bf09ac1444d61831235841ab545d8b52188aa2dd45705e1516635682d705d5515e3c28783025e41d2055c27d0155515629e8aa6a88b0294a2254538afa160c3214d838f0a1ddc3c1828b1b06511257ec35f15f951463a98547095a0bc2a1dc12d02b150d63bb876f0a7a1b043ac42fd82ba0bf2626d43b18990986a1a8261287713d42748ad284c350d4130943aa86b50d427a84e9154a0af453d5435a87613aca1a544f8b860f62a26c5190a2e11a42a6544b81c201e29d8c77706ae51128cbd197276151263068bdca88f082c0ff820514bd51162fe8284a887083406581109b03076c6c0544181c2059403c543ba8762b7aa18c56d286150fe255847aa87b30045888361176950ee55582bd14fd50e658a852317f9508e35691f6a6cb4b6c9b246858d0a508aa1bc21f051950d65be82bd17e9110622085c307d950ce1478357050950c62b786428c971af432553738f0a1e0c3be807909c20e9c9b9446b8eee1df42c2869108d600ca9d6c57b275950be2fd840aa85b026c04c81f4a857138c5fa542989d22b1aa13c2d3239e50960f18318a8474b0c2615421805205623dfc7bf2711507e29891529ab70b6c6ad53018a7e4c02a0ec6ad0d21506e487832b12e150663608756a82f13d448754138efa05a4a0983e507463b4c10e941584420c72a09c63b0c7e1df41d392c31da6087418e540f8ede1df49e8540b8af215fc32154038a7a459a8c8c6c123214c2e16d930aa7cf0c6418b816504714f8623184dca7bb07641c953bd8d6a1c129ddc4d9095e0fb29d6c5810c854e663558754a72f0f2426c538383124d761698356a6a308741108316a67b1ddc3b78756a67316ec2f2532986920d840be9338a64f0f2494b46398c7a18e2991c69309854c6616d83569a574274695908ca62f1e143c1912102b14c062338ac8a5f306248e752e780a2056296dc3a707461362964c169063a44d4961c221074e1a3c2c552c1866e1c0a95fc76f0efa1aa419b8704a5571c540c08502a54b087c10e8d54a533146c262529788c61362949c58b2507118c89a427384e6097c9ba516389be458c26c5269a66a3392929ccdd25ce339291ec4f516c948de12b823f1c1948ae6fd82571ce1489e131824904aa3d02910c4f516ad15062a0927ca43f13d44fd520982d20c728ebc2551de12bee9048556903f0dcc367881f15f5469e16982f09b0706346c18356a32f0cc41918ba8a323150c3ac516382c611ea8b0c2d3239d397e7c682551cbd452616991cf228f078c18e51418a2e14440c791ca90f31e748b08878a267078c28b510d89d630e2882c34d03e943fe1db86c30b5d41d609981f49d6b41d475a8eab08263ab2866ce591c26398c4548de0a13705a418d40f9a21603e2842c5a505e53eae0fe8fa186c6231277fc17f0fda4cf275ec87119b919e63bb876f0cf106c6299933f22f606c2155d1e7231a0aaa626cadf04c313ac626424784c2091c7a04eb986662aa275bc07304753a3e7478e4b04963812747c26304923f526fbc25f048e37a26e2cf8f1d1e10547d04db19b622b7c2788c409b872aac2788bec9acb35947d08f8f08223eaa6e0c077047136fe6f4824b1bf936760398d9c9b771ddc3c1876f0efa44ac1544db789ea28126d8c4f509de2b2a6d7c76f0efa1c226d6c3e309bd36a603580690639369622386429b3b0c2c11d4d99882637da6cbc41b086d36363758fae9b173bc40b88dfc9b0704bc0fa4d8183d604426bec21122e535ce320844c9ad71dbc3be87009ad310f48934d659aca3e2c20b8f869acb104c20e8f9c9ac30b840e04d5f832a14626adc18906ad355607182aa9aa3221445186509a630a9c3214d2f9d72104c75b4d2d9a5a3e1c20d8e829a5b10842098e869a57105475e4d2983b207940884d27841a0702691c43d22e934862b8856d060a1fbc01182de8ebf) (ReplayFast.packedGroup 6 0xcf46af92618efa52d43a9805907c62244626826124c20b0ca0b89b0a4c34a94071863f00b2021404194652922484613c82889abf181c3be94b50a3601641f188911abe313289ec76f0c0e0c7c3bb86250eb21b0435a82e72402511c6d88dc3058622d2795d13d242212742418f2a924b13c44925239856a2d8a91bc04d262d48a69cf86a2a44f01aca67519983c614527f7cb47169e0d745764e0f8b3a011c25392290d4519e633c901e9a630ad41618b728cf33d3c1228fc080b3112c02c464381c60442220c679088209741218fee80b3016432182929793383c19e45c58b8a08da321d1b100b21ddc3b786250efa181c2f98d310d6a1d6428d91991a52360422394b3063e52d42e785bb07c2190c26f80e30222510c0fb9345244e1ddc3b787590a360b0c56988790f3a50d491b855709d621fc60b8c4710e230ac66e8bc8a46f29ac1ae8a98a3331ddc3b78d310d6a1d6428d85f30c0e46c402c86250efa52d42e785bb2332111c1f0864301c604446c081f709be489e6a8910ca33334c4a59831f0eee1dbc35a87592297146c37646538ca6518a886caa909d62fca5ebca9f09d62f5a569d10d1596138c569510d89e24432891cb95064e2aa2698c621267217cc02c8d309abf18946af9191288e43363cc92610cad34c614484471a6211ae23594c0916b22d4a314ff385a6481a6a8c7991aa2155a7d6d149067934c62e28d309ce7386480882511f7d383e171831c9c1b4de4701ce2904ba3d726dfcdbf1fe63eb41218e729b7f36fc6ff82451c1d36fe12e8e028ca749943294dbb916a49ca6afc6ed1b8522d693294a88cf3382c6fd82451ce1124e20f8f58872308441c844419f52094479f40598896016433c84410d5a1b0435a93392246357a235d227246e36fa220d33d00b317cc310828700b21b0435a93132672452a02cc0590c42032c3bb876f0efa0bcc3ac94110e0a4ce42208e0c80b30a1c2f9844700b235549d6940b28a62a2c23586c1233111ae2f98447050e01646aa86430c421dbc43e8e0c80b3188491c8785020a1e0c08685c51b3a07d42f984470c860a5410e8d23050e188406580c3019201648d8872b0eee1dbc3be875908d61b9419b8589220608ec2c580230cda51440cb853d0a164c4c0ac84e1116a124ca658807219922d612a9373116a00f48da8f991f4e3bcc2648171158d22d67c88dbb11694dce89e921109063e9a235c5f3088e1714321821d01964ce4220846b045a0cf21ccc39906793d262ce8fae916b3d2445a8f86a5070ae4161895280b3112c02c521585c64ec41454e039e8609447d64de384b2380a02cd2152506378c02c86b526721b043568d5fa93a357a954c11b09222e5a6c1c11f2552326a6afc28b0bfa087c3b787770eb6032406580c31da652942c58285285e170c082810d1b064dcc2a391cb1abd48563b7877725061d6c6f180590d6a4ce406486c10776032c22051238b8a0a2c153921522454a0e6f180590d6a4ce406486c1077617cc143914ba47235548a552398d6a4ce4356821d0b8a5274a3f40599bc61ddc3b787570be60a1c02c8d551c1a21f46d2519b85e6529c1754e0d8eee1dbc3ab82871aaa4eb42f9875923624ce48a5941105e60bc419e82211c194666989914b87da111ca454e0d85ae0b54a3f929b0b86510202cc7770ede1d5c3ac80cb018603243c28783043a171402c83a1262651fca48853d28a2008c0708073032e04340fa4dbb8d3a0866449880880b3171410e87770ede1d5c14387590196030c0648de301e61df472d914b0dca11043828337147a162411d82950c8251fc02c8023285e19b4a4b810d1b76065c285853d02b240fc10c8e0d233238ac8cd8e1ca333466401d93c2a2971ddc3b787590196378c99c84408f6f0bcc1ccc30505e1086672d914b1bd63d447aa8f451dc63d5c1cc803d012e22d410c811b0f6d452e7a08e2b1c2238844548dd89e8300ec040914b228538366f58f511dc600f424e94c888831714a4e921d08820414086823b299e48e4a0992830a8d37a67a08e0d1bfa37a41278dee9c1b533412d82411c195336a668e4a9e835354132824d04b23d02a6bc02304755356a6a8f3704a23ddaa6ac25d04863f52a69c5990b263eb2a68c5950b36168486854cf8b8a08e2a65cdf31baa532c70054cd848a3812a65c0472369466e02491b49cdf00f48da4e5ba336167c2d0902c9bc7188433c4493892637846f1848f1bcd124e24984a7092239ba249ce630926396aa64c3b3108e1f140b88081001a2e5aa63d02d093e3bf2a62c051095a50eaa60d22f1c4e53046f5522fa98a48bc79a54c584ba090c7e454c39c4e096c6f554c184ba091470154bf8ce61a82a5ec2b914e525864b089af057225524b0c2c3056a2582a5dc31d067952e63bb876f0eae19e43569204a96f1e646a654b58d6a184a9b9d10926e552ce3b7877d2779515e1109456a963011c25391b4a8ef1a3ca3b54af808a3782a56c59921a952ae2fe8642a94b1ddc3b787570cf21ab431c53ad888e4eb299ad33525b1506e2918c0c9b87370c27a94a4a4731e143c1913502d248e25e8d41b17a150763bb877d2839518e3cd838aa837518c198941aa9531e6c32b51918eee1dbc8c8525fa4be1952a53c12b02b152962778aa2a94707e498446538f36194a61dcc3b09d62b32a50d26524e5))))) (q (q (q (ReplayFast.packedGroup 6 0x2af41de851b0c4e314aab3d11d056209e4881936509be03340a981e30381559610792d3159629e415f862924822b3c2e991a90a5e2ac2ab1c53115615586160832f2485557e162822701aa18a446b92a701fd557627a89ff150e203453c4fbf8482090c70c4de39bc63efaaadc6b50e0d55662848474aaaf26744cd80329227244c4888032859f048c16755558bee1032a9bc2b52a6d554e3ba8356a47348e45a582b917b548e61619238a86f551ca1b4f498b42165483947c78b263d2205bc04122861f1c05b55518b46552c3114eb9865e3ae2aa7cadf065a2ffaaa6cb05051d546eaa684e52a35553661e84ed159d5466aa695191832139c55c551989ca5462aa6cab1181613b4608554b8aee15bc2f255498afa15d42f255478b0615d431155458b0215cc3115491843e5242aa1d1352205426e4488dc1213541d61bd816120ea550636b8318aa7f4814335553d844e2e3aa9dc361175d54e6a3e8756aa6f0c8473bc2271f7d069e0d38e77034a3a62684cb190a66304a640cc811a1154be1f3805e9a93154c085844c990354bc6a483eb1901352612a8d48aa6b017ca99c4c9275554c60cc847f029154be02f82571a9154b62d593b4aa57014c0675529831e04e2a93c7a90cd5549636a84d88d4f1adc353858aaa470df431f8786aa43083406581c6aa3f1a0c25786c4aa17064ca85551d8e4653e428b47ed8fda1d0a201c7230b16100c28b551b89e62b5aa8cc4f31565545e3408683159154560ca872706ad544e36a91a4887710ec37855118aea161c362550f8b4a1b12a7cc3a50b5253e2a86c0550775542e0c78032880b118491b935909b61dd436e81e32212162c2028518805700ac2c555098e36146294fc195253d1c8e38f87230b15541e9f283c2aa0b029c2065503a9fe1e1aa80c01d005e0562a10c019284153fe2de86d90b1553f6029809f019d53ee2fa85f70a2153e62fb858a91631a7c43788b0a9ef1e94a6654f580460562167c67d059d53ce3d1838ea9e317a41ff54ef8a660d8c66254ed8e72165c3074879841621e2a75c37b0dae1e1aa74c6c70efa0c0c11282b0a53b185c94e4b0581522c12878c5dd0bae162a11ed0f104794e8636e84de9e5f08ec18687869e4b167c9d04f1b9e5e3c6c2088f24a9cf03ac11d54e5847644b2a71c68b0d0e1e1aa70c6d90f0e1a2c27054df8b8208eaa6ec6810cfe1e1a007c6750246003c40b845ca9b705340a99216a4af037492b54d98c5e089c46b54d58da61b442c5547d8c3251f2a69c7a7067647baa67c6270cad4dae103936aa99b1b5438054cb8bc63362a64c20700fe0b049b5d36b01fd531e1639462a98b1e9c6be4bbf85862efaa54c5db2951530638d87170eea184c35986b122c60f3c8bb54ad8d66184aa54c5e122ed32f63cf8754901b174c3c980d522da203465e402b80561032a53c6a50c25521636a84de88e711cc28c53f1a7e25212494c9291abf357c12d824f1e6952962e38786a92f4e2c019921700d60ac27eac23f04a63f52a48c21d0565522e1038dba80c7131403184bea6f74dac07e4929a02224a47a64d2783ba07940658d2728ce054c9bd547f8a861d72a32ce25082e3882a2bc7770ed619aaa29c5d90bbe45daa28d3e9051550d63b587750e0150a635a875ca84717742eb917682974b4496c8861101d0516005805e800b052c00281449a9b1e640ff8d4ca8272284693854c834f068c0d38efaa6cf02a49eb936700652ec65848bb106c22f9a59cc35f1671489e1539226a81b1e643c78c00a7c3129c40353ada0523a9420a9034a61700e4a0652f7857e4bda8edc27d23b54c062d094d2a5df06fca6252a18c0e52b294bc6d927c1498638b9422a4771c9c98552378db24a5a907c62f254133ee01e8cfa98d7338c63551918e3e4c026adc7211ab5150638d8540a1371b8484d4dc18b963702691c5fb1a451a360b1868c9017046c4054fc986ea4bba6afcfc904823d6a494c2451f7d040e196832f1599016602c810325491e16809900908423a5a1c1d215184104260848d5f17b904261978333153d040e02c861f125252cc1c186c10206042c97884470ea61ab41c88289224e1e1408480850c420eec899cced1ae11e163bb877d09be44cc8b141098d820984880937313aa5232081d41307061ab41d185c328fe4bc41c186c10c3e016404280831252040c08480c301960a1c91b923b05d24eb4a2b43838eee1dbc3ac861f00b224a4a59808307221e143c1877d05d60bcc0959411020e042c08783e305120e0c46993c324c2464490781b503ea05ac26c868f22c549863c287830efa48dca1a84ad09b205ac13081f504f209dc0cb43838ede504c3bb87591252187ca5986212672181c1c8877d213650a493087770ede1d6428d86250cf251448c88db11b860e0c86654518c4a511c8668c4ca8531ddc3b7875912520bcca08861f2966188499c839124c24f0aa09c0590106533c153810b05114f0e80a8f4d20124ec624d8806a42b13d455b4d5f865a2ae25e4c49f0e6924a602c8d5f0c6e489c97987770efa187c8fb828b05261ad45e4809d03c6485244dd3b1113624a29d8c4f509d2247a9b9c4f528514c5ea63849b093a3c1a6afc0591abe4a960858292a4e72f6c5df835d163d49963748e0ea27b02941a68133032d357e8d8805907d644f418f877d296a) (ReplayFast.packedGroup 6 0x508271cc2930337027414541178336045c0a44aa3922e2a8a69bc61f051505b60b681151a6d202e243880a9c6f120c4034e358ea65172719c635289d38be07182b09bdb1b5426e4ddb82fe4c1265bc1ff0a46155a658c5312199323e43881d30a052f2635394cc969348cc00248678dc24822425c50728ed1fe613d8ed48ad3066405b4037806e10842b4904f1ec2095c80147f5aa86479a3f8ccb127551cd67e782431ec102be24380ae8ad300dc2109003006e10841f58e3104aa3d82286d12705191166255957e84e310341388b48873f17fc286840c84e32c1492c84088287028c21f8408825b08ec8e4806f223900de20d83e707d200dc82d95811c6900de1f483e7028600dc7848ddb04ba3b92092c1250fe100de1f483e7073e106c211885300aa00dc8338e3920ca165c009905f096204b41dd85712b0500de42983e7073e491c25b858d0ade15c413880370ad23dac5e490690082017426484850ce632dc3d788650786116421684f9080d00de1f4839f1bda004c7b6825d1c79004e26485b307361ba4242867310ce004c00683c7109a1ebc4258893112e1fd401b8698873f1cd41f483db1c6609747b1414382860e7c39ac3e707b641521cfc4230e6a050c1cf847f007e163c1f483db1c661fe47b34c8d8ce63c921cfc39f095256121cfc3db20a1050e39a847f028612a41cf8c8d191e0fa46f6cded1c6d323e08d88678ce616cc2cb84c90dd2117443388650f6222bc6474c8d8ad202bc1f38bc987d238ea2b4c3e720c10e7e39a8143095212d423f9063015e0fa471e41438e6a108c1cf9067095e32340a1905e873f108c64684230e6a11fc02e8f6902e2165c5e440af82e2046c1cf803f015d050e0b8811b073e11fc01f83db1ece02be02e84c91c5e15a42b183c7109e1f843e28015028602bc0404f67a0a612d482b4e2f82e2046c01f805d0992117482c886c991b0fa471c4bc997163d043ff80b50fbe00123fcc6e902e24eba39ac41b08461fe4646801b022600a41dd856f0b5a1cd40b88e2f1792417464890669c5f3da46488f648e6b323400d87f90776169c1ed811302e21cd42438e2e8e6b3d9c39a8f6a991b55ec64687f907ce0f6c7b390611ed605c408d87349ecf00fc0b8825d1ec63d9c02e84c92756046c42790598fc21f140a180b50101323682c8c8d0ff2106ca8350598ff2108c82c558587b6414a058c7f701621eb2ac1d5812afa09747b4558184ba3d92abdcc8d0ff2106c21184871c5e4164a83d57d1eca0f9c12e905aa0b33da41f3825d20c938be7b383e704ba4182646c7f90836108c2bf857107760064646849f090e41641f3840d1c5e41942839060a0b34164341905c9c5f15fc2068ded0d06141c8334ded84ba3d9a646c571077600642bf866d0ff2106c2118c8d07ce0f6c832905b20aa3244205840d00ba418421684f902361324a83845e991b1fe42b883bb003215fc336841b084609747b48f65081a0f6c27c8f63191a32447b34c8d8236117c9f295328ff3106c211957b07d237b471c83e707b638ec71985b30ff2557400d84231c72166c20d8e352afe38dc08d8ca31c5d1fe66f6859b1c7a486c37487fd0ff2224c3d88c8d0d4555ee1f48e391c6a55ecaae801b090e38dcabfc6832afb141c23d557b893e38f2938d27101f5283e29d928d2aee181c3f38a0f051555e619182bd116955de0be8361035d3bfe2938efea60b07fc29191ad260a140aabac2c3058a28e2ab9c1c519c60702ab8c5a30cca188a657c507195d55be0a294dca5bb154496e556b84d6001e3038006aacf1a2416f41d18ae2188a0c0c3f10e2a060466e8d6110ee074442f8436aacb131464884c2a75f19cc08d93aeaac7063c2348512aabb12d4a81c5ad077532fe14980ad07f1040608d8ca30aba32fa07dc0fb03a204029c6c37302ba1f5a9b9c499092e3c1a95ec26d18ca0924674525d83c60d5a0c1c79102fe149c0c151a581ae4e3288fc0d724ba19da88bc6db05ae0c726b0c557260a1412549c413222d246e19d956c922f245c56689198f4e0cec1c749179ac2299448b8acf0f46246c56595630f2a4b4c0f081dd2aca27fc0fd8377123224742ab88850fa2447c53c84e915262b1a88fcd6114ca55944ff81fb056e0354ab580fc9527187c31b9231223a09eca2985df2a05246e48b8acf0f463584532956513fe07ec3c985d3058a246c1c78393063e07742748ac72ac612346a68557157a18944418881223e200c42b822504ce55944ff8d6114ca0f242218ab107de02d44038426923755944ff85d30f2629e48b693732aba22ac3708169112221848d283bd0cee2af248bd56513fe35845329567122e29e415b92bc922f55944ff8d6114ca246c48b92bb0c5a2a4aab3cd6114ca14ccab289ff058a174cab3925eaadb1ea41c752bd81aa4af455853198e424c62ab5c0b515615596ab292f31595559652d8a792ad22b342e982b914b629e431491b1159e55946b08d4d14c955a61088bacaacf183455855659ac2299429d8ab09ac33584a698acca4bf497c9224d61841e4b4c565956513fe296c53c8629071a46ac3b580cb24822b3c3c585d3066a35845438a930d964e3c452916caacb083c9698acb24822b3c911838d0eda1dbcab29567066a2a1aab3c20909d22b1c17a8919123a559c06881e503d6536c07784df038a)) (q (ReplayFast.packedGroup 6 0xe8c1d392bb11da0dc447b888f0d961b2447483e511e923de1d283a70e1a1c4438a88ff11ee1e8c9ee85189e5f07648b94ebda9a6520447d4971841e4dc221bc13f12e210da733c7950f3227aa5c6c155097d269e1078b8c92e34b54ad14437827e00b400f80cf086d250e1d083a70d7612f246ec76b07251efe1b087be912f148c4f3485589d6240221bc2932b3a10dc42a4859874a0e9c6544855aa8a1ea431b92bb06fa161401385810af64b4cab681d903ba0784998912d0e523cba34ac71106c23c2221bc61f0899109e3d193dd239d0eae2998521128504fe09f86372b4504fe478959d134226742c2857307420e8c1d283a70412399c28d885913564a7c4c383ab027e26d43c787110aae22048bc8895084e10bc21b89b10c5624e429f89a30d8a1a5c39f8413216d18ae05a9576886f568c2f195a32b3a2684733851b11e2082409f89b50f1e155c440889510fe0e9c1d2885913564a7c4c380d7086e25c4ad283a7074a4a7c4c3837102be1eec271817d134614fc49c44378dae18aa213ce670a3623c4104813f136a1e3c2ab8881112a21fc1d383a510b226ac94f89872b464e3c3638427136210dc4d386cf12e2178c315c7a50c56181c918462b8e221cfc34992c0886f1b1c96d442787460e9c36586c912e20f944d3413f874e0e9442c89ab253e261c2a78e670a3623c44ce95a306fa1e84655871b0a7a24e43c389a3016a05f421389b10f2a454c09f890e884f1b5427189a6875721644d58e670a3623c4104959d1342267406b802d003e0e941d388550756109c21b878f0c5510de478959d13422674733851b01ae082442a83ab0852181c21388591356568c016801f074a0e9c2ab888122f210dc315c9b5195614f406789a309063b4221bc3a7074a4a7c4c3851b2aee24e429f881313461dac91885e3086b13bc4d843abab3a268447880d7133a0824733851b10aa21644d595a311ba0e841d283a7016a24e42a0853f102626d44d1870d0ed61e3c2ab887f1102216c44a8435086e16dc31583ab0c0e1084918902307d603dc72c43ab8c8a0e5c1d283a7084a1cfc1d5848f0d2e1a543f990db112e19942ea90d890b3399c28d88f1041256744d0899d2b46035c46e839709f20fc475e860710aa10a421280b30c3e26d42a2878f21be1c3c23f887f1102216c4388895086a10dc27f873f0b6e18ac339859d23f5215642a885910b62214a0084369d7b2674733851b11e20824ad18ebd2b5e155cacb887eab5f1e243ca92310bc626c2acbd59d134221c466e898704ee0a3a75ece670a3623c4104959d13422674ad180d7005a007c05680cf1d7a48c42f189b10f2a565c07c4e6791e20824ace89a1133a568c016801f074a56bc06795931356147c1f890332b623af491883eb2b2e399a75ec51f2b3a26843c4876b0aae513443f8ebd130d56c633295b0ab5f56744d083a1074a236c3328ced2b5e26ac28f83f12b63437412b8f9cab5f0e941d3929f2b264cc428889871272079438d925b136a09ac76255adab2626aaad5c2d305d556a6ace89a1074e32ac8c189ab130e147c0c055a789b6269aad2d595134d4e261b09388ab47567422655a1816a02faacec6412b39567e4c3870f253e26aaacec3a3074a03bc221559b83c6076c0e255998b0a00c417982f1066e0b7aacbc8f100fe243a473c2c1056a239aacac6d525b518d61d183a50c6a110aac9c18b2661564615e926aa54f2f2c95392d093ab13d4275959113aa1b544e8559189d64b6c4e850ef81de43baac7d0f5244556361699540ab170ce41c7439586721b5c18c81db072953de2f194f6ab13083c0e255878c1a4332ac2c3352ad937166968dc4ab070ccc1978aacab031d443a58786a8c351842a6557f8b524892abdc6b90e0d3dde7bb8b4b056e28c2aa1c1c103124ffaa83c2d30639534616993fe815706440554f6386be4e22592c51f0a6214a45924f098a6607fc9404ec19d823a1c0218f869d8301040248ec0848f3c241238f629ed314243944e959e763f5420a8e7b9cf608fc7b44e7b9d2a095c73d544f8ada188aa22c5f30bea1e1aa1ecf6d07254f562b693d4a75f006c04352c9879e1b8496453ab858a0b0c4fc53058d5a4fda980ca5505823002949c277051148ce1618a32a44b3b4c2c585f9223944161879104a4131dac34850698e9a1d4426250678dae4dfa832c79f0e11418e2f985f924dd1efe3c785330f7d2f3e35c85ae967312744034b01a87a2ce45808363179d2ce61ae8b38a0bb4cb4a17905ca0c30b0c1608a3e9ef73dec518505f829a0bc282ed1270559416e13d828aa0b328141608aa89f1f53449808f8f0b1e3e32352c6a50d62162a82bd057058a0b0c51b505794a60b045ff5053a0a6291a82ad32d224d414e1608beaa0a3119426147e58f461f9278ecf1d092e3c5a2e3c5c70daa0f62827cf19093e434a698cd31169e0ae45f54fe99fd20adc15a8a329fd32d3c1608a1a9fc351142a44f3b9fc23cec1258f8c9fc3095c11f8fe09fab3f5412b823f1fd13f567cf824b1e793f3e2ce92248ff315fc3fc4f6984963a327b3c3a3079e4a4a465c8cb1ed23d9a7bdc2c517b53dde16082b514313db60ee82b09ed30adc15a8a349ecf287c1608b5488e30e8c1e7816309ba11c42c54f639e123cdc1258f769e13095c7ea4ee59eee1ba47bd4e3d818a) (q (ReplayFast.packedGroup 6 0x1b3e1d283a72a1110d647882090d9e146c21a8437136a1e8409f89550c3e204c4d58ce524a6216c4c3887f0e3a155c3ab87950d6a26c2409c437136a187c09f802d0b020e941d388228d9f10d421b89b50c3e057a21ac437136a23c4016801f019e187c21a89a30a861386360875c886b10d421b89b50c3e04fc4aa83a1074e50a435a81bf056e40fa21bc4e1086e24e428d85212b59138627086070f1e10dc49c813f12aa1b3c40984e10c0e1cac09f802d0b020e941d38545253e0a141454823a53e4a1a409c4e1086e24e409f8955102614fc4ce89ab0c1a26bc44b88f1089226849348822912f138421b89391026267430689af0a7e26ac3c7813f12aa0824467855690271384303878f086e24e409f89550d9f564c0af89ab015a204c47882090e26155c4d7887f10b6225c4ce44e1933a1b3c4d78437127204fc4aa84e12b2626ac41188cf90fe216c44bcce50d2f11144d044e18e561a5c27c8545133a1b3c4d784371272208c0aa84e0904714bc3c788230aad1386297878f09c20e841d38881112a4c8c39f4697933a14bc3c78437127213841d283a713564a7c29f89a3112e155c44088950e7e1a4c34b89b1119e06fcacc48cf827e00b49ff48978d9e26bc411c209089623c2367c72b0c8a551414986cf0a3618ac409c437019624e2367c645086e24e439595931356148431595450196057a315c13f12aa18a432288f121e6082486644e1874a0e9c388959e886f1cac21b9545088a18aa21bc4e10c5610dc22489ae8c5707fc3c7899d0a7604fc4aa83a5074e26842ab887f1102216c8bc889519ca4b644d5929f130e55dc20d938889c307fc3c7899d0a760664395802d0742007c1d283a711e2033c46d85570a92220494f91790c56261a21bc99d027e255497b844711e104fe09f84e10d9e296c49c89b5086e26bc4118813130e1c444ce860d1e11204e41186cf027e138452d89b5086e26bcace89a1127200c4013802d003e0e941d3929f102626aa411c437027e13843678a5b136a24e42b98361130e4a44a4194929027233caab43ab8756225c4a646cf827e296c36789ab10b214f4409875309c204fc0718031004e15ec00f8059056208ec0ac87b68d9f204c367861f135d1b3eace89a1133a138449c8523027e189c3cc81810d9e261a409c031004e00b400f95572b3a268427089390a6204fc367898702fa07fc22589af0c4e1e648d6888122f206044d588590a7a268c0ff8293015a4c2448746cf80b24a42270c13f01c656741d28a5b1342032c95a898709c215044d586cf02be267428d8cdd10e221fc22589af121e08148d646cfab3a04fc52d89a109c2187c4d78627133a1e64ad444e1886e551409f8a5b09c226ac4da8437135e1e34ace89a10c4e038c95a89870196057c28d81811339138609f8a5b086e0834065864301c60df41d0857b074a0e9c2a78813031607d43bb899d2a8a0fac1588d9d237e236475a4437889604fa0afc3a1074a236c4ce413f827e10dc0af84e10d9e4b5448083a1074613d48f189490bc60fb2367c2f510461b3cace88e911e624f44a689470f1a478c47c48f38d9e146ca69820105ea009c2bd92231cce1dbc11d82b101a2155c44287d109fa13d44f544fd840213f2474c6cf0a36567448094d3122a249c4958627058a23ca411c8e92482208c48048e98f46009c2bd839303ba5392411c6cf0a3656743d18823072513860af813f086e1b3c28d88e911ee1e8c270959d066a5614411917291ef0e8c1d388f707ca0cd48f1958511fe251c4ec94d309da27aa47fd59d11fe24f44e594d309da273247fc8ff11f3080403f88f892371f44442855691ff1e243c691ef129923e616280d701fe1f4c45586270cb2173ca4e48238402083c49e894701ae01fc3cc88230aad23de100959d126625d44c1820f29a625fc3c5807f11ee4b4c4be48f781ae189c16285d324a923a6474890691e7174c8d448e982be24044b8813e8b130c3411d44e1a48224ca0afc13f086e1b3c28d858902be13841d183a711d2260c1f284eb13bd23a647988e889fb01fc27e48f386c21c440fd8f09267e23b67628607110209ac8bc828f015a55da474d2bb03f656744c5896d01ae56144c99325267d208e162924889c3057c95d86cf03f6146cace80270af60e941d382f506e6057427088231316035c99f887f0f7605e40bf898f0a321dac3bb839304763db2411c51b2b3a208c412c4f509d62734aca89ca904705f40ae837303f6035c3dd81d70fce208cabb92af015a517a270c1fb139e266406b817d271a222c92284f513da246c4f7415f8d9e56740af80d71229057e95d86cf03f6146c0af892d120e242c388836102fa561419a838f124e1db493b924482bf4aec0af817d1215057e0af888b267e24b20afc37305ea4aec0fd8585004e15cc2c0857b07460e9c41287d702b6057c11d892d1216247c95784e104d61df415648e3a21649122c4c13f0f4653cc1c981dd2b4644b419a85888d9f009c2bd83a3074e3af447186cf11f223a447f94f325a60774896823b07ca0ce447a84e911f523a695d88ed1d8a09ac92d81dd25a51b3e75e88e303fe5674479851b0c4e1e642ab915f21b223ec3d383a3074e4aec476837111ee223c363958b072623a40ed86cf09c223d286cc7990a363af447181ff2b3a23cc2ab915f0c4e) (ReplayFast.packedGroup 6 0x24543ca854307e224b438781cd103a223c3178905027e0c94a7441ad859213d41d192db0efa0e941d384db03d6110c0f187750a32565428d894913c62734494887f10e233741ab899481cb06b418084d1127e049428d83a3074a1b942b3815f0bda277c29e89d713760bb43ce89cb080223d40728059088517b6164836307420e9c35d84c305d604ec18f88f725fa3eaa2b3c4d1127e1b941bf85ed13be517c2b345ed8a3614f44eb82ed1271159e395893f074a0e9c762898d253e1522268c4cb060316142b985810af610c2092c5850ae616042bd8301024a134449f8565086310c44ee4565899606b22adc031004e00b400f84eb1225134627184eb123a13a4275892b024a132c42a44cd80fe557a265c1550d7647e2245c4eb1239117e31490cc886b0e8c1d283a721b6132486b4125824a13a409283010b0a15cc2c0857b086313d448f44018a7a275c0bf851b016a454c09d86c123f10496180812507ff06b41fdc4e3077f275448e41ad8b0a15cc2c0857b13a213c448f41258602146c1d283a7099a04944eb81ff253e14f44c689df0e220d243c783612652208409d88c723f21a4c3a14125899a11fc092819d87420e9c0ce84c91d12201c761419d87420e8c75f88071d09049623f83a107460e941d381ad024a067440383afa1721324857419d87460e941d38f9309923e6a092c1a108fe0e841d181250992067425c8eed100e3c420cec4c908fe0e841d1819d1f0a23a485b419d81220e8c0218415075e20f442483ff0ab615948da93f91f31049623f83a107460e9c21a84b9024a3e5440390b0824b02440d0819d03fe0e9c26784d1024a1e3c1df8043082a201c1d78fa7107a46d442492b0877f02441d083a71f12361c86480410e5e229c79287f70aca21242458400824b0e841d381251f124324020859f2452229a092c091072e0e9c0218415075e20f4421884911260ffc1fd855b0aca159c1df84310d321eb46da8124886b06841d083a71e2a201c77741ad83fe11fc28d83a3074e10d4048885d008610541d7883d10862124432889307fe53c42ad85650bda17bc0d692810d32428c4e286b3139106b60ff847f0a361324265845f1af6046c09081ad1e1a1f9c25c888d212e1e3c34c485d87420e8c1d390870992420a266c85d0602146c0ff893d099a27744e5959d12b621cc1b1835d13be2634359879f0e3a47dc3ab89d90c0e236631482bd219921ceace895b10e623d4224959113b121ceace895b057649aa266c30110ba24f427588fb099a245431ad59d12091336275851b052a133446c8873122a18d407288de8c6b0dfc1d183a50c6a110c3be937f063e1bb422390f291b31e740ff817f0a362bec27c8199027634448fc44cd81aa1e741b781ff02fe11fc26687bb10fe32da266c3a107460e9c26684d111b123ee3ce81ff0a362734223959d11f625944e280b5260d24f628d813f127213ac0188027005a007c4828915088e237c22289131266249a49cc13f12b6272c22388f5088a26ec4ec8933816a1c4a47fc9d925e623d2439c3631259217627c81990602146c1768548886b0e8c1d283a72122132484c42ed82fe07fc17684338b0a00c40138573005a16042bd801f123e244c1f88435120a04fc3ce85571ac221fc3b2885b10e210cc2648500886b0fc41ba8ce50c5e037442e8c3f10e6133428042ed83fe05fc1d083a709d627744dd86b3098604ec176813f02be256c19d8ce501ba419c431938d12ed0bb61f881ff02fe1e742ab915310fe0bb405a885b131a23d496c80592522256a180c51b07460e941d383e525b6136caca86c70eda1dd43be815b03c6076c0f58519088621644838301103a23fc4f189cd126625244e283f1086924ceaca83a3074e136c0f583a525b61df422189cd03c61dd428c89e30d8e056c4838301103a2184416851b138a339466e8965289a2652494c4f1040a27542a190df13dd23fe1d183a709b6076c0f184f509de247447f9355120123fe28d819911fd243e4e78ce513cd241e1d183a72b2a0f9448384f512fd216618f8858886b457c416843491ff13d41d183a709b6056caca83e5120e24ac48081ff0f2a155c441881b0652317247cc243047e385a47bc3a5074e4834479898d253e275a479c1fd02fe06b2478c4eb124523a60208c8c91b342c41d183a7100e3e52467c1e90f0d0c5e36b8316912f06241a94859a2e62f42411c05924dd204e3d3838e8f7b0b4c18b83150eea4972367c7750ed61c1234bc79f277918ae3ba8756848f091c49444378a3e494a0afc15f0062009c016801f088e555c31589ab086e26d436781e310b214f44d183a3074e138cad3462b9342057c21b89b5027e255428f83f119ca494c42e885b130e21cc43f843512724b8c135814b0896258221ad16f0ec232da0afc437136a18ac42c89ab02be02b409f8435135e25544788031004e00b400f87130a3e555a315c15f015a10d44d788f1027e255428d871282bf10d44d788f1027e25540af851b0e2623c421b89b5074e1a5c4d58cab0c551a5e478869709f204fc4aa8435135e23c428d924510fe46048d9826b086e26d44ce85470f7a4b8c4c34697886e26d42a1862b933a02d449c415f886a26bc21b89b507420e9c42c815f1356181c315851d282e268c25e86b3136110d60188027005a007caab84350d2d)))) (q (q (ReplayFast.packedGroup 6 0x21dc47282070f3a155c44088950516181c30f8f6312cd0196032892f0e820884178890302aa13c44ac406580ca1f9c4a8874110ba254c4af879b044207f40be835d05e20bac09d831f070e20dc3f581a880cb259c42e895300ca24bc1b181fd0e82088429a8fa1106e1fac178813b0fda25441ad895d0a4e23ca3f6c85d12a60d8c0fe817d035306a405692f08a6b21744a98221043a0c7c48183310646210c4b140658e820884032896711be2544388885d12a60d7c3a0895f0f36088442f82f102aa240c4ac8203118a20c444a87450a6a255a3a0c85d12a622644b3874106c60d7c49788df12a11d064af889912ce1a4c42e89530f36087c3f6892f11be254442f87110e82234441c88e7118a081c47280cb0511239e42e89530442087418f82e902aa240ca88832310870c5c4a747ed92be22644b3869310ba254c3cd81fd108625740bf85270e1e1fb2421c85d12a607f44af889912ce1a4c3cd835b12a205f438888430fdb1fb4056943691bf088410f889691bb14c493548998d6a1b044b1895909e6240a43bc0cb25e121ce10f8d3690bb2174497890329a613d44b1485f8c1a255a42ec19910b3087c424946b0511215610e8fc09093087c8d892f32a8e0a2a421c53b12ad20961a981d911ba0d5240ecfdd1f06090c72b435b832a0d6a3f3c221043e481a3ddc79d05824daa3d9c1f90a6605cc99447438eea1db479783568e5f41546aa4699802a1acc3ba94a90c25190e1058627086118d60df85ef813e4a522f6c65f0cce53722c2c4871ead16062d085931eb515ee9b98f008ae71b4c2e645678f22456c1c24565893612148614481892e125424090c8834f069c909435b8442087c393835a8ab707fc29880b501f11346a3592f089971464289871b0a9904060d0810089173a7c8118421206d10d682982c5246510ce8308f7a88631e6c8f24401a75641621ffc5a30c450fee1048d1c87f34a3c0f28a1687cb14a437643bf8f4a4f421d7cfbf1bc50eae3bb8758874f1b5c18d43a58e3a47da1d1d06f1d610e868218a9320650e5e3ba87588603432c763841921790bb644c909d211a104485341b18c52446a0cec2bd064a490a0afc0591c5d049643293a681b30834065864280630b4c174402d86c2482a00fd47b110100561d083a3074a0e9c00a801f07ca4b6c26d95950eda1dd40ed8511005a0efc25e84bf00621b0417383ab10b241c44038f7480630e9c00a83a1005a2e341df402d81b2007a013c2c30dd9007e00a83ff003e250c018401f802a0ffc2c285730b0215ec48f84f51286277200ac01f004e049400a84eb00620674223802d036255a40af41b1804e049427589270a36082c8d6888122f2005405683a5074e032c42a83f912164a7c478817f0865067649380ad0a36237c38986350899007e0138125003e00c627484eb125500b64128914803f009c09283fb002a00b41d0801f0746178c1f6810b0996033a013c3a3074e136c0ed83e525b61db4aca8015033a1df41d281eb0eea078c28c803110b20e8c1d2844301961134969815f01960e8c1d28443004e0e842bd81b104760cf415888e7039b40248058413202506c60af81bf0a36181c143861f269a496c2a291f90d26082c3ce855710fe220442d8895072e243c4b4419da5b61dd41d283a70746136c0f185190eda00542a48547033a47141439418833b56540168015003e033c2258e6725b61db48d5944702be0e8c1d384db03b60f9442c80ad0a36067441b838723d6155c27a88811202242c8bc83f8833b457c2ab4125824a057c0d887a3033a0054016801f2356033a0d8c19d024a057c00a80ad036203cc47f89df0f1e24fc0ff851b074a0e9c4dd85490c1a4a7c946898c83630674a398014833b00540de81bf024a057c2c285730b0215ec1ff91f908620e841d187a722e61bf41f6810b23c504961808565024a277c49f83010dca005428d802d003e0ffc29e80cf13ae111c17689ca824b24fc18085810af615cc2c2891f0406005405683a1074e0d8c1ff86bb098604ec0d840db8ba6446a00ac01509c6049406d85730b020734311819d075e21520cec125002a036c2b98581039a188c27584e909c6131c28d83fb0a7a100446f80b503391006223891505da248a0e6c1cd08960e8c1d091e307d90ebe2a1848a872f1cfc388870f131d073600a81250cca036a0d6c79b057a196209fc1ff024504962ad801481b70e841d183a7024a036c09f841b035a3b0a092c3a3074e049421a84151dae132476741ad89923afa09fc3a107460e941d383ae81b7108420980da824b0e841d183a7218e132485a40e58b2a067a06dc3a3074a0e9c76684c91da100560729595002a00c60188027005a007c06d89128247189c6a840db89ea271206cd5950399005609280e5035a06641d192db0efa0e941d384db03d6110c0f187750a32241c1b9815b2b2a146c1cb83a10a8e11fc20081f909ea278c4e683f11d82005443b887110be21fc96c855712ca1e7409f401582fe086c8b785010eca048c9d38c3f10da036406d80148803086c1cb83a1074a24ac49189150f2a07fc0bf83f1196e3b0443f88710f76140406c80db02461ecc9d341adab2a06b40e6c4f109de24aa0d6c3a325b61df41d283a709b607ac22181e30eea1464483837302b61b1caca851b035a240448e892b1246) (ReplayFast.packedGroup 6 0x45aa42ac01522ed212600a9106906300548844033802a00ca2c5c0150b1520b6345850908f920662c385750b0615f444d48158cea3c92404c41b08423f7a3e3c1e7119d0d162b883448533081c14c4565892e15923ddc7911ec506b631481ac8ec709b4ab74745847e3efa342c2b729b117c603d8a688bd70cdcac645678d16556229cc921257914d602088a68a4f16843e34525840e531a239c18f08e5141636894a689a31e74a064449802a0a54032921687f707fc57d40f9841203e21a2c5790d090d0e15c8fc8868307e429c42fb830a519a17cc0ed28d10aae92c82aa85ef1dd418e429b875e3cd47a6824d1bd500be24e8b48800f001c43b802e804b081c3e687d1230220d446b87630531001e003887300490a6615d838a804b00bc0039241004906a63cc83fa804b06a4012821d003a021c23541a9805e08840038065052a173caa486b505e20bac0aa831f066e232c2828299035223bc428896e853324944e941a980ca087c31488190ca5060e0ed831c805f216429281a9030600bc1ae82fa805f088410f8007240e060c3ce85f10a4a00bc224806506ea087449a894506820d0c31482bd05163ef430392e505ee22d2017c21f000e34dc01788590353087c14586070a4d00be0178535126100be110821f000e481c0c1835d005d060e10f80070a6a060c49888591a6e25bc032897b057a23744b941838442087c0039207030624d40d48859130906a6110821f000e481c032852513220af446e89888307088410e81a91f9a11241a2821f03060a2c2f880070c3e13449788849015a24dc2b389ad035e45ec8d641838352060c42a41a9889217c40d4806505320a6c0038375043e0d1417c8d370bd517c6105820903fe24dc42488e08bd71e743ca8799135a22644f44567926e14c44cd452780ca24dc4d6899b03fe18a415c8cb08a4b21cc0034449800e11248d884d08893001c0328295043e0a2c303861f089224dc4d6899b03fe4a0c3148cb08893001c10f828b0c3e181c97880ad0892019410e852504160d744a281830c523d147d982411169149600380650aea087c00e8ff5057a25144df93490a6227847fd87530a7a3ff44e983bb09363fe2224c221043e001c90389350442087c0039207130a0bee0ff8221043e001c90380650516181c30f8989132214c446c41a980ca088410e821f1fee400414b8fcc800f0bec0328025043e007400381a9130a4bc42248997019623bc15b85250a4e0d047a28243010e3842293c221004a00747a5808711f11496110821d043e3ecc1a08fbc8893087422485251e72095412b8e0707d63f6a292c065043e0a5c11f8f468893087c1458583043a11220d4c00705f601942c1821d043e0ad40d492f10516032c4cb8449aae219e20d4c00700ca0ad410f828b0a4a06a4224806511fa035415a821d0cca48bc6af87ba8a4b08747e08f4f0cf2090c1f58e1a8a0b082c102890c889301943c8835f11d603543a08908870b105c72e435b8cca11aa0cfc209268e155a0c1c2b500c900be29a896a805704ec9be400785f60194110821f06b60d541a988d10e1a05e40c48007136626044f2894b056a0c84015802f0a0a14944e3402f90f620e4921402b800e23444c0833f00ca089c17d89b3056a088410e821f2a6e00bc7e040078442087c1a9818911a20cfc17d8065043a001c0c18227070a24dc15a92f1005654dc017cf351f663ef48dd85f1012e09d440491191dea20543fb82e708923f2a015c01500ca0ad41ad82270b0e15d42c1821d0afa149c015835b067e161c110802f043a087c7f58f3d1f723f4439e87390b3617ac7f38fed033e50fc7f24527a79e3f12224d115114d0e1603282fb0442087c1a98189000e23440c1822706b60d8c4d4852711ca0a241ad89a900ca08741c293cf0a923f9c7e382b7057223bc4d6844913360fc44cf438586b60cfc1108575043a087c7a18fd31f763fc41c28feb0be2025c8dd827522323bdc3fb9247023e3f8a1c2c0150b0e15d42c1857d0055067e33e8d19033d060e4b783631261001e17d8065000e089c1c240078442087c1a9818906aa1c34468835b00ca25bc4bc8931056a07f42938183000e4ab21c2c2fb067e0d6c110821f06aa1c341a98189043a3ed40bc80650aea239c49b8941056a1e441908385106e20bc418882d2302225492b85211fb2159c3a2927b0d261ee420982f1248e3f5a473c21d043e08841a9818906b6239c2a48fd891cf0d6c29d85271379239610f881885f7212417d48d18442087410f835506a61dd48a3434783b645ca17dc8d105f615d42be83471132179246fc20f25d52346012801d010d23161218e1a85f71ea491184d080cb019410e821f1aaa0bea44cd4d304420cec17482eb0d76540229ac587044215d42c1821d0afa219c29a8337113514d6110821d10ce161c2ba85830afa0c5c44d4347843a11aa17dc0650a6a226422642f9868e0be417d91d29133087410f919490bf035c9b5485d8a6649aa421c20b21991fb619785d308611d0619694c88a6b03bc32094908353551c10f828a80cb21744a9821f035224bc0fe806512ce1e441b182890a6a02b44ae895706b6283c4a8406590e6019229ac21f05160a2430380ad1dfd06a60d4851b00ca255c297851f12ce25743d0861f0e361d6a0d4c8df12a2019442e8953043e)) (q (ReplayFast.packedGroup 6 0x13ee0d18c8108ae13ec6c98ce10906336c6dc44fb88ae068c640849b090a333466d8d88897709542a8854f1aa625f433a86730975024e0498c7719e613ec4c389891acd0fde0d18c810ee215443bf80bd09520fda4c4c25d2a5d261e0d18c810b424aa46b780bd279235dc7e78d56812733240d18c8119b635bc67987710aa21dfc04980750e120f9c71b8d668127068c6408cdb1ade33cc2a784b9096e35dc6b3867301261cac0aa8548930b154403a4983991631fc2478c78930347fc18e497f98f246d4645497d9a7a46d46a9497b8aa2153c6398d3b18fd25e612a8d3c92ef322c4bac2431985048602183b2823b315c33981a3185a25bc02e8ec908ba0f0c04086e7023a048406b820923e6155a304c60907c233f24b9ca0109d2281a141c28306b125be68284c9185925b64b68047007a318a4b6cccd007231e24b5cd051aea32e2497c4c90c124f949d3489d8ee224ba3e2c255198118460238b488c1313248a6458380823c922a5c6730cea34149e48cee897712ec699451d8232358a27dc17102e631da128c2250a96094463344518006329a1fbc70500e9036e364879301b5068e0d1851b03c207a49af934b07ed068e22881a2897734ec6a243fd97b214845ef41a38346153c1fe4455a31e2acc2788c0a88a3068c28d87790ee215443ac86b51ae10ff61fe852b0a3a307a1fecc130a423032045c08b15690fde0d1854f07e70a5c591852116390a5e2918533183d070e0e1852d2835070e58e851d1631068e2a984510346070c1f982971b0a11341f083eb01e6365463e805d007a12541fb8cd302e202043e28847179a34021fbc1a307e60a5c0e184bb1b56114428d87790ee20fdc3048d0d0afe1d641ff43f787e6068c228855303860f846ca83eb089a07cc6d184c9288611521f9c1c307d6104414b8c791a7a095467c429787ce070e0d185830822070c05dc0bb00bd070e0e1805f07b60ff20e1c1c30346160c20c878303e615442a7889d07d2318463883f3028a4b841128c7f056213ec264828716f20a5c63643f3873a017c1ef87710efe153c2a98c8b0e021644374861118fe331c9e4822918e6086c33a93d9115e1fcc1f983f7186118462a8854f0c21227602f889d04a2051244ec1c30346160c02f87710efe25ac11489550e0222742a8854f1a2a3414374861189f6184244ec07b113925ae228805f0ee215443bf854f02e21c0462685d327c5070e0d18583082e017c22881c31a9232241318d4e8347153c2a98d030346101a2c1cd4112da017a228c58308a225ac02f85530a9e101c2b0496d84ae34024b5c5830aa6153c228840707ce12ec3328daa8b07160c20884170f061dc46c783e70cd5160e332805f0822160c1f480ba8b07199402f8583136e089423545838cca0ef41f6805f0c3e25b44b5858292db4b8466393c905e1160e63f825d1a0911462bb857f0b0623bc228496b8aa2153c27d84c90a5e312a4b4c6730cea36249e48d5888a31dc40d18451097636ac2088d8e8977107420b8d8488a315bc2c1857f07ce241a0e1c1c3196610646d541c38846105c65241a38aee153c2a98adb230e10244b48021281246840d181c30846328465a8ca70b2e0f9c009805e838725a428d8cb307ce000c09d84c0834725a428d81e103d212ec0e1896b19be36cc6598d9f0992068c228496b8a3607a40f081c30846328465384c908a925a64b48d8f0846327a4b4c41d083e32ca4b3c52f0dd9259667a8a5d06be297a3a1c8cf12290d1e19a8743284a0c643b5834692c723fca5a496180964c324afc52f10f11ae635c86a90b1525764ae8a7909ea2dd24aec4ef09e229fa4adcdc1112125662f1895792ae2b0c2748abe92af13ac9b140938b42012424780928be717cc00388e48be717cc32e89571f961d4c1ff49578cda3cd4a088fc30b4201242f9865d07fe1cac8a187fd1126126c3504955896232624a9ccf705bd251641a88a30f1a18a44a2865892a3108c815494f8a5e49aa4a6c78d0c1a4cea4a5c20901f925263cc8658926714c4499494788c2136a4a2c2bf0c52082406a8837105e1f4c8c092b6928718a42184075a93e440461d407180ea01c24a0c5e10bb6162a49fc79924e924f60ca872726b924e60ca8727270211e41ab49378a5e46b217bd38305a6212417b49358dae1a5a498c0ed006524be0f08392925b247413f87330b1524ae06680c510610036104924a8003000400681468afb15f42e085bf00f200ca494c71b0ead0a8e31782a2924f14bcac349258b8208742d286f9225e5374300858a9247170ca524015802a4d9a490c0152449247e00a957e8d4b0054352491d802a51f248ac0152665244e00a948c8ff300543fc490f802a2f22353c0150d4d243600a951c92170054a9c4403802a100a391c0150e45101600a840492130054a7f4907802a54fa482c0152a15240e00a9496818f00540634901802a349a47fc015295123f600a94c091f70054a1148f9802a535247bc01529b523d600a92a291e70054a2948f1802a43c2477c015253923ae00a94b891d300549934639802a18e2473c0151589239600a8a8a91c300549c348d9802a347a468c01526d9233e00a8ed29193005498848a7802a4a6a30ac0150c29226e00a9204913300548be487b802a3b523afc0150ebd21de00a88c890e700548d14859802a) (q (ReplayFast.packedGroup 6 0x15443bf8d05001e06fc0898701098601d2007c0bb034632042a7822b0a8d000e04680090992068c640800f0452000c66d8ca6801f02ec046800909920a0c089805f023a3454374800e823b201c05d411380be068c64080bd028a0914682409381760ea422b80470b260f7c00581a31902153c6a485490c8a06642ea84ed16910236049805f136e02341f1800a811b091467e4009822607bc049805f0ac2154c2a780bb0aa2023404981a3080e15dc2048021003235c417f8d03081e017c880811303de002c3c181f3010e112c88e8c4d04721e6431385d3001231245be824b0302052c6a78805192d023600587710efe02341f58708811b0c7c0d18551067604740468be90dda0b0c1608c3908962912089c1a30ee215443bf855302262afc2788c270d761c141df831f067630ac0138be283df15440f782511ae10f761b18878850702ec1d481a3190213ec2418457017a1142128c1ef0aa20474605808d81760ea40d18c810ee21dfc27d848308ae02f466a82e71afe1c240468d6e823b002c3b8877f0d7604720f7c0bb0aa2153c20983f103de312456885510a9e068c3b8877f09e2081461b86bb0e020efc2e78123188d07be2a8854f03c313d456840bb83c202ea0f4c6e90b2213240098c1883c30fa40054125a4360104888411d87d61c0205dc00b07d602ea089c5510aa6255a049c3eb001502363b881e10dfa45cc3bc855103d202342788aa505ca1ad41ab8ad706be2a52046c77103c245cc0f785510efe2fa456382e506460c645d1400b8126002c0898c788017024c005831f034632043b885510efe0ea40468c8b0e0a1bac03a811d19b60492046c08d0092024c005824119ae068c64080bd18fe120c5e6883d108e21943f080b90ab231cc1728c628227068c6408c1d0126002c18f87710aa21dfc6458705022601d208ec093191631fc4c186730505024e0058259011b002c18f81a3190215443bf854f011a32e404984b900ea1a5c2a24093811a32e4633800b063e068c64087710aa21dfc3828d1500ea44042a586eb096e39bc67c408d98ce068c640813b011a024c05e93c909763452049cc67001605d4046845719f200e409d8d0512d6046c954824d0fb215744b782d0811b319c01c800b02ea0c7c0d18c810aa20fdc68284870ab21f643ed87af10ca1f04437824d023a25bc68a84b5158d003e2a594b08017024c0058251191602344c286fd001d09460468c670aa20944631849f008a527c1ee86750ce625ea1eecf2518cd0946633859f0d2602340d18c8119b631fc339848504a21a7c45c88010506319c0d18c8118d65044630921b19110a0e6338c79009225fa128c551293d0236633847f011a044c4038c78824b319c23f8693022631e40248c630986113c4bd86751f9e13d44bf411398ce167c23f81a3190212dc2548c6318fe0114339811b022611742648c7b19ae0f74128805e822711fc0d18c810a9e21b443287e1115e44e441d94be811b11fc0d18c81191612d463c880718cd003e02f82510289002e049800b130a11fc049800f0346320409282830016068c6408551011a2b540b884a0811b068c640851d12da044c68a8cb919f202f417181710119044e3e281128a3b068c3048c80824b024c00781a31902049428e8609895212d46dc8d15099225d228ec093001e0494276886b034632044b681131a2a32e467c80bd05c602360468d0512de25ac5cb87d90b261ebc304805e8227068c640851d017a090c403811290d7068c6408cdb05ce36e468a84c912ed0a0e17384b70505128665c8ce1096a201c66641258346320427a8125096e12a425a8db91a2a338408d803b028e1f641ed83e70f5e54d46d0412583463204250896d10d6345405e82e31a0a25ac67781250fb121ae0d18c810ef21dc42a881e103d2147405e86c105c62b5c1ab8a9510d60d7c1c98aa490d735e46bf8ccb0b424aa228ecd9319c2130c2d08b9727921472250c2e7050734544038d928227362426484a0801f024c43582e10276044c00581a3190215448808075096e003c4c38cef19f200f467d91b5107a219427493a6801f21ac00582e10506095444e855122020cf42a885530efe07bc18e91e705ea34cc69f800f1a8921ae089828300161544880869300ea130c4c48cb91a0a00e40b8811b12d61f643ef8865116e117443584c912d1003e264800e92d333f41ee805e897725a46774283834632042a8800b19b601d42548283097625a665c8cf902e23f3a25dc00b0506068c6408cdb0aa201d425484bb0f8b05c43e244bb8f8a3f3c4bc4283a79233bc12a8d32842f15c42f241138016068c64085510a9e1574336854b0cea19cc25d8217220201d40b88243050611f42548113172e25a2141cd5d1a4a0c143b881e107260cf2005c7790ee207a43bf833700161a4c4be87010cda152c33a86730bb6090c4c58d5d1a4a08843f78a3d1282008c14182de931715442a793c908fa535c68d42178aa2153c10b44bb8346320466d82e11ab9002e4c586e500161bf468a83e70975002e3b8877f00be1c04128800a9317068c640898b1a2a02f437e82e71a0a121c114498b8ee21dfc4c582e70e020f9c27d498b9316262422b498b84521bf4670497d8dca1dc43bf86930e020f9c4be4987834632046828cdb197125f634984fb1cde33e425dc03b0975) (ReplayFast.packedGroup 6 0x325e1028a9e992b001c47d86fd23ed32366468dcf0826374a646c421082a39aa645c0a5050932263468e251f8e090c7ac452da6a614b2640c4bf026a018a63fc6af11dd31de3d28c768a5b14b46844c7d86ba29ba296c52b0a5a2c8a63dc2551f5131e6297853116292406480944298ef256c335401f8f1e007c2ab46d38f4a256c380866b0da21b4c4774c7589e22f52639c52f0a522fba30dc6d72995185630d87a10c2a215496e4c71821e041c05d49c7938e02f2637c8f9295931b61d78f4d1bde092479b48c58f421d6a3a2cf4f118a3f021d7c3af0e8a09541298e0498d723e450b87470179319e69a823f19e13196053840898c7177c2c5468d8d1a382c11f8dfa8f8f062c3e34c6184ae201c8394c5d9b06402262bc71b0179312e3bb875a941f05340a980328f8f079c3e38189141d27567c082591ca9256e318863313a90936136895b049a0904632495b84da31d41218cf08c97192c4ad4c49844a08dc0fac26d03e9256e9cc889a90cf256c4334c47920a144a61fcf7f1ca609748524c3b85e2307e23c8f2a8deb1bd460f4c3986f6212401980bb02660c7261bc033193a11ca618c9052a0930b6178922d05bd2e661938b989857392483f825d1ee9309e77a8fc329623f2a60fc5510d7125b6089815884a309444b64b25844e495a0e1cb250385307604993749833114436244a189424e842c54c118dba1732562c1631589303689b8e1c8f830b543e04c0b800e1a943ab4be3822604d42614bd1992a30425e6c84906792f264488d70974715b42bc86c4971b0ccc1968b1296fb0f440194b799a5e106c87e435181760d4405e4b498a621bb259acf4f203e097470d46e38b7a1b8a537c96514dd2c3e1f882ea95f71a946b54adb808e3b8a0bac6ed17a905ce0b981751bb12b564d1831895a307ac89582b0958f268c18e46058c0a162a562c46509b51a3612a82491e7d11c664384710d19119e233854895871c943908940957f0fdc8b84ab58b3a16849508fb0952b26a47984a8b813e110a534c45108ae130a533c77d0ede1c124e4c5bf274104761bc80bd023a272252ec1510065205e40b93a6942f23e438040c78a662c3a060c0c1018d283e2a8872893df1e8433543bf91f20efa4f6c6310d4e503a4c9c021132527ae22b91ca83e3077c0f8811093d31e0c11a49e793c611740cb49e5861202f211ec1f50479278e0868105017527864d180bc93bf0df4156911d00de27324eec06f047525e6010897893b34cb4226402f808e00ba4ebc63f0c76275635c8d6a93a71e7c20749d1852a01941be80bd0562268c2e4823a939f18dc14a806506fa1e9447c80bc939b07d411d49cb84260cf418580ba93931c842c54979802e25e24e3d2dd0dba162a4e2caad09d62fda4dfc05f137b2a8c2758be880bf13c402f49bb87da11148f349b7840a27e24dac52b250126ce937876f1af926c61e483ec935f0f2403a49ad826a472a4d5c4f5149126a624e849f0932433a4d1c6df0db6162a4b9ccd112e526864828516933f0a54032863f0c761a9c6b5499d8f3e0a5403286f509f61a922ffc5ff0179266e96e91e8933315fc371416b81764b740b549978dea1bec05e49958bf2162a4c9c02902d526469db84c2931f0284078498d931a1bbc37590ac930f261c1c9438d871a0e3c0ee92ca931b41b4374906a931725f43ba90649313001c3d088f30ead261e3b58356930b001c0f281dd11ee07022c4c5c90b1123ae00387a111d619aa4c1c22504da0fc418885510b1525fe448826092fb1ad44bdc79f0ead25e6011890292ef07940ee81c492eb06f40db80ba87e70fcc8aa854492df11441f882f092db05ac05d496b84ae095472a496991f206024b0c7a32879255e16d82ea924b110c22648af8b46001c2ec87a90cba22ba491c30527a5232666c87070b5223e2457c2830b15227616c80328eab21543aa489991f221de02c818090e71c8c288486f825e05aa436d39f297d21ae41884da907f1a9c007483b85860ae45ac481580822052402c7230a2d049604881248fc30ddc3d483f68fb7168c9da47c5a66a4cfa3e0c16102710096190822700490d1e484936485030b4c1a341e189d207820c8c28103224aca3d8c70b04aa095c73a478788920aca3c1c07300de02ea3bfc4ad1a851de697d816108f91dc638e87588ebf1abc48f4719841e48b2385cf5f20921a2612e8e2a8817102c20485ff0a2901c643b83fe8007000c038460980064c322f6c00312c1158600189248ab3000c4914553800617b22a8c0032889153e00195808a97000c882451d8006559a27dc0032a4512ee00190748943000ca70445d800650b222bc00329c5114600194dc847b000c11e440f800653aa1fbc00318dd0fce001870a87e3000c34443df80064d3a09ac00302690bfe00188c88553000c987428380064b5a128c00323d9092e00182a88457000c38c4229800622620fac00323a907ce0018d0e83df000c3af41a38006467a0c0c00310e50516001912e823b000c8ac41138006448205ec0030f0d02ee00181f481270c7c53382732985017e2718aa4801f23e4382400b966a0fca004c0432369000e00583eb001202ec1d4800b034632043c1877100be000c00780bd19b613ec1148ceb107e1ec40498d49011b187c335400f800602ec046800909920ea40d18c810ee2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x307e15c8ae681cb3a6c7a8804101c9304e7a78d83202d29a62998ae0945b40a46c18f5a8b0b0fac516858514d2091c10e939300d6440c9c891d901c617241578279010a4d946b84bc9845e162a534c3e3179128b61f48585012a04242198d1093732c7c611836317b526d6a2e89458bf20a22464c57f03a1219600d91dc8f9328fc2e98a408f7f47342e992728bab11fc60f45b1800e31da04ac095052516161f1850997920cf204ac28908960f8c6828c6907d617e430e80070cce1f2450b855311f2346c1f4844523fa01ac043801b006a25149c8827711de16c4464865f132e1c34372861f0c0e449c322833b0d7614248e58455012a161402f820b058217544328a51145a0d7c4da45d5893a120c73c84151e3d161667393ad0b0a16542ea92cf2285025622583eb05121f242fc800711920f8c6828c690c3a199c50b855311f2346c8fe86bb0a1211544a282e30129142622583eb051217e430e80070cce1f2450b86bb1192341463485530cbe265c30f83e311f2346c1f4844523fa25149c882770e52181c893826b22a213640f181db0a1207043df8ced1a7e095c6a08301093a125479647bf999613c45dd8c130f7e2c624a2c0070bf20cdc464486590ca095c7c284c91f11219685984c921891f2622583eb0f92251443282e8928b112c1448d0518d2199c32f87c90c3a0fa4ab6894511a617e42229127000e357c13b834f138e33f24a2c28908963414634865f0c3a199c30f89451832154c3e485f907d60f8c00389a3017a20b468d8d15198d25163e4844b07d622261798865a3fa091a416d1fd12891f26144844b1a0a31a430e861f0bf2197c33383eb07c6001c3e4855305c63064173847f14d20cf496981d903b612846b88095287a346caa98284812b0a242258d0518d2187c2fc8667088a449c1f483eb07c601ac4e69391010e09dc00d80350e5213e466c809510ca35048458f191f1a3b1c41681012189219612b8d4f1a7e3d847758f7d1f0a3a0c416811903423e240a484c90b2722243ec4095900e34fc41680951aae105474640958b2626e41d98415107a39fc7448865012933666738ced105a357474d8f51202e04048124a698512112c6828c690cbe1874333861f0f92306423f80070aa623bc17382e30bf2111489383e907d60f8c44883351346336468d801b006a08bc142833f127a11f46b88a691acf4eb40728d5d900e35247aa40e59ea2400c07290248f930a242fc865f0cce112c1f583e31a0a357419e92d303b21f248fe82e1287a0a1414183570eea346a3e4c61d0cbe0a242fc844b1a0a31a400383e30cce4b4c0ed84a1088a449c1f483eb0c8a0bc46af92bb27221f2474a8d708f9325cc6b893ad19ce358c37487c9008e02cc74d4d63a05a40e420a8ea89abf3414142851d12f24eba6aec28908963414634861d0bf2197c33383eb07c6001c19a89a319b201343db896f1a351f2698b93ad0b6b16d43e48d599f8609147a845b58ac616d46134d57a17a354e4038f9e8f93164c3e449b99f0e3e6c7b2859313720eca6a7c2571f0d1f263e483b29a93201c20a8e7c9a8b3d5481193c52061350669f8807060134fe69f8d411f1610647414d41882210547454d3f9d0e3e1c20f8f9c99fb25cc6b88cfd18cd34f6477938499cb3dcc74084151ee129a6225800712e601d416082b714d223bc1178ce498cf402c74b8415201127b61698354928b3414026808711ea0b846d4492183b6070248fc2c71289245600389209227001c48f45918406164215dc63313d9009615d802480e317d403842978a620a5a47ed38b122921ee00389128ff315bc3fc477191fe23f21a2c57f06891c86003887a84831c8465941918482319a073c0e703211c7e3d1877088e71c7c2394d378a0e12a42b7840d005215c423d4d33800e00ca0fac22503e934be2fb95648b2318a4abc40138b22004a421c6271085349e3c992629a4b0b1ca45454b86f6152a68fd2c911210406022810091a34d444684d1d9df240247a693e1202917b60de81b70bd9346e30e800711de226c2e64d19aa7a2d2a66cc33d089634140038087179a019c035912d19b134563db82a5045e1d7a688cc5d1e99343e16b82e89a1b4d5c1968c789a130ccc51b4d05803246da078c0f10175340e0ed92d29863055494a4a95892a2a5200ac603186200524d4c9a91e3918160038604952b126c54a4d0192e633f616082b719c930ee61d8fe899f3130c262853f08f9157e8a7855e99eb0cdcaa04cf3966a33c64b58df104c63e02677cb5109d22d5a56acbdf0a662c1a18acad5043a0c52675c5190a2e12a42a646dba5f64e1436d88ee99cb48845394425884a523c2ab4ce192de23ba66fc4c107753376117912c99b70cbc1968a7e99b3541c9ff48f5a6a223d221bcaa7151e29cc21b8aa099af44fc3074cd588ae1372669c9690d4a4e8a668cf6f200e095471f4ccd826602ea63ec32d12ca31f2665ca9115763b145304cc78512331c9ff455f953e0c84542424184da09042af4c6798ce09b2664c18d13c51c0e3d28702998f0d3c1744cc380324ffa660ce410842393265cce8f1ce52e665cc8aac98fb0cb463e8a9c996b0b641a94cb385b60d52658c75d1252151a655c7230d21329e008896e994b15fc30086e30179328641884dc8c0b226c30241258836049264fc52b17bd) (ReplayFast.packedGroup 6 0x296c22391b127220a244da91271ac64eb437481d105c2205424d87c884a30f8c021833b012a0fac19a8009000e341414485f9089a0944aaa843d087e0aa49c893ff2a2a48ec17182e12aca35bc98b871918221f2448e88070a9a124c73e42a98bf20ac4609944f23b1094619a8ced275a43bc9c893ff04a20b8c17081d084a35454213958f0a91074698b8d5d1ab1010e14981d1009a025400482a908ee010c19b83eb1ad628b4041810f020e111c1288289224e3a52122c5051239074604a82a908ee010c1f1833705e20fac0e8808501060a242da8f2b098654944de41d1812a21940e888ca8123176c4b4404380864a9402182a9048a0b8404a800908ee396c04280f30dca0a2422391271ac6205423f84850936409474d8f51204650ec0488568902b357474d8f51102a400a122c09500120aa423b804305e2001c0418085066e0a242fc85b509860fac2238d6b048a449c6769413034f18841b240e58826357a021c29307c60fac4328d050552002404a84771206069c02682e1010e01a4a42893905124ffc2fc833f2a2a188caaa8571275a358c23e80e50936010c6b34939809a021c03380691ad650d4682879f296a1d6487d91df0a7a1134aaa8442834f02541548d0510ca0fac48184770c0e0f8c19b831f262e0bc49ff82db18e2555469781a71272452c4df41a785e21b54a4284d903b6212c61681a715ee2c2c5328b270b222bb2638d317272235d4004490388ee35ac19b8903009a07461be8d6b05e20a242fc82770a3a0b7c3cf81d0983f18644d18d76965331dc1618c1e85530aa4594808501060a4c083810f012a0f8c19e8891000e0dec14485f91a9231c40898d79806609e41304d7780b2153a6a4c37b0b5226d43a687471346016405e4c71820e043c1bd82f10f6e0c1c1848c71014a30e2594c09505520f8c19e8d4516520a4a6a2c04d05c2346a594c8cb089a4cb411787b716521ab44da4c6b8b5226d43a6874710f62782154c29305520cf41f58289000e020c042837b001231ac087810707c6111c0898891224e00cc67693ad014a31c41858075095a44046a28d491ab131ae1448009012a111c8938ced18d61edc98b8d759aba1f22154c2a9052535beab2807498d71d4c4da42a990ca3414003833d06f602546b7804d05c220b40198c6b0eea1df403693ff27060aa26b7c2890bf23414003837b012a11346b785a9136a1ab43a687470c7227826b7c7b705e24cb4a684d5f88363a6a6abc34d1a9f501416f4bc984f62f226a5c6d711a1010e024804299d33ae4aa749bd95a60b0c4de424584da352c1228ce89a832c14a8a93d698ef31dc5884d1b98d6232a673c4df09b2058c22c400980120a4a643c77d0eee1a4431c4c6b90ca341404389030efa36a210bc579042d161626184c508fa14f41ff40098b0a002435a809513692ca600394f921de1132004c0090b0a0fac38340098b0a025423b8008945b3414432890311950026004858506760cdc04a8a2d01060fac0838d6b24720ac4831858923b252d4a2744e380b2520a02fcd3109c613c402f82b514f528b600485850676025421940098b0a025423b800886cb1e7c635400987d60fa42c28d6b06ca0214041833707c6043c0838289145a002412887c91b062ca2128d3932722044c46c40098b0a0a2451680071ad60cec18f86e5001219b4128845502ea52140b1851b20f20562128c33727b605440aa803311b202949c882510ae61f2436a9359123a360c2a4800b1eb128b619b82f10b6a130ca9284548b6b087c09b93b704fa00ca1b2c585012a0d9423bc6b513690d961f585851ad60f8c1f488651a0a1b9451682890bf20d9402682e1010e240c0348285290a0cfca8a85b508ee11f423f866d001116d607285b51b060024594c49b1ebd16d659480e48553013404380671a0a1134109844305520654aaa43658b0a1b9419b83eb05120fa45168865063e181c67382f1262e0024336836505be09dc9c885b51a36321c5ae4d1ba296131267ec5f907fd002667e8e7d1ebe00247a84cfd9b063a6c2c1902c9653360c9014aff95fe2ca41af8b0a8af74dcc2bd849f2089321e5cd859115611f266ac90288b0b16143e4937707d616143e48a5b066a46c404a8c8723560a24003876b07d217e49c880f30106021400a86230b1a3cec73d931b1fa9321e2c287c914b60cd49c8809507d228b41c18d590ba6360c5cf8cfd16c91f262c282890bf2321ca7980950f92517417947c98b0a0a24643838f0eda341402691fd11ea1f2262fcc5f05720b145104c5f97060adc5294c138f46346ca1e43b1919e0ac21b2cce718260bc472d82df067e0ec474d8f511dfa317c0d087fd10520d921d8cd83076239f47718847034220ac1b24ce799ce3a6c01f8efc99cf360c021c0431cf9321e2c2833505121f262c280950bf21f246738d1b190d345638e93fe99cf0254311856d23b2321e4ec8ce68f9316142fc8d151a3616143d1839303b602543e491e1139235c23e4c8651a0a001c03d8d710f9247d4516891d009e321a68dc7a310ca0ddc8fe9391244e07cc95d851d0e8e0bc268ac09500f6188caa8856d0b5628b48ec87c899fb089c79a47c98706174c3e48ab9173e0804aaf89d916c9339e67389fb09ea2902673c2b7058a2d8a66cd06324de01643114cc7a686236263bc2b515dd)) (q (ReplayFast.packedGroup 6 0x2d7e1fb858a96ab234c4d1831a8567190407782b296174b142c544d389861314269946095ff05cc8e0412d8b8204b257bd18915ad29468c48a5095d74f9c8e44aa58002020254ac29523912a362d285e494bb2504524c5fd0c0205124bfc89112fd29164be87750d2d28b609782de8d47044c973469d813a4d922aec6a30aba1a724f0c20328c5275e0ab8a5c93a30ee401949bd8a42437c006887f03a621c492849a98f0649fa4bfd1031d6e52122e4d1352206136426d85c91d6d25e684d82351b8208dc0b393a08f932c043e485d3010f021c5db836118051cee982873a8df71ad4a1a897c8a171bec228850a92b72a544d4495195a622d44df492197862f7c1ae8b228deb1bd457f8bef06c22eca087c601021d22fe5ca822716a91f2658085d316051cee2d488cf0d8a186403546f595fe0d8c1ae8bc68da729144ff84ed149119e62a883fe8c131b5402c879f0ee202f22f6cbe516ae2fec9298bb68b87170c2f684e509da2a8a2f6caab09ce2fb22e1cbf5154a13cc5f444578e02115c4a045738c52189c575450b8e52265a122c2450b860d920d3c619034d0eb610288bf2359042e8c48c3c810f2c0c589406d85ae5222035c74d0e8e020a034caa509d22aaa033c1e31241012e262850b098500261f5804b02160022025c0090096021c03480670f4e488c9e640698012012c4328067075a4ea40348609094a0562034c0091a0a012c0678067075a021c034806b00da36bc2b983a710ca001c8df87070d521ae417482df04fe4d321d6cd0500ce002402580cf075a18243c0877305ce1c021d6c0090096021c03483e91a0a033c0368067290a2194003806b015a00442f68679075a16c44ad86d30f4a15cc37a4679921a1b943e486790e760b8c35491cb1e4e201c083cf531e6a041c7a5473ba62e201c7718f5f1eb21cec707490d8d7613121d6c0070012012c51689d7119501ae004804b00d60eb2033c3e90012042c03348898226229a416c04724691b6e4448a7d056a2aa2097c12f199917564038f4c80cf002402580870baa0ddc4a885d50012012c04393cd06ee0024025808700ce01a4911820f0bda1db405d8dad0316320403a45d592f2175448680090096021c0358069000e0b8419e8d450db620b24bcc5d50012012c043897912a20dec4698d3492f31754004804b010e0cf41bd8951a79a182602581b3037218222eac5d5121b0024025808700d6091a2eac9510012012c043806900d60cf488b93cd0012012c043806b00da22441bd806910ca001c2f685d519f2018c17186c30316346c6d492fb121a1db448345d58012012c043806d112225e468d843505c617524bcc06b00ce01b44488069000e44b461d82e31b524bec69e49518012012c043806900d60cf488b8951279a0764004804b010e01b4448837b00d601a443280070bda01d48808d7119f2018c3e482e30d86201c97d890d1eba10747ac49518012012c04393cd0012012c043806700d20cf41bd80bb00da224443285ed0316018c03a49398d820bca481c56f0509222616194bc874713ac5b840aba0de0e8c05584111d592056648857f2af9142e285847c881b17ec206481390263a6c4a890269027204c20e841f1d4d204e82184211d45122e89380e581ca122a404ca6726711c663d18c568bff502c22845fb8bf617fa237c46f1bd9196e027955c8ca7083491645b5881e27322b4c4eb16bd128631486528303001c0c04477a362188a21ec12b293107ce23384c2821f1c741424107925e3d5a004c3e9001102de32d84a0815741bc75540959fc620247494089a3560cf2021c79f0eb10026149800900860254a799377102655442b440859b620b0c6e1408386f62782026c32d06422a32004c293008602541f5843d009a111c249804d08ee025400383e30106021402182890bf2002446988911a920bac16a8d788013013423b82890bf2043c08383eb012a001c1f18083010a03cc0218009015602243a687471a9207cc123408999ca001c17582f3025600cc04480b7233611fc63040b79e9206640aa8541016e51dc7558eb3278a3aba055c2890bf226d431182eb05e615c49fa8113006602ac13c897f05bd11de0268043001211dc2238493a24e0a2223bc3eb0925013604a83eb0086013421ec4770e0d013604a843d08020fac02190570e3201342da86c109e610d238cc43d012a415c20083eb008601344da85b589e610fe772880720e61ba483b443d87d6010c0048095092610f4abd87070d6a4ed221ec00900860fac1f184931a0a327421f843d2aaa17dc00385690c421c6c2da93ff127a48ec4699391123a40247a68c112202201a2dad32d12f247f44e8874d05e515a604a89b51111124e63393ad04b639f47a884151ea90aa635a800f8f3e003a026c2890bf20254465837d000e234c0268c6b05e50136026882d0efa28b2128d05d1a8107468b1807480870a4c0e88043066a0cec004809504a202140418a5b23624e44aa89437051246ac3b580151d2909460e88043066a0cec04a8d0504a217dc64e9555051235a421f82a927fe545417182e12aca36c415c895c84a307441f18043066a0cec004809504a2113487793911d2909461448d0506ee02548f085a32aa24ce42de87a31826345405e41d183a20a4a072c0e525be3a9a0e8c043012a0fac19a800904a2) (q (ReplayFast.packedGroup 6 0x4cb414493ff1b5231aa0b5c15500e90486090811f07aa001c30c894102d61c741438cb282d7048438e8379023e0f540d1844d0c820f84003861902d625021eac121023e47842de91af1f5905ae98c923b05b61ab40b581e3291250743be83ab09be1dfa0b5c2891b9e48ec69f4121800e186408f85a302420cdc8f09339042e01ac0b581579b2216fc003844d07aa01d42c281570bdd05ae08f91e10b7e36d42264121823e132c9e694df1b220a1c00386190b46181c18f83e118f20cf437e86ff11fe176c4a082130086146c0b5866d0dca232c05692e72912329c98b8c27276e18942c881212a4a33141138fee8bdf17bc49844cb823e0a240038619089a0f846da86fd11fe250410980431c164cb464593ff132648dc2a3846d0995382e8e493fd054e068a6dac2890b4646bc99c8da9265a373c2214da9a0aa4f5a69fcb050885322e144844d07c24cb49eb93ff217631ae050844282d705ac1a2948882d71d449e68d91000e2474356885505c24a54256809b0132367ca0e878102d5132e9eb8c8b09952b963d88faf15ca38025d2c26304ae37ea5c8c23708d529ee162925e823f047c19a8888944b3cd44038fc293b739744038dfa91130fb43bcd10308d511d623a8f2a8ebf13a427a8a7a8db34634158456584c6095c6f944979d32405c20a901a86034f5463542cda4b22c1487742458af234ec3bc4121944a2e444ed8ba4823f378c444811f04f211ac3af83ec823f378c44482771b6a038c06c85f907da047ca2e854d059a125c6b582b1066e440a08fcdb511120a1c223912707da038c0f885f9043e1884122833d0e76016415893430b962f24336872b07da0f6436c8d7718e234fc08f85650ffa224c09083011b52433c86084191d9536a6374869a8243048424d84951b523b72703d3c707d928965c88a25058e2e926fbcf512052097470e4db59b6a378e1f68dd39b8211aa6dac88904f20fb46da89d90ebf087c8c5921d0b960a944eb875f05e136d61f689d922060cdc6da4dcf843e079405093ff239e0b6417080570a4d06d60da8d489b730794050916127fd36d64d7844c9b5b23249ea85a929f2520c2214daba79e110a444c46b051236b4444800707da48746d58105021a370445385a928b649ba444c2891b5a001c112826d243a041408688889b67031406680329b5b11ac1f6844d24b23702563cbcd158e0cf26bdc6190c42001c03689a31af528ce3a3874d0d5a28ca0f7c22504da07ba6d5c3ed1b82496466c844c98f349646aa844c95ab31e456a4da9882a43826d1d1d11a8615e440240f18f060c2c0784da1960255d41628a0c9b3f247442a86909b3b0b2c2ca4d958a860722662cad3198a26fa0e0c1e503ba07026c9c7b11c02098c7d74d8f933e112488e4d899eb2410412e8e249b0f219c03a45738c4e18a45d8857306c62dba697c171255117166e082350b8a01bc2214cfb846a472490e4c2da2063d9c8f342fb82aa0bea498c52708850f561ea8890911f2b8c2998a6c8bdb18a444744378dda17b427a843685f70bec616452781d224c21d5c76f07550d1617083448243149c4038d2f0d4222dc422812119f6371a6c2c12f0a390e5e3b6839693b7276c45a4a3383ea2472266c201099906ee68d84dc836b06ec0da80ba8d171d2c3458f688e6b1cd4718459193fe28cc5238a250b22286a60fc37b0c42307a6c1c2431c2535fe5558ae306c629b2697cd2f1d2135ee48e86390b9935e61fb91e0810f259427980869ad3001c31088550eb11656424831c8acb149c2cf859521a50b3637a852d187d047e69f82cd023e450c2ca8300890312042b244979ad235e43e48495092e434a6b4cd690f92439c24d90ca9303268c4c04d79892a125c8474d458eda35126bac33d226a01d26b7c225220609b426f876d016d15962b290cf0906438a6b4d0a9093642226b3c5d30ca9357e2238b169abb174c8b64c9f8a52327a6acc18b0a25352600b94f49a7b34f41f64d458eea1df44e34d3d8796113269ac0b501f50486293812091c316a430c88e100d51aae35587470ab22472697c4151f45346e3ba877d0f02271a68ac5f72a0927b61978a6c8e4b1c944f64c3b84b209947d44b0b8e461462141c28318762c2a684c8550ead341600180bb014200ca585c283161533962258f7686570cac1988b908bf717ec8b443d782ce0f5a545c09915150946054825099af06fc94a43d781da0f5a66accc11b953336297801e8147028c05d4c65a38a33dc6324c9188d22b224cdd3df1335320610481ff13e131de56b84e915c531c65e884f109de2ae244ec4f5153d0d568ed889d06a931b68ed835505b20d6401981e303ca01e2635d3cd04711af635586bd0b15134e26184d509a5272658c8bd506ba2eea484c9c90b16242466a410382062a8c1998bec98cf1144a874c6198c20cb46844c6193f20cbc5034c57810e0ccc4b24c3d8c6e331a61dc27f0b15304ea37829297330bac9f982f283df05340f74b0380ee23d254ec05118b2033c0a788d88767166466b83b293d7151c4f584ca90eb1ce443a4a6f92ca13d4043496592ca29bc556835d1539021e5818086809b01345cc4411882240da26bc4d7135930461f0844297d3189c4934bc7843e292435c4bc387c224921e8c3d100f12ecea6f829a875f37ac4038e1c85370a6c63683af1bed) (ReplayFast.packedGroup 6 0x16c00a83350b56002492093d52aa216445c84449889210fe467911c85ff0bfc310800902ad0f569a1822d0efa23d217fc08505e623249fd82ff051217e41ff80e685ff055464c814d02a6001c0dc80c503660bfc01980032aa20fb21aac51f15b9061e0c3954285b31db468d408585b22324042800707aa016c49283350b560bc431185f50bf20a246c893cd00a60d5416f43d580120f5416cc08505b253ca1ead55118390f2e66d8b56810b005404282f2876314c4ad04085802a002404285ab02af039c8ff829a810b0054175808505a60b5c1d8844d0012001c30c8621123a18e469e83cb23fe055c1ea43b1aaa2039e0048c1c810b00544698085119600247a690151c324f0c1d8859f00763264258872b228611fc436900c810b005400380850b56491c2c880550b560bac09583ab001223f48ff8c1c810b234c042847f002a0bac9e180e720ae085c21f4085802a02149e143d3994220c423e43b1aaa2005460e40e78256234c16f93c31196039c13b929505110b7668f88911246219a16cc92505b2005419a805b0f4635a42bc871f0b561fc417842d9802a1e8c30c892506ee001c02d85ab0e960b6425482f108f24b0c4e3863d08990b6649282f10e96005419a87a306ee016c2d5839303ba0f4c003802900460b746c882d9139a0ec49ff43d3802a1e8c003839303b607740ec8009128a2494178874b12a2471413e82db006624741e981f500f1254600a892505e20cd41bb805b0b56147416f93391ae615e400483351721251600a87a30c32016c2d583b9000e0e4c0ed81bb00e9249602d85ab2a1a05544924931879e1362492c05b0b5601544928d9129fa24c4a4183009263504402a83ab0601249602d85ab2a1a0054a08805506ee054414485f90c460e5c1d58719160a0c0245fd0bf141a28bc1ae8a1491672b8453583631551209e00d805529291fc616f93b70036337a3bfc37b061215423afcc59223a25dc06741a780a617cc18081e503ba07146c840158bde001c00a93951ad6069c9ea805b0b560cdc2c88a3d0b8b002423545918c464f5446487f929ce245224bd10321de171200ac5ef067a164424b801500b60ee42d594832a5a0bc416a83008b23005419e805b07b61edc6bd844c892f016c2d59313002a164424b46f5aaea4c022c8c33d234e16ac1dd80192626001c30c806d13461edc9ff891d119e0f6c2e644e587b6224224bc9450c45005637a815500290c0600383db1262113200ac05b07ce016c37a8015000e35ac9ed81a7001201540a885ab0c464f542fc8d8f147a11aa00ac00900b60154a088015279a033c24b809907ce53f4272830108d513961d585f2802b016c37a833d05c20a241f385ab000e504425885f90c4616442bc83ab00aa0f6c2728bc9046636e400a85f28deb326402d46ab9a86062c6d1469b854a08d2348c4c90fe119b6712825d1eb117ce1ed89248bdf0f9c02d4591872e367a2c2d01f0dd24082272c3970b9a367a24bc05b00aa504400385ab0776125c54e83ab2905016e004805a899724145854497a422275a23ec76d037511cea10943b19410d461448c6906a24ffa00ac0150e3a4f5a1b5c6ad123907b63a686aa83030de46644121869e52ea08fd27306ba0af45a240df897a092c23e4087810e1bd2054c4ab278102862728a0080b7016c08f85a307fe520c2fa80a10a72068a050c05b2aa2047a044c0890ebe29fa044c4f528e1016e02d87a3072602248d881dd023e0cec1bb85a323c24ce42df85bd0e3236ac226408980b61e8c1bb811f01121d1c55f4089823e016c04487a31ad216fc1d580a10e3e46c41ea844c8143168c8ff80710dfa010a044c05b0f460ddc08f874b07ee0cec8f0405b8c32047c2d180a100b603640659443000e07c469480df21f24ffc3a587510301016e02d80a9000e028408f80890dfa23fc0214089800e032406191af23c22f342df85bd289604340828c390679016e05480a1023e048402c87510e96001c30c85a301064724003874b0ea2168c30c80830ea6032406180ad088e0f849f7834701121bdc0d189410022016c0f684ad0d21048614385a319b102a60508619023e168c18f81f11b0234a405487e70e3a47148e7827703021db437f87510e9a47842df8447224e137c9338d3b097a12040e1812083030fdc6d28282815302840f8811f0b4602a437b85db00b20602054cd8103e2168c8d791e1267216f48fa8e2f0a9e02a2090cd3119da05d2054d3ff051202a4090424ba8da13120f6c54708e630dca2581e303da27aa090c2612265028630c811f000e0484050871d269a4be4143824b05b62502125d2f906f2168c8f093390b7a153c17081c8814304840038619023e168c303831f09961bf437f86f711fe25040218543014202b414380c5019a06f40df81b708e200442a78625049631e44658ad3137e082c45a424ba256092c4d440a18242047c1f08007099623fc37e804305121f2c22690ef27fe02842218625004249fc4658e5b0a86146c30c89410cda1b940cc872b0c0e0c7c19b8585290a019c2f985910416346424b8d6306d61a6c41388b28b23232c37690cd117d161619b83e1089a0a2487793ff0142110c312802124fe232c18f8993191607dc4a844cb800e168c8d791e1267216fc22683d5018a03345e682f9067a00cc16a92fa87ab)))) (q (q (ReplayFast.packedGroup 6 0x268c2d486c11262452409c41878c3e016c2d4833d05c61b042138139a626330c1dd41218d522502041c00f0106061c2d488c927aa242c0c48121051201440038e3d252a053401981390899062698982888243020c00785a92906188c2fa818727ee23249ea890b051202b400881450242039a0c3c00f0b52020c35793d512161aecaa88121000e113492c81390472091a09cc0ed079a36b2090c08300b6003c090931313690486041805b001e0b9c2d486af27aa242c25a9483051254b40d34083801e020c09081390bc6198c32e819118cd054e3c5873e8243003c00381210273020c07341218bb231fa080c3fd0a3e2ff207bc4f51559020e00782e7001e001c04185d90cc6197447784510d061a04357837d03ce077c07b81872ae602b465340f784da079c2a685150016341c11f8d468107002404140f1815204e2041c00f05c6185c2d4800701e24b5404188971ab6062487a828711360d5c0e480670eea11141f986bb096a048461683ec810703c496a800f0c2e001c32f8445010a020c07b81c9050e4c4c066875f1bc503de00785a901e24b540038617088a0214041831f0a8a228407b86b9066e003c333846b1142146c3498607220607d41f6870d0d1655cc36e81f7137e04040a8c2c10dd9040600f8a5081ef2e8c9e08b0a8107197c33382e30c2e16a435d86af11de020cacd91f5067a268c97d87c70201020e2d4853f0e52020c19e40f1801e0b8c0a883790b52001c32f855307f223bc0788ba3066e11ac88182351ada0fb2078c151001e0b8ca8a854901ee003c35d800706f2154c47782e30cbe0fe422282cb2a2a185c2d48213067a268c16e80f11b3a09141dc84be81e30de400380f1137608cc0c689d081ef003c35d800702a20de42a988ef05c65454005854925a620940ed828723ea03dc4b9415188d606ec32f866702a6003c00382250ec623bc2e583ed262615340a8852d01ed06ee0a9800f0d760cf42358617001e1abc003865f0b52199c041872911de1aec2228085185a08cc448810107da0ee4482415386ee4b4c48c87a903b2076c30b800f0b52001c32f8553088a3064477808523ea11ac080c9e7137625142578512810b45d4249400f801e040430f808482030024080411d83e61532080c10105d60efc003811d05b623bc2ec8c1c823b0bcc175812b0c3a30742ec86630cba2732080c101077e185c30e800f000e04740a982e100a20b5c16580ce82a70efc0038101023a0a1c12088ef19ee003c17891a7067a4b4c96a81db0a9247d450a411d82020efc0078007051209f415782e1023a4b540a98d5b20be0cf401988ef04660bda08ec101055e0efc30b861d001e001c0dd89a32b0a084c1a785d90cc6197408e434fa5260a2413e846b05c2219c30e861713460c2c4dd8c990962275c473866700de0d420ddc289000e185c19e92d303b2076c98c88af11de47d40dd42af82020a2400383bf2526003c17891a705b60d3c19e88ef0fc21ea4624846a82a322fc6794101877e185c30e800f000e04041708151050e0b5c94a93cd0136026492d82af067a29bc1bd8867139625cc04482b70e890abe143809906ee0cd4157835a85af014417092d503de03145634151877e199400783bf02020b5c19e82e10c2e18740a8815302aa417c03a8c3d05b905465378007067a268c144846b0616054416e946109ba2f2461f846308da070a0a8c9bb00ea0ee425b8151187a161216bc3350cca4b4c0ed81d925aa0a2430b861d000e06ec6b7846a837701d44b9846b1376111425884b7224e144c00580f79b1203dc9154101877e003c00382f1020206ec1bb92d5066a1ea46c8865f0a39040617883bf001e001c08081bb867a0b5c3db88ef0bb211aa080c3bf000e0ddc19a87a90202176432e8ce082030efc30e92d525a61ea4003861703b60bc49db81bb001e01d46b88973098211ac2a4910309f2040459a8a0d12d637c2080d101145e1a4405a8a3300fe37ac71181011bb128ce9ad8a6c8d231a447544a2f81ee28bc05a8a331bfa39b40808de49467095c7008df51bf21ba42648b2e945f374412b8dc681ef095413180f71d19285669d84c100e9283613190951d763c3c4f5c0af214116166b88973011229bc15b8585138e30fa348cdc91d4a3a7475086730d21279e112826d0c2e199c32f896f11de1ca40fa49cd85d60a6c9f582210a39271e99b85311675109610484248e07413484f9093125e3f62233c54908ce32aa1dfc085001f001c007861d0c2e0efa2fbc25704c63752007c00f12320052007c0070bee1864310800e8bef0bcc3838a67000e1c0c175812b1192176c2d18007121617dc2268bc305120144293498f854a263a381c61d0c2e178c47c8702932b259403f88be932714fc51449838e760cf24a8c61912d117de2fb8cd3276920fe61d8e7104b637ea384c8f90e12176c41f4945896a4fb2498c21d146524b68938c64814b02946ab44e38896138a23bc44b08ed249619b8d4a8d3701bc34d46dd8dba24c2345c5f50d15248e29f8c908e330ddc38c46538196194a237c16308dd1fe600387f89217087c4ca486d8f324ae23f8c10d13cd11c62b884708fcf17f465242218442260a38fc7e712591aae003890a8c7b1e7c60545918d5615c48e8447d87c201e217fc2051901028e68a80a32aa90216003808505fe) (ReplayFast.packedGroup 6 0x248400789311269258e27a8a608f0f1ad43cf8cb08533010c44e91cc808726d449080070d6a0a644be91f70086188430c88f90d2e0cdc00a8d7706fa34641364299936a24843ba800712c5054628d8b070f0e284414c831f02a124d6530887b89ea47323cbc4f313911e1e583851b089649cc53085b585860cb43764299960e26d449080ad142216d45748ccf053200945908935070116d61be8d91136a24842da8cd705e60ba43a486ad0d821d3c35a887b05be02f437095188b6b36449e689b51242006404e879716421e7c35a837d0d9e52cc2da87868f2f284458382c1040e02b43cb832f071620dc3e980fb136f01fc5304299960e02b45088ccf0fa220d43cb8299066229824dac9b515fa2c1a4dac3632a7526766a284d8930713ec5548891290a465a485c5f502892406079800e805f05c40174859a2620012408c2c724e214923b9c4dd0e0b001c49580668d030044073459d800e24020e0c37b001e032c0e094112a420fa469441c186f6003c06581c11b2a4e74a21437b84520a4c2d686c106f5078628f81e1265e4f8a114c2930eba06fca3f862b22ca004400386130451150e99e89ee84530bc4a3b80c5019a16720e3d36500522df2087c007001e00244804011838e032c00781c7002208a406580cd021e06fc3e386b5029a16942f285bf23fe0b9422680070a4e110c1f9c2510515004608786b504520f9c0e380cb019a043c00885a5018a001caa593390bca47fc2a185bd0b7e566c9b283eb089a242c17c81c50066077422191690e36248c03a4011815a0fcc0df80108c571db4315410f8516071c8b280cb0452043c22683e1059906de0038810821f071c920875d037e06dc8b2947f018a032c1f3822911961a04087897a8d034904aa593e925f251dc81f81031a3a153e8b0833c838f071c2d1829283cf003c14941c7852608a40e385e50b7a4ce410b954b07ce1dcc00781e71c6a4fec2a741e780121a020e3c293001e001c149861911f20f9c3b9879f04520834382879f000e1d4c3a38859038e079c1fb496b801e29124a2c74f0e921ad41fb85e49263001c47f897c8a871d3c3a4845116bd0dee06683ba845324c43d0800711e6177c2ec89450afe18c41f5837b05d20a6c9f582290622472413d89de86f7178c96a833d000e23cc3d085e30bb2177c4a2863125aa0dec05e861f0eb6150c3708074928b001c930858a86f70dec19e49318f42187c00388f30eb606fc1494475a2c611d2487cf7308263de2485c1e5030a15f20fbcf1b03ee3c5c20b8f12920b049c4f148e18f5248c226bc4d70175120623f8480917f189c3148b6c8ddf3b943778d8c8903472c24048b5979a278a189c3131b0922be6db8a52880f101c05541bd889606f2450c6bb29ed225e007866a90cf0b0c196838a907f22d441b87d310c2365c07e48258f7a157a408c8ff12f51f860918b08857b0af4a5081ac8fbb082c64b47c78ede312a3dac5e1121d1e2e29e84e08cbf112c00746158cbe18523b9c61f00b51a2e3458e268ec7401470b825d1e951d7e781875784ba37623a2c30d046d1cfe73e8dc904ba3a9239dc1fb016a06aa394c7830b111a4639b855d0fba44a2052c293021a1a4452d8335020a0bc4052846a8d73112c04482b918991a4619e82f1060a11aa345c1711e051a061068d29038d198e230800a8cbb1db49044617a896275a2e5c44b0bdd167665080748b0b16ac02d456589520eea2a9d2190ead151670a8dfd1cd237944548e74814b0874097828b014a01cc453451580263d5a289c349153113ee225910c89f30b0c58344d38bb652ac0d141f3991a07ca122c2451bed124e582849688cb2ad486a4077843a01dc0194409a8961022231c83f18551026a0a8c3887fb48e41fcd41f16510906892824087e71dcc98a43bf9b3237fa1c2c69912f50dde5bc8d2a86b716743da435186a23b1c76f841d1db10d461a890d1083e43921a8c4230842432a035cba500d50d3e9cf90e883970ddc69481cb13d10906120858a85bb229c6c040a5817604bc05241bb841606ea13fc27f05150b6e479945685af45fc6ec42af944e089c51040c7818e50e2123c50f081106f60de82e1001e091a13ecc0d226e37cc11f8e08837b0abc26184c5001e001c13e92d5052606f429f81b705e2033469d843d277224aca7b8d050597224419e427d855e003c00384c305e20a4c1a293b9102209f42ec85df0cc219a42c5827f0c0227949db427d91d60fb4269827c855f003c145427d937611aa123c2931c7230c417842458aca397a119ce61070a39620fbc41d08263c820f9ce611cb2106c6e640298052119465041df98e6327c5ea410187fa14bc08041bb841226da0d3c40b0a25064692d89dd0559061e2d48c1882730adc5ab4083a66e271c612406b98f639c2007c007001e020c2d486190e8e1d3409c806b03071a9447c84fa80d7020c09c800f0c3e001c0c3873b0012003c04187470e9a187c09c837d1af201aca7988d3126232e2035c083001e04e400387470c32267430f805b0e9a16a40c8806b13462384171818913060a9c0c1839283231d1c30c899d0e9a0cf4498887b2879061e00786c1010504e600780830c3216a40038139030e1a9447c85db20c9061e0418139001e187c00485a902ad04e600780830d6a020c30f805b001e18642d48007030e)) (q (ReplayFast.packedGroup 6 0x3ebc0298607026e11e4a3b84e512a6029404e8f81019e1ce41bd8ace898f127c2e58479098e22c427b45cb893e3dac34f81192749164e38386ef1599051e7d7849f028d161620d8e8d00a60eec2b283db08fe3e947cb8147823600e40b884c90b26051a2bed2ed0afa42f420e90dd0b0a3c8c59c8f9e8b0b369c02881bf0252056423f8d52825304a44828d90880b022c2028ad68afb0fa47cf8e6904aa40d20a8c7fd11261ffc022867310160542238c57f08e112863a984a08a9f080c43342478f021ca2014c01b005106360c68cb4814f029c123451780de263a284c61d0b09017e225805e887f08ec2bc821d0ada10fc11a44ff800e31b2271c20910d911cea8084728507001c6ce420d800e0a0a060c20d018111de1bf8c7c88e3161c2384449800e11221ffc0071a110de610f8bc8850f1c3c29084fe84db21fc8c0888b06ea1f5c150815b25d107c63598cbc8387112c0e141e18896032c0e1c29300be0a220c1c533267e23b434a40919ba21cfc12a8e8c80bf17e402f862307fe1614073405f80b2188414385f9043e00240f8805f01220d9202fc287001234a48d8862100be087c0ab831f00b60cf42a78183183e4f5c933844709ca1ae40f04183867a087c071827905624d0c1cc89d72a1902de2c2862280bf002402f85f9043e02dc3a3874d050e07c41fb891d0d4a085a05bccfd00bf039c1438d291b0207c42d485f9043e016c23b8e3528ba07043a3874d0d820eec22383db0032327405b8517038601d40c1805f1b11021630f808500b60f9c042826d0c3e016c00791b10c4218641ed800718de1422136c61f010a016c31083bb002e4c4c00780091b0211ac1ed858909be1152042c0e7001e043c8d8861f0c4218642718007010a08942e091af04da2542042c00702be48e404280431a72401c29c8108810b057c91c800706f21c7441285391af21d443a6900f010a070c67b9279088e449a29cc5db113111ee41e8c92886f03fc8dc8948883f1adc2f087068287050c3cd87911845050e5ed878d17bd04d69df85070afe050c23d8b2b0269100e8b38402882310441f48de688233ccc12e8ef288133bcc783840904aa379a204cef307d63ccc12b8f06876b089413693cd00de01cc4ba431983d60c644ee4355990e110a1a6c41d0821022e045852f06a90c769e6927e83c335c40f0843684c3197c335424d801214e2125c595063a03246c041a5834a128c02381490fd20ed206fce811b96095474b404b87ce002402580df2011012e12583e7009609849e1404b801211fc125824d021a0a6c10e810507ce2f8c45387830196012c223856f22ea0a2c9bb8cd105d6201c1a6890f00850986004847f0496032c02584470896055c40494c5051633448938409252209840214409889648e4130c807121d012e1258105021a02b41f380090896168c04293d51192032c48a93772786093414d89a917c625e42688179009604ec1fe424b8b4a002422586bb02ad037e7b882551c8102ae22393ef015646c425080850012112c087805b050e030c06483db072e184c0868105000e4f6c5e6833d116a3fcc20487b7025212c465487f08157039c042c4a10b46186405585cb000e0324061800907c2111c1f38105010a092c25e834705d64b0c69d857d03c6499a055c44b0bde12840048709072e0eac06f876b0f3e360469483e1088e0f9c83484bd09be0984a018cff015635c2130c00907ce111c6948007021e46c4225891d2226170428b8e2f125a098474b9007201e402420f804281bf12841d580070c32168c6b487590af21dec38d80091b020f9c48480de8e1318648d885a30012001c3cb87090eb51e5e0038619236200243cf875b9b02168c22591af16a91cce6c18fb689431ccc25087970ea21d6a3cbc22504da1d2c3a8844b1af21bdc6bb475b844a09b43a581f5000e24743a2c059161d1cce39980e689431d2c3a887450c42001c30c87090eb60024250475b8012112c1268d788e8b112c02d83e70e67188430c91b1000e1d4450b8c1f067912863a88d7d000e307c4698cb8891301644b743819b5e0d92189c0bb06b20c4c05e437d86fa0cb41998bb686fb2a6c1978a8e86631ccc4d142a98eea1db40fa874485334bd446a41518ce6122208fd3cd0525010e0a8804306ba0a62021ca91023e05444da8921000e0aa41c0833d0d6a1e7c021835d09e22eec1c2887d0c42186400788f910ee0df4136822716890aa608f833710f5047e15491cd136a248408f86c10f2d047e0a8829906ba0aa48e689b51242001c08f875d0c5612841988a2b05e60a4c71c80c925de13b46508bbc866326d4490898924e61d7428d8baf06621d6a250c9b512421d7428d82a9239a2ebc19884a1145623ac939875b8a4a20dc8af924489430aa48e68baf0662112c93987bf0586404208fc0e7136a248430f9273001e181c15491cd175e0cc40a881f90b9e1d6c08f84a116891d6e02c86210c3e47fc71742a9936a2484003875b0c421864154475b936a2914490415194c205442758b1a82a326d449081511422258c590879f0d6a112c9398b070daa533434b85cf063e0b0c3218d5e82a324d458380f302a249cc1638931136a248400794291316146c18f86ec82a326d4490861f11d626d449087a10c3e26ec3ad8151052526ee4da8921000e23ca498c0f3136a) (q (ReplayFast.packedGroup 6 0xf14004827101c6510c2088143073a023c20281fd06c6001c99f887910fe222c2af8821107221241c3408f88960e6c004827101c6510c2088a9f03f22f6c0c883c502860a54202808f049a112c13892910efa1dbc33c94928433064422583c5001209c407194430822050c1ce82951a5236043ee84050aae21fc445882110720e1c5ed8a9f011e4a443bb9344811f155c440889522f221fc4108043175e1c440be86951d8a0d24abb9193237a0d04047821927350e1e2258363070e0c7c2af95410bd60b241a48bbe878b0f145ef440588222b5429983c58586308a0c8c19100b209340c8839d073609c40038e2f0b8249bc13d85e112d106461e2839d073609c400384330c6e17742eb88fb139e274c13d8190878b0e741cd94f30dfa0f14007933c878b0934a79800711fe068a1cec39b04e20f14008839d089618dc30f8a4105822f744b083f5ab0a047ca6f43c584e20fd41388a41058a0b046108bdd25764b545908bc1184a270c4e0862c873709c41cd83c5184a101452082c5058230845ee88e125764b543038bc10d2a2c82202c3c504e20fd62258c210586296c5ee43c584e20f14225840507ea102452d8c75058613c4607441189f22c7a204c44b04e22adc1618a5b153d101600480d904e10fd61e2800904e2267c13880e3251e55a40218cf0878b0f1c13887a50c6e225a1cdc39b078a02363d0808c878b0e6c1ce83c5078f246421943c584e249bc02f86fa873709c431b839b073b308416182c517ba46c4520439b84e218ec31f800715f509c61388919073a13d41cd844b14ea0adc4fd439d8736112c52082b716c90e6e138839b12320e0c15c923c87372adc15c8a7484e3339491c40b9883a4f2a048d1d71bc900de01b8001073500de7ad85c5043a09c481483db001e411c1f48e27006e05c40488d8908461264040805329fa06640e080b90e1621645c540b99c4e05c481785ad077612bc81d84c90a5e1012048c3db205e006481d83c3015e41246718080806f3d6c138902907d2389c01d800f208e0f6c8178f0310a61c2c1ce9041003218d481d8037090a401404880b8873b09c4814800f208e1714211808103de53f2138c2710737003c82342718b021714210841d1d4a41041da809f0c6a09c47818507207600246978e2686f70a3c9eb80e486eb126c24e840886a7197c1a94367a7a644d48f34353849a1d4c2d2835286b700246ef8efb04aa3ba21a9ce352aa2520c485434f97aa2fbc3068bea86570dd42f6432584ee0d4c0f2829885a30fac23e42a19c72521c1494215974e0cac54383251545079e15f80d5129506c631b8d72834b139c62841a18386079a0b7c5c115d5036e20e81a4808f011c25380da82db046424e882c828f06f4226403f8e72499201cc03f007105062cb8690807300e40238dcc822f2d6415b8a3881b70d6c64940b1861627a202ec0070a92151c34c86b3094225ea027c6290541010619b83a6806f000401b80411e520964170907c806f00dc027841104b20b84840404f806e0204339848511820b8490d8583069e2632020c4a9109500de040859b01b60004429955d0036013c22c803700ba02c408b804113d5045e08d825905c641f2020c0810b36214caae804f0002006c22c803700ba0104058c25905c63c2a020c0410342486c3ff87df02e2050202ecde51cda395408d8487194500de000955d00361164027885301b6020401b805d1bca39b408c867d24361fdc264848705a1017606d805d010200dc000955d0036116442980410b3608541cd81171e5204640b8921b01623d0208bc0af1181036e1ed83e91cca3e5c12a902e803334dc25483bb0032006c40a40918b3632b2000c57d0826106c0008ec701030fa404840018afa104c0008009048900061bd8ce3028e00041f487b080c304a4973400187d20e7424f8147008a181c2cd837b047a15f42f48b8b0ffe1ff43fd87df0f86224c44f80610aba183c37286eb000203cc0408171154902066718c85014a392a030c7391caa001612a901e800315f40a3837b073a0f6c000849f17161ffc3ef816d0ffa224c3fb87af008a014c2cd86070c1a193c32486a10aba158c338866f00c200140b88e54800b014c0024061822e0184002c005033251ba030c17102de13b47328c83078e01848e9400197161fec44f87fd1126127c11e805319c617a480f873921d253b42b186710cde1a2c5c587fd1126127c2ae86e70dd620a43ff87c30fbe1fdc3d78045000200140cc80cf013a036c0408c830362151206dcd9b1ffe446c31488a8810302041e383c5085e2a5c06d837106cd0f0e2cd88c2873b0dec11e839d07d237921cec37b047a23040a3423d80a608f21bdc57d082e104c86583e90afa105c0a38e7104aa41020a3c57d082e3ea42be84131f1a051c1f48dfc828f15f420d8e8d00a6051c11ec4b7049a06fc0948158828f15f40a38ef0843748dc26c913510d6136c562876d0eea026c04e81db089208f20a3c14707b63e5a0c0c1811b21051e20d8e8d19c616147d7849f00f615d42b8858d00a60ef40a38fa50952086c33a8f6b026e11e4a3b837b09ca254c36a869c843701ec6c58faf093e164c18f805d007217a41ce84c70dca1b9c1bd8f6b043604648ab90eb0fb21f7c3d787f30f5a22dc2dc85b707ea1a841e1872d103d0dee6c585931a16) (ReplayFast.packedGroup 6 0x51849a08a6f05da31c204cc44b00521354007828b07c211141f1861308d6370428b88e1090900a61f1861309aa4b5406680c50896001c5e683db001e026422283e1270a11ac1228609051601dc28b80290ab2359459c81f689ab0f840734099888a0f8c225800709aa0a6c04c83c5252902668f38099013a496c4bc44d587b60f84309861505ce112c00785af037a06e40d98003037e001c1e282e1013a027c202861b09aa01d42d783cf0cd61dac32e860489ab13542c8461b800e38cc26a88e68c2b0b9c0de80608c27197c1f085b0881b02f4391840c81e303c4178460f921e3dc2304d127051500ee01d94ae80af033402b4139858204e22a1c25504923b822a0d493119507d60fa82388813008c2044331a62632640e44065852a019446742db85b62312034c06909d613d45fa430d861a2b6c7a8430d8092011477e4015802a49040878681061a0a2c3e58b050f8e1c6ca8b845d0d7e0b8c6a0833104a10c3600a86b5021e0a2c2a08681002a49042a186ad0d7e1b0419e830d06f237040e845438022171211dc6b5002908a6219823a802b1a0400a82291312150a114c61f002b07849208015045114660c5927d0a3214fca0345ff860a31221fbc5a507ee162a2fdc007078917e60df80608b5316a43a686670c4517be2be952517110db62c7836c82a3167c0a845ed88960cf417887ab0efd17a605593128bbb0bc417983370b25175e93782368b97111c0074577829a149a2afc31f0212186c2af45618896448c225832d06422a2226ccf7108423de221ad1690aee45a44cc8560874715bc2bf85f909b2241a1cac20726f5057e6988435052a057a140c95d050224647f44281874629e4140832d169d0a061d1831f29e625743d383a3063e47bc5bb8a7912ba2bb41938b3f05022d1c3d982c907290e8e5ae83a3169e172c57685d724822dda2ebc1df143629e4100895d0f1e14bc2ab8883110a1f8c3e8807f221e13ac8ce80ff015a2dc45b481d52a2605dc09d80668b970e8c5a7895d033214c419d85b90a9a403a2dcc33b29e516de3cf877101790e8e2db8b73248620dc8af81df143629e4100895d248a146c0079429074516de53c81df14361e742228b6901ae1d022dac05b052511ce87683ec86ff0c7c8e1434f8b9e17120efc1df06fe112c0af8d3114f20cb45b989e1106e457c101834f07472ddc49b8b5c869f057c4ae815f14f2019428383a282bf077c032815f069d0cc61bc833c82bf0dfc411805f01c60024a21878704f209ec0af844b038603242da833d066201d4238847306f21afc3db45b5a3361afc0ab434f83be038c004944308960d3c5658b2718860cb40a1434f8a5a077c161834f159e2ac4532836311b90d3e2da81de849b1e343b441df80ca16dc1269569169e26fc223850717c2112c5f5862717de0024551820517aa077c1a78927024603642a68ba48b6f13d4551424d97da296c5ba4135849a04d2058c24d016114e612685388437093410d4129849a04a22c9c24d14590c4e12683128b1b09343a24585849a25b21c0c24d07011226126848889af093426b4583849a22d22c0c24d128915f6126899c8aeb093430a4563849a1a8a052c24d0149134e12684d2830f09340c340a3849a028a0f6c24d03d906d612681b48ac309342fd4559849a25d22a8c24d1351151612686788a1709342854525849a2922206c24d081914761268be2825f09340974507849a1822060c24d018113e612689ac89ef093443b44ed849a17fa22bc24d08ad136612687e686cb09341b244c7849a25ba24cc24d0fe1121612689ca88fb09344f1445d849a265a228c24d13d110ce126878280070934001442f849a1562208c24d0aa11026126851c880b093422e43f7849a11421fac24d07ed0fc612683f08457093411541a3849a068a0a2c24d0289044e1268112817b093405e40bb849a02ea1eed34108c246621e3c24d000e451411586bc878b09340d98a0f0372000a1cec24d0bb62f1a1cdc24d054e15821c6c24d043e29721c3c53303fe4cfc8bd95768533081c163862701ae20fc2924271894a1532125c07f153d01861268060805331c40148d70845f1ab435f858a84331aec53341fd8e0a251c16641f98772015a0c8c1ef0525023e004808f0dca09c40c88219257607e20c8c1fd032209c406c91c308650866117826b03fa023c10c94f309ea332a117c1fd032209c492c844d1366086604786e503f304240fc800903fa33420fcc00903fa0644047827103f2181c007808501c64ddca218219252210144dc87dd0c4a174c6a841f9801209c40fc822f292607f40c8808f0dca09c410c843303620e348e18c5923fe4a5484241f9801207f4138828f04ee08640fc422f801207f4139421984e2038c9bb9443008507f60c881fd04e210cc07180092886023c372833d000e0864182822f045a0a64021824d0012070c453810d02261edc8b88cf08433023c37281fd032210cc13880e30012510c19e800702be38bc3978d550b8a10143be877700be09e4346824b1fc20c1c14982d1114d07f61388a5b03f306440479215058a487a0c8c1910f5209c431b844b112e197c0c887a904e218dca1e81910f52112c91183f483230644225921f011d0646160889d011d050e29983dc811f0e741cd85e3073a0f1c1388a5b0896086406180c90322))))) (q (q (q (ReplayFast.packedGroup 6 0x41406480c30b964fbc08680ad016e01b402d801d27aa551c464800901c2181c08786d7124a212425d831b090a0f5423e849912fe4874a1881790b9e151403887890df245041798481009604ec1fe83af07f6186c12c8f4e821f2e642c986bb0b0a0ba205bc01d2aa2016c073406d80b64ddc007405b801e043c02d83e7003a14249da9483016e4f54aa388c900be002407081870512032c02f83350bae01b40c74187801e043c02f805b0312007428494830b620f9c05b93d50012038442984af24020cd4a7d8237031d043e007801d0a12520c2d8805b07ce4ed405b93d52a8e017c00480e103da1eac0878853030e12bc90082e329f609040058a6f187d043e20885f507b6003c02f8009067a0aa408787250efe51040c482f108fe0ee44aa89a1001629bc38141ed80b6003c004801d0a12520c05b85f508ba16c41f393b527aa551c464805f01c228f419b806d021e063e0058440821f0cc4055c0cb145101b6a7d8805031e254c4aa82f0803b188430c810f00b60f9c05583bb003a01b41b282151ad501b6310810f00b6003c05583bb003a32641ed83e7236203840f6833d072e0eac1cc806d0b9a24720f6c10f00b602ac1f3821481571b04055419382c20b72055c00f0156070a087c1ed05e6043c1f380070c32064c1b5410f86a6043c10ac007042a186400785a900be00242e58d8103120fb40c9891d0d0613b433f84dd0555085630c800f0b52017c00485cb01860324989846b03262474276867f08e20aaa087c353001e043c10a80c923350856007835300be0624217800f01c20e5c3108619000e0e041a981ed2362021400485cb12b60fb41e7891d1b02137418a846d042a101a217c6210c32001c1c0807506a724e40f6c007001e043c02f80e106a607b4244842f051112261f08619001e18842be84890a7201d2244c4bd03261af20f6c353000e003c087805f001203841f6828900c207b4217c061096602aa0f6c1ed09790d4e007805f10a617a41444193801216a43a3842e81c3003c00480e106a650440c987510e961d4c21780070b1a24720c9c00f01c200241a9810f0a9a12b4a08854927aa12e4aa384a10b461f6c585937707c2078c0c98179253e1c8c46488e50b9e111c28d860723c20feea23813b0c2e2e644eb840f045a1e2424484cb07f649ac3f08b1089970fec59444a180120fb422384ca86a70384087800f088e12843a9854d096a0d4c255800907da132e3fa8de8885f0fd421783ec894303841794489960215cc6a885cf0e0e1f22070c10f001e017c004850900b60f6ca088489094212d41dc84a90a9202dcaa393d5276a520c265929f161603840ec81e300f2177419a85d68bbb038446485dd0bd91226a08850900be15342a383bb0ea21d4c67b801d183e1224413461b9a1a010a30ac053033517de0078e38868f0d1c9b286f72a95066e067800f03351126a6f927f198e30f422492bf26710b3e40b82ce87e319a432f8637000e1764145827b07ee0bac31b83f10cbe001c2ef85d920b6162a21bc209086d16de1b1885c8b5f1524a2b8cea8a3314646ee8ee704aa3be228ccee707d614647854315a5860c5228cc2571df1107e107932a87bb0d7c4af43b5844e235c3b38302874f150c6ea823f1bad02462fb809080ef0c7c073831f0bc60e9c1ee800907ce0a6c2e0844b000e005402b8d0f00621edc17488ef0b4a1b1416a8e3905160a4c61e807700664b1c9eb83b51122146403142218b82168c11043dd863e002414d844b001e06421d3c31f2386234a191c5d30d96446a0eeca6109ea24ec59081dd163e1e64530820509d613c458d8b19074e0c8c45588ad22be20e48d6854f083e2c1a191c615164207741918a6109d62c6c2788b190b5e24ec36a831f163e1e6404786590b9e52b41ee86ed160e0ce42db4615874e077458f86271abd16de3d380090daa1c043bc93ba8b5f178435b83b700b616ba1d3c1dd163e28445908a6109d62c6c36a84f116320814191831f0f3224ec047807f0b6e2c5c30a8627233a035c58387d3001a1e9c45583a70cb20f742e794ac8b6f298403f81dd163e2c842758b1b0daa13c458c82051276023ca3c939715ea113c23084cd163a2ba44de86410b6e2c8a20fc7a7074e1b548d883dc874f15b42b787b48647186c5838a6103ba2c7c04783a715ea0c8c4f0883722be08143cc8b21127613ac2788b1b16321b5420f937f0aae0f7628d800b07ba118436e87228c37246459043a794c208140ee8b1f164213ac2788b1b1632224489a931f28f2419c1de844f163a2c5c591800b0e1e189c86f8c53191e21fa0eec61d03ba112c4db8a1083bb2c8430d862308962844104808f233a1f348c0862d15ea32ec3d2893b011e076c0ee83a72a82089492b8ae90c6e496c20783f1001218044788c1c8c5b023c0048a61064e3862311c61b06762c8230dc61b0c3b111458b461b8896284406b8b070f3a1d04530461594222c7c3cd808f10be2c5a309c2250b8918168158a93204516c602f926e89ab0024713443f887e1712242c02116051036691840c88174614205446b87da16b423943d98bc6065e32f85b0828f08b449240998d82051a014c44b00520f6c26a800f05164f1c6c893cd088a0f841f1861301320764969833d11d6374c0ec92d303ca078c1458e39270a337413b83d9032e) (ReplayFast.packedGroup 6 0xfb4429801d1ad650d40a7844303de0b841f9414f80a206cc004801d000e149c077814f02560a2c239835712050d1e06285fa82d305a437f86f70dfa0f640df80c5000e01441f085e10bb64d940aa82e1089a10342c8857706a905a606281b90366001c028836b017605a40038051029a149c2ef844c82d305a4062800700a205541e2807525aa0d1a0b4c0c5037206cc0038051067a2f340aa8a0f02d210cc88b91d11ae90dae418816a82d3001c0dc889102d210141e24367a8f21132105c20b041228da1b2c7931ab902c60b383d08093078c058403b809200ea1a9c79b0a9d0a060ef8280852305c414843518af2119a1a5c47f08e905d60478174839708440e54323841226f2148c54322fd0986003874283fb1a1c26b408181020d420d4d25909264cb20c7d1b1063e0aec46940e18f1e4c82046c2f305d2466a042c08f010a02349ab818f153e2aec0ee836324d502360428abb031e2a7c0fe80e106be2a4413b8a7503521f740468ab7235a138c0f089fa83fb06a40c78a9f011e49aa0d4c0e104d6063c54f836f011a2adc0428abb0f1a023c28d808b0a562ac40d4842d0c4e449c93e8d5924f21c342308a9115660d7c9368837105e2184410888d0696133c0e984388353021455d852b1562146c0d481b1815a28a20d4c085157606a4398873d0116062c28d9521011e063c54f926d105e208441b87d301c209ac0428abb011a2adc4fd894b123e074c0d88a7483532abc070818f153e021455d808d156e111c4fd81fd06be098454880ad04ee06a453a41fd955e111c4fd8085011607f4056826083fb063c54f80851576023455b808f24da247c53a882f104234943b280e104d61e3468b81d303630d2c62d8a9081c3038413081fd031e1f7454f808d156e023c4218aaf219a18a40d84261810a2aec2958ab10a3628a20fec607052203860c78a9f011a2adc0428abb0f1a02b40fe80cb13f603841308d130361098605681fd010a2aec0468ab7019603844fd873d0e2606c2070c9fb031e021455d808d156e023c55780e117961cf447141fd815a063c3ee8a9f010a2aec0468ab7011e07f455786271086471c6dd852b13f6098455841fd815a023455b925914ea06a406589fa831f023455b808515761e340c781fd03ba4cfc44288a314b6246453a8d5d157107f60f0818f810a2aec0468ab713f607f495d8a7509c64cfc92281dd0a56534c0c78ab083fb021455d8a9103fa07746658695059b55ac1c341fd810a2aec388837113f6023455b878d011e534c55c91c309de0cd45588a8502aa203419184e914ea189c5598aaf079207f20c7c18f1ae109860428abb06be0d8c54881dd02aa194a0d8d25914e9021604286c104c231c2042c085036209840848a9f011e452c3ae42bba8b2509c7f986df0e3d06c6a79808d156e00548d889fb089a09840078ab90ba613a455983c9066a2a141498851279a29d499681b1059a162438c4261802a1ad44888085037906de35a81b70df506f63cf838519610236130808d06a6178c6388d71066a0aec542818f0bc62ae4365831f0f2a173c22589fb0412155c44188bd0de21a4c1f381bc86a7023422589fb04121114557826106760cd455c8d7118e22a143ca82bb031e155c43f91810d0a29d400788e085771ea436081bd05560ee41db84e10aca1b741ff4261aada02362af8a9f011e490c41b915f0f3a112c4fd820704c235c4638808d0aae063e488851b0116118436e818f076e1b0c25e408d84c231c46b88a9f1222023c376851b011a18cc2ba864a811b0d4c0464261953e023c921883722be0d9422a891105761e941a9826086cb2a7c3ce8353089627ec103891129ee0d9c1b2855686cf1b54a7b87a50ee21414358889b01790d964888abb011614ac55886b708c21b740c743538bc62a7c3ce844b13f624440478ab90212558441988bd0bb2177c3768d7118e2146c32f818f0f420d4a0c7c08b031e4d5a1a9c5df0bb2173c4798755078e1a4c36386f086630fa460e431b87ce3072038c4c900e10c56135928a849b183412640a381465532093c12705350c3e2fe860103450ba602881a08557003c144c44b003909ce5d9827284a7111c1b383ec8483176463142398f4a113210cc08f1c31085636b947505a61ef4a12929102de46fa0fac6970f3e1ad43ba85bd0d5507b623f95030af5063e3918c14831b023c80f418984a6096470d40478ce6011a0c3c453098500a601483ec825f27fc5658aa3152e2af2088c073022205a4a6f4111a25601cc097886f02220ba2097c30f022244ac174412787e249fa088d12b00e6049c0c4800903d6076c09780510222003c00480df1a22002404780df8f0a037c660825509b104be10e812700e600cc93f8279030e168c146949b025d061e93f821d030d062693f821d0b4e01540c3c03304f21122097c21d00a217dc019410f80ca4472070ca9f156e27ec8d28aae816f07d42e240718e6e306a036c1ef11ee0ac202fc511159253f202dc2f305e204bc18382de803b003c004801d27aa016c05b805f0b560f9ca4184a50b620eec00b82391bd1017e00780090b3a003c05b805b003a4f54aa388c900be002414480c301920414036818d006601c46a4919b0062244c11b829a80e3003c02f80090432129435d85b107c22b0cad5823709fd01b6007805f0512)) (q (ReplayFast.packedGroup 6 0x4fa440382330e661cd41218edb04ea025c7ef4063897e545403181310301047e37e81072a962a34171811123ea047c0f181db130d04a637e85a523fe0b8c15583f2812b1bf4083954b0b4a47fc05483eb05c6044423f80f1055612d41f985492a2a0aac04a82ab05164fa452d89d8812b07cc6e2880704860252088c1070dfa04a401a954a820f0f8408386fd059601d2083c1110dfa0024054800701e20aac2d282e7067a0b8c36081b5006a041c546814d04a216f40b041b58dfa169401a91fe82c305840b28007114e07e41f3828314de0dda083c2e30222169437e91ff08fe002405480070556094419e8a8d267205342df8ad1119606d41dc820d095628941d78243020d06d607882ab182505169688a62823f001c2d286af0b160aac8fa811f28a20a4a094c0070b4a01d416c8145045e1ab409441458b4a1b149e082171a061372094c5bf0b761c640e8411f83b64da456840a987c21bf405486c118e102a600386fd0b4a02a49e085ef2a3102a637e811f015235c4230803507d603c40ee82970dfa16948ff8c88823f02a417383e7097d02a637e85a5015235c436e86fd0b4a00d42f240f1834200d406586fd2a96169499c85e507c2001c17382e3089a090408f8581174614fc8b4844303d603b40788db2823f001cacd9589029a0cf2088c2ab051502f61558e4d04320f9c1f08e411982390c20e84131b963924722809f1a460e7c0a280171c8e0444264811f017a19a43a78c4d0c1a314427a8ad6823f0aac10c83e11c860f9c6608dcb1c9a390420e8e490826391400b8e47099204442418d23013e0e7c0a2867f0dc60bd414d8311059e38b2088c2ab04320f9c7208cc11b96393420e8e490826391400b8e470906348c04f839f07c2390c2d28ce70eda16f44cd84db03c6076c0f581111c0a24bc1898e2c802f12ac09a4011a4fe0aac00880170896047a00bc2ab043a170400b885512fa47fa093c44b279a049a037c40f0259005e2d1875d05260a2c2b7801727d20a9471c862b267a15c4008806f2256348417882e90252335c46c84990a7a06d2037cb9926861edc17488d0802f17042b881e50f1243dc2d1862b0e3a15bc31e87e5074a087400885cf29260a4c14580ad1b8249fc8e4801700e601bc9b293cd031e043423e94470a9605e40b78399027635c41fc8c4d0112250c03441e58e3a1aaa099c6d72391003e6d8813d0266003c59381e50a620abc5f5926b0dda0d8c18f896b18850abe0078b270a62079452380b502660cec565910f0f1e53cc62142a18a62067a007c301027a07940078beb03ca0a8415793f1002a524c62183dd17890c06a698db085b7035498141e583c20b6c18f81e526ee2faa16dc2db17d655a46d842db95a60b6c56580070a0e13d462042db964e050c62142af92ce005462142a1863e470c5f581e5865a2b2a0e4c7610eca1962099c91902bd01ae0358d88822707940ec811302660bc20dbc6e109bd05d615581b6827b021400482af18e20a845ea832d027a023c16b8bd5248620dc3e988330fc638641028337173605740bb813b0b3a28ec0ba80fb0a3602b40e442d78a9a14b4712413d811e490c41987e31c32021410286e50e5600540ee86b5066e38ac5cd8deb0b3e15740ae88b902ee200409e9142855f31c4042807f14760abcab48bd4855f021403f8a3b0896303c0ef8353106a228c157834f03590abe042807f1476112c6078353105e46040ef808f044a495c2238c04854324645e8424d89ea0212123c20d22ea204a120c1e5259908b64f68a5e841b08341d0422b81ae189c21b420d869a18120fec63b14ce18fc35341fb8da2161c2b8857909ee25aa067c017004208b447a40358bc6177c2ec865f0896001c334866107c211141f581fb05160cf4062912707264b541498e39006a033c26381d903b636448e48241041a0e8c3008d4f09b61b3417880a9001632220fdc3e111220f9c22285e30cbe35c40fe81fb09160a320fec44b07c2224419a85e312e60b0403440c5818a0a4a0fdc0ad07c2224419a84450bc60c7c225897312b201a406b879d0729033e33486650c6e112c00382931c720a2c13d8241098e026600e9294806b001c30f87a10bb2262414580350c6e09ec1fb4035806a187c2258015063a0a4a01ac61f131217643d08035000e1fe431b83f6806b005430f82931c72112c0678035252a0a844c480070c2a07ec2ec8c950f421cac330844507ee179c04c844b0c8a09f41d3849d05023fa41d98807056e245c19a8f4309ea0aba0fdc00705560b6c3d0874907ea005439581a10896001c32282ab05ce08bc18683eb0bce08ac9e6858903f60ebc512827d04860ecc7ae41fb84fa127416b41c5832250ea0dfc01d052506e648d8d3483671b549cb419b83f602d4126418b865e174c3f6838b0ece10ea0b5c20f0316237c00e81c482d314ec7d5836325fd053e701826304ae37fa0a6d54b1301031600e80510335007606580c5000e01440b4801d029a4b5419e82e1001e07bc9c28594829b05a40628009000e05341e283ec829b0f6c0a68051018a001c9b2801d02d505360628051089a00740dc81b30012001c0df876d0eea1df4123834702aa0534507814f03fa0c041eb805f08690d1e0d981b9018a01442268007109202ec0a7c00700a215da00ec00902d20f641a3844d018a) (q (ReplayFast.packedGroup 6 0x155a02ec15901be049418f9569008207840048163009a1b5c49e82d30f7a031c0b7805d08c5058ea238ad5009f18a4493833f0f32155ca5b887f049e4604438804f24ae0a740e9826b0f7233dc93d8bd882b3049418f81e12ad2511c020804900122b9c5ac8a73064e2cf401c8215168500e699f8881112a45e4299803881bf049418f81e12ad2511c02080490012112c15c883b0db62ca406f8327267e2cf44409179112a08545a1803986c21a541c3871102fa1ecc01691bd0c1602b41a08039110d04960f09569288e01043cc8447024a155c44288a3004e058c15c883b011e05645a6860d0b9e493a0b1c041024a009c22381e12ad2511c0b18b59169a2fa45a54163808204943cc81e12ad2511c2ab88851146058c8b6412583c255a4a2380410092112c28d80df0a5a2b549ab86bb248612f441b8835029a457c4518125035a058e2e78158824b13ac2b4893716fd037e41d853316510366225926b065a22ca038c32d14d229aa020c1252ad2078422580d903b604340ac83e10bb6521402091c9147a0854580828900920024225807109f6037c1968a6b0db6237404240df81be050c0ee4041aad2078422580410ac20504275807109f6050c59640d981b2002414d812502b20f8406c956903c2002422591c912f249fc2a8821500e605e469480ad02c6260c038832d14d60e1c54c4163a88e112c0a084eb00e213ec60b81691659056602480091bc503660928049066e036467d85c481b3111c155844b0386030c145821f01b2134a092c44708960784092815902c30cd49bb4125855604920accce9028205640b0814309ea31520b0c4f5166d056627a8bfe8283112c5358ae102862aa2092c1e1089605045358ae114fa2b04544933f044e04920a0c44b028213d45c1414183c20124004844b02822eac57c8ba1267e18bc06e87c510fe0fbc8c0828b04d62e74151829f044a08fc12483bf04f905060f0844b09ea089c62a8b3718664cfc092c87f23020a2c13582a2823f173c0f0804900120d3c1f6921d2206479c2e387f503260cdca30814d201d042e0aa8bee81e71bfc37b830f08ad036656192c68197112c5358a5f0c86298a060c1fd24dd01c62258ae109d6313a024c04905120f9c004813080ab46c419e404987ce17141ed805500925214004821d02c6059c16e404980aa13941ed83e700e208442e28a5b12f208dc02493a080e313941f3833d01cd015602a844b00e2313430680ab038246c403480c114660b0c8d888dd0a620d74376818f06f903062258071189a015430680ab236201a416181c1288e0cb44f0883722be13d427591ad0a622cba055d36f18ed01c602a844b00e22b4c3068175014f042c2788af680e3246406583e70e0e05d4053831f00aa002422580ab15c213ec29780708157032c1f3870702ea029c18f80550c1a271416186ed0a3602ac9ab40a782ea0f9c065870712320c7c02a84470012029c30689c50586080ca31883722be218427591ad185e105c29892d9166203645bf40a789d6032c1f38707063e0154004844b189e14bc038891917e501c637688790e72364a02ac085011e015406583db05120f9c00480a71ae21154a1a8ae51ea637ac0b88ee3096212dc7ab80711eb1029e02a828907ce0024042808f0b8a172408f923e80ab015412b825d01960f9c00480e715ca171405380c1024a139407981cb0679049600483db1c3e07a40928e2281e7014c08283e70b8a13940798021087d0496065828907ce002403a84b101490306053800900aa09741ed82571c3e0f9c2e280cb15ca039c22391271c42030439f8053013a03cc03a8d7103d251942548e2281e708741ed84e526ca0cf452d82a8818303cc09240a780aa00241f3825704ba03cc0d38e21014e049439f40a787ce0a241ed80cb00aa097412b800915ca171437480a7034e3884145821d04b6014c04e8141106203020a0d4850183115423f800915ca55a45eb81410dd9029e06583e71ad6029c02a82570012097406583e715ca0f6c70f80131c461714a328e210952106c39f8105021a43b489d84f90ada25fa053c05504ae002412e80cb07ce2b941ed8e1f0026388c2e280e7088e449c053801924de19b4211873f021a012423e4055888e0a241f380550c12000202ac3e70b8a08741ed8009011e02143458055018231c46b883b709620582060c08f00120f9c042868b07b640bc2e2821d01962b9414494350182115425884b7207601ac038c1f100e1030602a94852a4a059c0b181eb1b0212c40608158834f111c144860883033d5412e8e208197060425784b5088e0f9c00480cb03c6360406181a70d8200240f594430016002403540cb83021aec1f38289088e0f6c2d68181077212d425784db0386032c061828b1032002489381b50a224e046238873258e08c4a2541b580121b04005806a830316b487681c282c3136c10d8d80829b198c2964131829e4de2094c3791c5d047e02a84b10389043e37986a907360c640874111860a10243f7410786ea3bac24f8f90807700ec8a140a18142281a078c4e709e6293a077c52f010902a657082bd1501025e31480d5086d02560778c1080c70444360803507ce025437e81072a9616948ff80a907d60b9c171811108fe03c4155812905da07dc46d811f00c6025c52d9450812f236c6b2844d265a) (ReplayFast.packedGroup 6 0x240198035002a049a020c2ab28ae02da019c2ab11d5005e1f3800507d237c41318b34800b0aac8558017009a0fa472a80051f01005e00b906b055642ac0018ebb009601041ad804f00aa42b4019801921420f0c7c040338006005c8358ebb009601041ad8055215a127c02783e91caa05c4a7e81c107b6014c15590ab214a1cdc56783b70982022c23080412b3625dc04f80070aaa022c055850f08d205ac1ec8033138a113403c80a90462100a02ac003002e41ac75d804b00820d6c02783e91caa05c4a7e81c107b64254029818d2aba540c852959b095e136c85084c90a5e2b5a027c04f1d75012e15590ab0002063200bc18d009601548458421002e3aea02ac3e913a90136026908a809f005c845404d8842063200bc003203e023c025841d214a000404f8cd706b6013400b90ac809b4f847c040178006407c047804b083a4294000809f19ae0d6c2cc80172142046c2488841290e395412a8f8080970aac8554049971a08b2020c09f013100e603185c4804f009c083803904aa4c5a01cc3751cc6127c6f04027820e0fac0138257262d009e1ba904e80233cac261815e8017005458940038512000c008828b00160b8c35a8027067a1afc02c86ad02521b046c34027a362002a008c00b00061ad435f80090896055a001c1a100060aac003800b03c20024082810d23620324061802700aa160c5e68113114e00442b187b705a20292008c0c90016000c013805500b246c400380c30b06044c6638bcd05561d7431581e10092002429e8499234e4524977801104a5009e155800b000e07840de4003804e0bac179812b00160e4400381e1009200240e1808d021a229c144828b0eba14f489e847d000605941f688d30095009e00581fb03ea556c005c1e10012112c01c8a5b004e002c6008aa916224cfc441887f10362084020804d176a09dc1928d5505920b4c11282fd1729013634a82cd1d89010652d800708960c7c2b08ce90dae033c0c98cf50bd60b241a48bb480170134013844b0072296c26881e1288e0024005855710f221fc4108040809b009c01c8a5b03c2112c58082892925010652d800708960c7c2b08ce9065a1b5c0678a6b15c2064c67a85eb0592144a005c02703c2112c03880270072296c22581e10a36002c024814109ea13ac2788083001e1aec25e808f029a14bc627400b804e112c01c8a5b09a20784a2380490082146c0058c5b16020e249ab852d106e13d4275808322be1aec25e814d189e038460b404181b21bb2013c04d089600e452d84d103c2511c223805d0082009c196935724d652dc027847680832b542ab94b7110a189c4518be717a6183432a402780ba111c144804d0082078401c8a5b288e001c07180490862009ca3186250a36020c2968833056249bc48686bb1006089413d827913ae12f41338247243a03cc62e405d888e0134020803914b6001c0f08009018e017408f8083004d01762e7831f00ba099425282d6818f002401c804d0512173c70684470082296c00381e115aa030408f82651c4a0c7c13840c1a892300a026c009009a173c326828902610136161803914b607840268b15155a0104601844b09a2511c003804900122f7c56a8557110245e42238be70246031c05680c901860304065827704f6449c5dc800102fa250409081ab294604ec08e89da8197296c556926f1aaa18fc0a38eb7220613aca428bf6818300e452d82c3008201346018bdf088e0784a238ad517ce048c06380c3019204341448aad000e038c14a804904be095427881df0d76147406e926f0182363c3be863b285e17844a080cb1ac9037635d800704f6449c6b280010c1e17844a086f701970d141a840c7851201240638255051a449c69640c785120124004850d03e5013616181e10072296ca23808f15aa18342238d5102461d94312928125222ec2020c44b0072296c26881e10dca174c020804d00ba0ccc52f933f110a228c084860d0d2a1944547804f8c4a4a42026c0410ba6078401c8a5b009a13d4a23844701964d5c0a194b70c4e2a82026c0390082078452d94470ba60b0c27a8a5f0a6602143068123088e2a82020c03914b60784ac18041004e03da020c4f526ad00e60f080410f32013401c80c7288e013c1619243004e20d4451808309ea062c6b383650e6e2a02063c04d00821e640f0800902c20aac145844704d6031c04188bf01ba21fc44291811146037c092860d011e2e7c6048b2516c904965c38c3505724b4206fc14f0ca103763cc893f0aae081453640c781ba22ac452915f230213d40429357018e24fc15c814481bb0d94063808f1a4e2d6a063c5d309ea4d5c5408a5914ee183409f404f8f32511c56a8557110a228c063804f05724882027c04f018e13d45ab8629124e2f72027cc0306ca2d6201cc04d0082078418f937700ba2b540f08041009a0c7c9bb805d288e1e6402480090aae221445180c7171a0ccc1e58c03057200e4027837c818f29cc1b28aaa80bb0b0c197832d1afe223c935404d80820784092805d05860cb40268a810b6e2962026c12500ba0cb402082c3063e0784ab494470c5202149ab892724d6013410a847680bb04940f09569288e0104024800901be0564314805d018e249c5d781dd00720212063c629063e511c3cc804d162a2ee436b817d088e2f9c56a80dd04da)))) (q (q (ReplayFast.packedGroup 6 0xf40188077024d00c618d8049201200c423f85d4809305ac01ec31b005100c601893b3183900c601e80330a9a00f4030809300660aac05c80f72ada234c0248103006214dc62b901c81ef55b408440b9a012404c28c900f0946078201ec093055601dc8049013007a403c20e8c70807b01dc04980b9088a402401e82ab2026066401985f90a32401c07b81cd18e103de8ba81351712403407b9014812700841f88093017200841f885f080db01b417941ad803a069602882148313002405c416b87e2008205cc0b90636390205cc0b90556393205cc16b1c9237bc05c816b092a39220b5c16b034a06247228413043105ae1d4816a834b0ea428c8def1c8206949f08e4e834b02f460e416b8c0e335410c4167866a55b410841658f9e1f3440d918101f1036e1e49358814302140508bd709e204f403c808509ea22845ee40a182d611140b28b4b21de0284042844517b613d45ee80db011e2f5c27894850daa51e4a92813d02ce113c9ac8bd9160a0c8c1598bdf29be52b20b5c3c917ad05960d280a117b62f5c0b588630cee2f4c1e48164834b02140508bdb01aa1f5427e416b877a05960428bdb01422f5c44884cd171d05661de911e829f00449814097857e025a04ac641012902f603180bc827316b4a8f412b802205aa02dc1db00b5045e02981ec81f30adc1da40f78b2e21d206dc24b0141033615594928137166406d4073894e1842037c60d1551005e00b8f7c8083089415940238daa051a010c0090082378c0108035004501963db91c88083010415582930042012e96a8202804300440d6802105720adc0b740418046004419e84e503f9008e01082b70082004401082b5004602a2020c02105720044ab6816f0359008602080210b890106020802107d60a6a010c04100220084078897909d203da020c02100960aac02094570b8a3704047806f189208d49c887a100e6047c297806480df01042e2830b0042012c15580410b8a37040048cf1052604c403280330e7a047a032c2ab0b8a1114145829300d6079401985590135010601a804a8043012c01085c500ca00d4ab64021809600446e08021239249fc0b29585058206dc677402180960aaca2b80650f524b54969956d2a4e01040ec85ff0c6200840a7943280cb0b04032807f14e50196160804b088a2d3406b808f002204e43ca82ab0ab62b9c00a81170a5e301c07c404b802206b402582c509ea29f2025c0f3002213d40d6402389ea0292008c3d9002224640ac401180460aac03781bf019a019448c804b00460f6419b82f1276e0042066c06500de51340d2943480cb246415583d903f6008c031806f002a012c155833700120a4c1738bcf0d521aec17183ed019a0a2c032910304f6117428582b111fa07ac4bb846f0ace54a2037c06f02560f6448c8169001204b61ad8171009904ae01182ab29260cdc037891900960f640e8879f0d6a1bec4be862b267a24a438b82f115a204ac1a5821d243101be025802305560f64174806e8257440c2df87f90db207046f6406f842a16d2025c3e707b2246415586fb03ea002409881a100a633c439c873d15ca5574035402380461aec1ec891902be13c40b440238e0e008c025812b05ca0ba415581a1043e064410a404b80960e74179404b8046012c2d286f90d520194390828b044204b2025d259041a1b3c533806f0559008e01182ef0b4a1aa4025838d0e41008e17482eb0b4a1aa40258261062e00240118272843f299c47e421d887a057a0e3c1c70265078620e813c80ab1ad43608075002a0aac14586c11666018c019809d03c226c403c404f80aa013a109c3db1ea5026e155844507da084c04d81630b5e01e210dd4651c51000e00188ae838f000c4d54007800e071a10ac00328dd084e001952a8417000c10540c580060312090c007024108460018366841b000c11c4203800618520fec0031a01017e001805e825f000c097406d800e01b20fdc0030a8107e60038db2806f000c01b41178006045a0fbc00707a507d600186f483e3000c4b541bb800606ea0f4c00313290796001851683c7000c2f941e18006521a0efc00713ad07460018da08397000c17f404f8006013a0e2c00318c1070e003886a8383001c22b41bd800621920dac007194106b60018c5e8357001c5e641a7800625ca0d2c0071585064e00382f6831f001c4a0418d800e24aa0c4c0030c6905e6001929482df000c6db416b8006415a0b4c0030801058e00194fc82c3001c47c41598006232a0a7c0032799053600388e8828f001c9b24145800e18e20a0c00323e104fe00182128267000c4ff412980062812092c00313ed048e0018a0a823f000c511411d80062862089c00313f9043e0018a08821b000c525410780062932082c003146903de0018a1c81e7000c4f940f180062882071c0031401037e00189f481bb000c50340d98006295a067c0031425032e00189f08193000c52940c780062952061c003143d02de0018a3e8153000c4fc40a5800628da050c003146102660018a38811b000c52140838006280a03cc003089901c629f816a80bb05c40424059aa362b8c0d28c4480ab170c007829918522af2027c6d301e202844ff404d809a00146f882571c35013602683e71ca237c403193b11cad01366f881891c7d012e02585c1021d012e099816e8067) (q (ReplayFast.packedGroup 6 0x14bc094860d0f3233340a981cf119a231c40d888d26c2189c314822502264cb407940cd82aa0304a698085025218343cc82ab05e2069c3828167252e037c06682df276e41440de85c907ce36fa066c20f02524aec1ef80f301a20d0a060c0850a5e04a430680a90182220444a87bb024a033409480f30c5205ac0dd89270109036607581f91309030609481bb126d01f627a80d8806301f4018401f816a0a82005c00b18060294081801f162603045ab92f7014103060058c03014a040c00f8b130142066c62d8bb6803f002c601820b014a040c05080c10a5e24dc440888510ae228c4a68b57003e14fc03b817d015a10a41f7956321de0f340fc417d9326007e08180a1014a002c601820b126e2214451894d16ae14bc060879917da05f45f281c907de109462d8bb70e22126c00f41c9a1de0f24a15417d82060284052800b1806082c49b8885114603043cc82c5299d002e00581030142082c0b98bed0a5246b44409179014a02d44998b5718b62edc0be94a3155505ce155878a80f701ec0c4409781ee037c04b8a7082b3027c1938126821b0c3c0db410b80260212055c76503920db432b408d80fe204200cc015011a13c4622801902aa0cf40048afe811b00542788c450156023491181550eda002403f83af03421dcc1f38139000900660468015040201fc2758c51003251e408540d9802a0c7c06c832d2386300a085cc3502b2224206cc32d063e269c004801509e2042c0b9408d802a036408681e3002a534c04c808d094a05541f5817283c70054a698099063e0234086c4f10219023600a8155011a1bb4009851b1219078600982ab10250176009805c83b3004c409406b848a128c03541d18556013e306804a803b00740274003803a000a007c01d001d04be00e812e839b00745464157803a055a0e1c01d1165070600e81e2837f007467441b9803a085a0afc01d02bd05be00e816e825700740954169803a05a20dbc01d2a9506b600e84d0832f00746d84187803a0e0a0c2c01d15a5060600e8c4c82d7007436d4163803a47fa094c01d0251053600e8a98828f007453e4145803a30ca09bc01d158104d600e8b6a824f007456f411b803a2dea083c01d020d041600e8104819f00740674103803a2ffa07bc01d1511039600e8a6a81a700745fc40c9803a2e0a063c01d0191030e00e80c68173007406140b7803a02da057c01d15dd029e00e8ad8813f00745d44081803a2aa203cc01d17e5017e00e8b62809b007460b403d803a2b8201bc01d1801008e00e8c4e803700745c24019803a3152009c0130556012a009c02307ce024c00980371cfa024c0404013806e00f412e841b0046004c02683e900323882009c01307d20f6c70f401380360f9c01b801300f101361f48e22807b106c00d8023006e00f47af8515042500f600c8f548037008c32d8853006e006c3ab8ee28037008caae801b0cb60f9c0498037009a017c20d809f007a006412e8e22813f3d5c22c8f54809b008c32d83e7012600dc2c7811b090e0f6c0268f531d3a328c80c404d890e046c02f80af1bd6328c026409399c6001201bc3e7006d008e1f3803707d20f6c0118f5304ba387a011c023000a014c1f49503095e11fc42980931bd63d647718f57023654cc264884d0a3e21a422d40938c0e008c002805307d2214ca81847f095e024c12e821a812716cc04f816308160664216825d1bb2388c022811b09920f0433d884e81030fa412e8dc88047008c303808107d2017e6e4825d1cf9008e21183e91b110016049805f06620aac1f483db000a080c00a80531c7202e401180a681730aac71c8203002a06b41ed805305e202e40e180aa8173007423c82110679024e155805307d20f6c00280770406005491187a70eda1dbc54581470155017e15583e907b6001403b8203002a014c02f92230f4e1db43b78a8b000e02aa02fc47f06620aac1f481ad000a01dc101819901261b94a1a828b166a0bc419b8ae50b8a157424b88b9160a20ac29f805f06d20cfc9db4093876e0aac1f483db000a01dc101801500a6024c25480ab029a2a2c0e14093876e01dc1988203055606b41ed83e900a6566c26082f1026e1a3c0a28a8b1a660e6417c4005809600a400286890e7233ca002d0490e72001203cc3e915c90146155878b0126014449c801d01260144029801b00f202e43d182ab0d820bc40c394790aa502e600e8175067a1b04108818681270aac00a821480df00740378aac80ef007403c4061803a33a4306958315c5012e02580091c51012e0258f5d04ba411a025c06107ce012a030c07700c2404c0d683e7205601848098f5d1936211c4008063209614d4753407780ee024c8238f5d0172018c825902b27c23c12049cf5d0012024a05cc0091eba0f9c823809384ba38a203bc0091c52404c030c2591eb9012e815804b1e0a3d7403d93e11c1a096482580632025012e7ae804b20563d742d08ea701ca204c030826f108e200411140618936120c8258caf2079012e0d682592025012639b86ec807b00dc20d8180803b00740d0403581aa1d02019c531037100c606980fe803b00240188035003900a67ae8f4f0e723d7a00ec02907b200c4101801d00a6012c19e8c3d00420c7c2728d71006601a44b380aa803b4b540cb8185003a00cc19e82d50f8204e4178403187b2) (ReplayFast.packedGroup 6 0x4c0648021009e017a00cc3b100322bc201cc013009203c2009c05f012e0084009808301021b94480804b0c1a01f401c837b00a22572041c6e5012a022c0dc83e70106174c010809709ea02244ae83c928f22b14046818900c6026406880e901da00340ef92988133472401b802107d6017c05883b114b2083c0fc82fa812f13d401540958106174c01084f5005608ac53b408d86660ca404b408b8106174c01084d4810713d40a34039806e0aac3d1842729e61f9438e85ff0071020605c807f028d01f608f807f150101ee10482050055017e04284f516ca012648c8037801600dc024832d028d012601b805f001600845a483e5000602ba01bc0210556012c005807b040e1e6c03e860d29de077403b808116ca00dc024818a81030204376852b0a420a045b08085019615a2040c32d010901f603e800b004201ec040832d150102065b382ab00961bb4211808d150101f603e8175049a2d9203ec17500160aac0108cdb07ca1bb4140851b012901ee005802101720474155804b0c1a047c00a812316920c7c19781f101e101e603d8c1c80df079c04280ad0a3600840f0406d83420ba403682ab042901b60d0800903de0a6a034c2ab00f20ba40348a6700de15fc4ab828b05264fa4036821480df0aac037829280d30aac034407985e601f4090406f831e01f415582e900de01e4145809d042a064447a407d85560a2c29282f280df063c155806f071a0a2a03cc5e105561b4436b86f302c201be13f8b9880d30484292828a80c30564199832901ed013614981ef073101069968193050900de1558109037e002c0e282c7002a012c030860d00f9008e09584f502d1000e007800b004605bc015800302560cb411d80c312ce02da011c02300160b0401b8031037e0104340803d12ce061a020c00b067a4c7c00a808b0dd900de00582c10f3a0cb48ae88370fa601fc37680fb0a3606c2011c00b0302004411d803109d60cb40118967009900c611d803d0d7602144b3894f063e0c841af86cf01ee4e0c0a6402d805613ac083400b801600b400784f1010100b6050800b016a00b45f784f11559002e05a8037138a02fc0418209035a002c00880a1020201dc07088850fa200c4020807f09d6443c07f8bf100f2269405680b3014a034406a860d084a2d441f780c08083002c00880b5006e271405082ab009e020201bc0bf0106082405a81ad0016004405081010aae2204442917910ae228c03b8037155a2a9c040806f013202a40348a5e806f10b40418209016a04040d68557110a228c3e8887f10e2220c40d80a10016004403f910f01fe02b406881d303aa0354055844f006e2ff40698b5328f2249c0608b930ece2c141938041060502ae0d9800a806f49442818501015600da05fc083041202d40058011014202fc01b89c5155a1b549ac807f077a447c1e48be6817f08240d680e10a5e22143e880bf00fe13ac8878d35233a02b44c98b09161a032e36a80da817f14bc10480e10d7606b4040806f124e4ae453d876514e6173c9268c5b094a50d44b28337124646440aa94948107020c05ac1750015029686f887f10e21c3c20a8421050e49ec66688bb091e11ea04cc5d10c161952041c0a101320414016c02d001501a60059513031a0682005cdc30106002c2e98069016a00ac0b48aa1091a029405040b589ea002a034c00b09ea028400587950106174c0dd802b014a46b453d92b900d229ca052c5310a5e297c00a8aac80d305a401580a100161e5404185d3037601bc028806928f20f24541833d21de1a041f78a5f0a62007c05a8d4d03a63ac43b28d6128a9002e0dd808302560294555807f0142002c5fd8799014a15ac28f83b110fe4ae405f800d162621c45ab80ad01a2074c06b8be501820fbc93d92891806460c5db40c18c820aac87781c107c607ca054c5210e1e05fc6ed80b50e764aa4215409580a20762019c2090065020e08184f5010100b600881d08057038c0168095015201dc06680cb03fe054c09491ad10fe20840158083263a049492c835d0629025609480cd019607fc0a980f302d6117a016c095005a037204ac0c102ea043a016c0e30152030408780cd019607fc0428153025246b44458839055600b4092949301e605ac0ce8b4901be0c7c15d402d80ee033406581ff010a054c09491ad10fe21c48af87990056020c1b8871525124aac1f7844f005a2234195864701e6025400040e38182043c07180eb80a20682060c129010a033406582ab02a600ac395860d0182152434a8dbd024a4aec075811281c704cc27780e282a700ac04180cd0a46032a089c02b01061c3c06681290f32032c65b8ddb10fe113c446802d01c7246406e402d8d961b2406f913501c500ae0898153021e04a406680cb039600ac0928727032a0d64135933f10fe460449e80df025203cc3148021044e0a72015d33f110222548bc887f104214cc3888361069200b48de82c90055054e0b9813302ea13bc06e4113810a044c08782ab18b604940a980a90f460e3c0d080551251054e06680cb03fe14c409491ad110245e41558cbe822703340e580cb18b6060c09240eb8c5203ca066c0cd002a043a066c0c129a6037406684ef02650336060837f0182055408994d301ba0214066869301d625c406f41138e1e1c4404181250a7e107a075c6cb06e6))) (q (ReplayFast.packedGroup 6 0x1940b180131a41000e0008335000a018c1f382ab003e01f40108a950016000a000c00507d60aac062800500c60bc4155828b07ce043400385db0bc200449618000800f0014155828b021a018c00482f107ce009c0d08e3900ae0c7c026833d037206ac8d382d50612010403d800d03f2001c058801c800f00141f382ab098a33e42ac800700ce0a3a000c04f00be00dc000804700690026002806307ce0aac00486e50022013c02f80370002383a004c005036e018c18f83e70b9e0aac013833d234e0e6414581a100f601fc004812f02be002e148803a8013008c19e800500c60bc41838399234e511c1f3802705561194005836f063e173c262851b027e490c41988371006018400481e900a214f400d804280131fac1ad812d103a005c004802b00e605ec08a81af01ea075a004c35b172e005a002c009183a006407382ab000a00a4145820f29a6005401283350b8a1a6c03b84970c0641ec04082290176004c2bc8ba300b500a60168021005100b60128005066a068400485c5220611ac00283350b8a440c00481a1002600941788d2108e500a6012800506760684004804f00de00ec101802f0a9a01ac0184025800a0cd400485c522060fb40028335001206841018077004a01c40108084804b00ec02e804e800b039c002802500120cdc4444005804a0aac1498011000a1aec5994025804a0c7c073402580f2006401480250342002423589af00ed00a61558025005243fc357828b067a008404185c4804b00941784029807200b401482ab0066005471c802f05d20b9ca1d862b036a01d2017c1a100aa00bc0374033805a017c0378029055600cc173803700021ba424d8c4480670aac0168f8f00be013c0198199007a0b8c0b68044807b066401b800100e613d47074033809e00b402f806f00520aac025802f05c6011401e81190136012401e80872a2a151a017c2ab0096013c02f8037007e00f2016c02d002a080c0d0402d80520aac025802f05c606845c481390b5a00b471c803d00a607dc024873d00b100be00281a0805303ac01c8019009e0024155804b00de163c01d806f02e2042c02f802f033200cc6794003852a000a006c0d900190006000802880430a540104065852a0192042c1a90019020e1bc800c81030a54228407fa65a003203ed493001901ee14a93e880df00047ad406784f20032030c00104d1017e0008f50809f0004771404980023d62022c0011e9500f60008f4e807700046f5403980023d3201bc0011ebd00d60008f56802f000400b40338386174c6bf401d803a04f2018c00f0ba6050200fc99105e1006e00080a31b8900061558001003600c4000c033063e007c00480c504aa000405e82f0800300cc062808f003e002412a82570262024471d80010b36011408c91430ffe1f7c149828b05e2381c1019531166500ce025859b003e0024062829305e2018c3b18033008a04648a187ff0fbe211401a8245093a4c2c1d740358406024c0cc8117029100ce004875e8063007c175402d99c608f4178401f8012007c1f38c1d003e0f9c00482ab05c20b8c0188ae503420014010825504ae0244a498b8b276e0544736402580620cf200fc02d003e009417182e1004e0024155846500761ffc422828b292609bc13e85c11a420a9c08881630ed6068a016c01f004a00242e2918b07d900960048c1d0536170401282ab1c720a4c145802d07360732016c17905e5007e00f800905c60b840109317005a0194403827c805b4c5c0164031860a1712016c009100e091200fc01f004b002400d82f305360aac0c8401f803e0aac0d281a0803f0bcc00dc009053630742d2806902c5006615580c480070034001879900f600ac95c9245003222ac3e9806e8033000c015800d00f61e6495c92452676006c40787d30032079a00dc003005600343cc916d0b9e18a4010861311ad000e00d89190006060200dc0030302002c0018021001a006c01580d5003e03940188184803f00ac3ce801f0109006e3ce80350059000e010800d00f6009400d803300161e74196838b09e220dc00187d302ea0b6c0618143019d00ce00d833b0065006e006801b004a008403d80c705b61f3c40d87cd230200dc42d8891077a483c1e48144806f031c030809f02ba03e2019c06912f21712012c0770036049c0158021001a0aaca89947903b603dc5d6800b004a333c190804b010a108c376401b89ea006c3728021001a00cc0c0909b12f2018473b80f68067006c0198137001a00ac06a87950dca00840cb8037015a01440cf80ef007900de010800d0f2a0aac942862f0056035403d829f02964a9c407915f0aae10640424033863e006c3728181032e0f24a3c80f70342003401580d500361e54010807b015a014407e819f007a0594290815b128e029a00dc02100f6003431485d306ca52dc45584f50fa601bc015401988460212009d2bb001b00dc0108039002616e400c801b00fa2a043cc805f07622bcc4d3831f067213ac5a08b7f02ba13c414080711702147c1d6910f001a04ec05680d700ce544c5b7401980be00640a3860d0556008402540198042004c155803900fe013c100803700421e3c01980e1015e220c44289a70fc61f4418f814f233a13ac0ea8135023605dca89813b0e09004e02f8013009200e40648a7f00fe008400c40498556) (q (ReplayFast.packedGroup 1 0x140008069000616940ab4003800201b41794001800a0fac000833b00320004002806307ce009c001800f122e001c14881c7058a00ea003c06305e2) (ReplayFast.packedGroup 0 0x507d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35741 : (runProg 6 (evenMask 217) (s35741,get4 s35741 0) p35741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5894 := (m.poolC false [20] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 51] [30] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h44 h48 h76 h82 h86 h88 h90 h94 h100 h102 h104 h108 h112
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s35741 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,(R (R Z7490 u88 88) u94 94),(R u1 Z3 1)⟩,⟨(R u15 Z763 15),(R Z4745 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1897,Z5751,Z1897,Z1897⟩,⟨(R u113 Z2744 113),(R Z6763 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z163 u36 36),Z3759,Z7686,(R Z163 u36 36)⟩,⟨Z1063,(R Z4965 u76 76),Z1063,Z1063⟩,⟨(R u44 Z2137 44),Z6016,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u113 Z2943 113),(R Z6905 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4052 u76 76),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1364,Z5135,Z1364,Z1364⟩,⟨(R Z2317 u47 47),(R Z6204 u82 82),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R Z3118 u108 108),(R Z7091 u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z634 15),Z4466,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1617,Z5502,Z1617,Z1617⟩,⟨(R u113 Z2535 113),(R Z6524 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3259 127),(R (R Z7245 u82 82) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3589,(R (R Z7521 u88 88) u94 94),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4811,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1943,(R Z5814 u102 102),Z1943,Z1943⟩,⟨(R u86 Z2797 86),(R Z6798 u88 88),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z232 65),Z3814,(R Z7720 u94 94),(R u65 Z232 65)⟩,⟨Z1154,(R Z5004 u76 76),Z1154,Z1154⟩,⟨Z2153,Z6068,Z2153,Z2153⟩,⟨(R Z2990 u26 26),(R Z6953 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4100 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u20 Z1399 20),(R Z5163 u102 102),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u48 Z2351 48),Z6260,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3163 127),Z7148,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z688,Z4524,Z688,Z688⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5629,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2551 49),Z6600,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3292 127),(R Z7270 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,(R Z7561 u88 88),(R u1 Z41 1)⟩,⟨(R u20 Z972 20),(R Z4874 u102 102),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u104 Z2009 104),Z5850,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2852 127),Z6819,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z275,Z3864,Z7747,Z275⟩,⟨(R u20 Z1199 20),(R Z5033 u76 76),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R Z2185 u108 108),(R Z6116 u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u90 Z3010 90),Z6993,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R Z480 u26 26),Z4170,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1452,Z5442,Z1452,Z1452⟩,⟨Z2384,(R Z6372 u88 88),Z2384,Z2384⟩,⟨Z3199,(R Z7185 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R Z718 u94 94),(R Z4613 u102 102),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1786 u36 36),(R Z5678 u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2624 113),Z6700,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3352,(R (R Z7309 u88 88) u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3686,Z7620,(R u1 Z101 1)⟩,⟨(R u20 Z988 20),(R (R Z4912 u76 76) u102 102),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z2110,Z5956,Z2110,Z2110⟩,⟨(R u104 Z2891 104),Z6846,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u79 Z331 79),Z3978,Z7814,(R u79 Z331 79)⟩,⟨(R u90 Z1317 90),(R Z5055 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2241,Z6168,Z2241,Z2241⟩,⟨(R u127 Z3063 127),(R Z7037 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4360,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1510,(R Z5476 u102 102),Z1510,Z1510⟩,⟨(R u49 Z2514 49),Z6440,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3232 63),(R Z7217 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4698,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5725,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u100 Z2687 100),Z6738,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3420,Z7359,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3522,(R Z7502 u88 88),(R u1 Z7 1)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z4750 u76 76),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R Z1919 u102 102),(R Z5794 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2755,Z6769,Z2755,Z2755⟩⟩,⟨⟨Z194,Z3763,(R Z7693 u94 94),Z194⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R Z4988 u76 76),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨Z2141,Z6024,Z2141,Z2141⟩,⟨(R u113 Z2953 113),(R Z6911 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z390,(R Z4074 u76 76),Z390,Z390⟩,⟨Z1371,Z5140,Z1371,Z1371⟩,⟨Z2327,(R Z6220 u82 82),Z2327,Z2327⟩,⟨(R Z3122 u108 108),Z7104,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4478 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1630,(R Z5589 u102 102),Z1630,Z1630⟩,⟨(R u113 Z2539 113),Z6548,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3264,(R Z7251 u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3602,(R Z7528 u88 88),(R u65 Z28 65)⟩,⟨Z934,Z4838,Z934,Z934⟩,⟨(R Z1948 u40 40),Z5821,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z2815 63),(R Z6804 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3830,(R Z7729 u94 94),(R u65 Z239 65)⟩,⟨Z1174,(R Z5009 u76 76),Z1174,Z1174⟩,⟨Z2167,Z6086,Z2167,Z2167⟩,⟨(R u90 Z2995 90),(R Z6958 u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4114 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u20 Z1403 20),Z5177,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u48 Z2359 48),Z6282,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3175,Z7160,Z3175,Z3175⟩⟩,⟨⟨Z692,Z4534,Z692,Z692⟩,⟨Z1712,Z5650,Z1712,Z1712⟩,⟨(R u113 Z2572 113),Z6620,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3299 127),(R Z7287 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,(R Z7565 u88 88),(R u1 Z45 1)⟩,⟨(R u20 Z976 20),Z4887,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u104 Z2066 104),Z5855,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2863,Z6825,Z2863,Z2863⟩⟩,⟨⟨(R u86 Z285 86),Z3874,Z7758,(R u86 Z285 86)⟩,⟨Z1235,(R Z5037 u76 76),Z1235,Z1235⟩,⟨(R u44 Z2191 44),Z6124,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3024 63),Z6999,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4184,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1470,Z5453,Z1470,Z1470⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6388 u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3209,(R Z7192 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R Z722 u94 94),(R Z4620 u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u100 Z1796 100),Z5695,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2635 113),(R Z6717 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3378,(R Z7317 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3703,Z7631,(R u65 Z116 65)⟩,⟨(R u20 Z996 20),(R Z4916 u76 76),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z2116,Z5966,Z2116,Z2116⟩,⟨(R u104 Z2902 104),Z6860,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u79 Z341 79),Z4000,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R Z5093 u102 102),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R u48 (R u44 Z2248 44) 48),(R (R Z6178 u82 82) u88 88),(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,⟨(R u44 Z3085 44),(R (R Z7042 u82 82) u94 94),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z557 79),Z4368,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5481,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2522 49),Z6458,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7223 u82 82),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4722,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5732,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u49 Z2706 49),(R Z6748 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3452,Z7374,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3553,(R Z7509 u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z792 79),(R Z4759 u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1929,(R Z5800 u102 102),Z1929,Z1929⟩,⟨(R Z2776 u22 22),(R Z6779 u88 88),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u1 Z201 1),Z3771,(R Z7697 u94 94),(R u1 Z201 1)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R Z4993 u76 76) u102 102),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2145,(R Z6036 u82 82),Z2145,Z2145⟩,⟨Z2961,(R Z6916 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4086 u76 76) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1382,Z5145,Z1382,Z1382⟩,⟨Z2342,(R Z6228 u82 82),Z2342,Z2342⟩,⟨(R u63 Z3128 63),Z7128,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4502,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1655 u94 94),Z5601,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2543 49),Z6566,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3268 63),(R Z7256 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,(R Z7540 u88 88),(R u65 Z32 65)⟩,⟨Z962,(R Z4850 u102 102),Z962,Z962⟩,⟨Z1990,Z5830,Z1990,Z1990⟩,⟨(R u127 Z2834 127),Z6808,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z251,Z3843,Z7735,Z251⟩,⟨(R Z1180 u88 88),(R (R Z5022 u76 76) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2171,Z6094,Z2171,Z2171⟩,⟨Z3002,Z6978,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z447 65),Z4138,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,Z5182,Z1413,Z1413⟩,⟨(R u48 Z2363 48),Z6302,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3185,Z7169,Z3185,Z3185⟩⟩,⟨⟨Z697,Z4548,Z697,Z697⟩,⟨(R Z1735 u36 36),Z5655,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2594,Z6664,Z2594,Z2594⟩,⟨Z3320,(R Z7292 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,Z7599,(R u65 Z66 65)⟩,⟨(R u20 Z980 20),Z4893,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2084,Z5862,Z2084,Z2084⟩,⟨(R Z2880 u40 40),(R Z6829 u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z300,Z3879,Z7766,Z300⟩,⟨(R Z1260 u26 26),(R Z5042 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 Z2198 44),Z6138,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3045 127),Z7010,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u90 Z495 90),Z4322,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1493,Z5458,Z1493,Z1493⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6398 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3217,(R (R Z7205 u82 82) u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z728 15),Z4652,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1800 100),Z5707,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u20 Z2660 20),Z6728,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3395,Z7324,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,Z7648,(R u65 Z127 65)⟩,⟨(R Z1045 u22 22),(R Z4953 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2125,(R Z5976 u88 88),Z2125,Z2125⟩,⟨(R u49 Z2917 49),Z6878,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z349,Z4008,Z349,Z349⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),Z5100,(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R u48 (R u44 Z2255 44) 48),(R Z6186 u82 82),(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,⟨Z3093,(R Z7050 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u44 Z580 44),Z4428,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5488,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),Z6482,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3251 127),(R Z7228 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4733 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1873,Z5738,Z1873,Z1873⟩,⟨(R u49 Z2719 49),(R (R Z6753 u82 82) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3462,Z7393,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3561,(R (R Z7513 u88 88) u94 94),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4804 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1933,(R Z5805 u102 102),Z1933,Z1933⟩,⟨(R u86 Z2788 86),(R Z6794 u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z221 65),Z3794,(R Z7706 u94 94),(R u65 Z221 65)⟩,⟨Z1141,(R Z4999 u76 76),Z1141,Z1141⟩,⟨(R u44 Z2149 44),Z6050,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2986,(R (R Z6948 u88 88) u94 94),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z414 1),(R Z4094 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1390,(R Z5158 u102 102),Z1390,Z1390⟩,⟨Z2347,(R Z6238 u88 88),Z2347,Z2347⟩,⟨(R u127 Z3152 127),Z7134,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z671,Z4512,Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5607,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2547 49),Z6588,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7264 u82 82),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R Z7545 u88 88),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),Z4858,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2002 u40 40) u47 47),Z5840,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u127 Z2846 127),Z6814,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z269,Z3849,Z7742,Z269⟩,⟨(R u20 Z1189 20),(R (R Z5027 u76 76) u102 102),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2181,(R Z6104 u82 82),Z2181,Z2181⟩,⟨(R u90 Z3006 90),(R Z6984 u94 94),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z455,Z4148,Z455,Z455⟩,⟨Z1427,Z5191,Z1427,Z1427⟩,⟨Z2367,(R (R Z6358 u88 88) u94 94),Z2367,Z2367⟩,⟨Z3195,(R (R Z7177 u82 82) u94 94),Z3195,Z3195⟩⟩,⟨⟨Z708,(R Z4597 u102 102),Z708,Z708⟩,⟨(R u100 Z1753 100),Z5662,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2610 49),Z6672,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3326,Z7299,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,Z3675,Z7606,Z88⟩,⟨(R u20 Z984 20),(R Z4906 u76 76),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2104,Z5890,Z2104,Z2104⟩,⟨(R Z2884 u40 40),Z6840,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u15 Z315 15),Z3885,Z7805,(R u15 Z315 15)⟩,⟨(R u90 Z1267 90),(R Z5048 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2236 u108 108),Z6158,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3056 127),Z7031,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4342,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1497 u94 94),Z5463,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2509 49),Z6412,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3226 u94 94),(R (R Z7211 u82 82) u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z742 79),Z4684,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,(R Z5720 u102 102),Z1817,Z1817⟩,⟨(R u100 Z2679 100),(R Z6734 u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3412,(R Z7349 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z139,Z3739,Z7663,Z139⟩,⟨(R u86 Z1052 86),(R Z4959 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2133,Z5992,Z2133,Z2133⟩,⟨(R u49 Z2927 49),Z6895,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z375 u40 40),Z4040,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1355,Z5124,Z1355,Z1355⟩,⟨Z2295,(R Z6196 u82 82),Z2295,Z2295⟩,⟨Z3108,(R Z7083 u88 88),Z3108,Z3108⟩⟩,⟨⟨Z618,Z4450,Z618,Z618⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5494,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2531 113),(R Z6496 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3255 127),(R Z7236 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4740 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1885,Z5744,Z1885,Z1885⟩,⟨(R u113 Z2733 113),(R Z6758 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3489,(R Z7434 u94 94),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3510,(R Z7491 u88 88),(R u1 Z4 1)⟩,⟨(R u15 Z764 15),(R Z4746 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1911,Z5752,Z1911,Z1911⟩,⟨(R u113 Z2745 113),(R Z6765 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3760,(R Z7688 u94 94),(R u100 Z174 100)⟩,⟨Z1064,(R Z4980 u76 76),Z1064,Z1064⟩,⟨(R u44 Z2138 44),Z6017,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u113 Z2946 113),(R Z6907 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z380,(R Z4062 u76 76),Z380,Z380⟩,⟨Z1366,Z5136,Z1366,Z1366⟩,⟨(R Z2318 u47 47),(R Z6210 u82 82),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3119,(R Z7092 u88 88),Z3119,Z3119⟩⟩,⟨⟨Z643,Z4468,Z643,Z643⟩,⟨Z1618,Z5506,Z1618,Z1618⟩,⟨(R u113 Z2536 113),Z6536,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3260 127),(R (R Z7247 u82 82) u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3595,(R Z7523 u88 88),(R u65 Z25 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4812,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1944,(R Z5815 u102 102),Z1944,Z1944⟩,⟨(R Z2800 u102 102),(R Z6800 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3823,(R Z7722 u94 94),(R u65 Z233 65)⟩,⟨Z1155,(R Z5005 u76 76),Z1155,Z1155⟩,⟨Z2154,Z6070,Z2154,Z2154⟩,⟨(R Z2991 u26 26),(R Z6955 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4104 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1400,(R Z5164 u102 102),Z1400,Z1400⟩,⟨(R u48 Z2352 48),Z6264,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3164 127),Z7149,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z689,Z4528,Z689,Z689⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5632,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2568 113),Z6608,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3294 127),(R Z7271 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3637,(R Z7562 u88 88),(R u1 Z42 1)⟩,⟨(R u20 Z973 20),(R Z4875 u102 102),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2029,Z5851,Z2029,Z2029⟩,⟨Z2855,Z6820,Z2855,Z2855⟩⟩,⟨⟨(R u86 Z276 86),Z3866,Z7755,(R u86 Z276 86)⟩,⟨(R u20 Z1200 20),(R Z5034 u76 76),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R Z2186 u108 108),Z6118,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u90 Z3011 90),Z6995,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z481,Z4172,Z481,Z481⟩,⟨Z1456,Z5443,Z1456,Z1456⟩,⟨Z2393,(R Z6378 u88 88),Z2393,Z2393⟩,⟨Z3200,(R Z7186 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z719,(R Z4615 u102 102),Z719,Z719⟩,⟨(R Z1787 u36 36),(R Z5679 u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2632 113),Z6704,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3357,(R Z7310 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3688,Z7622,(R u1 Z103 1)⟩,⟨(R u20 Z989 20),(R Z4913 u76 76),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2112,Z5960,Z2112,Z2112⟩,⟨Z2896,Z6847,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z334 79),Z3980,Z7839,(R u79 Z334 79)⟩,⟨(R u90 Z1318 90),(R Z5056 u76 76),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u48 (R u44 Z2243 44) 48),(R Z6170 u82 82),(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨Z3068,(R (R Z7039 u82 82) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z551 79),Z4362,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1516,(R Z5478 u102 102),Z1516,Z1516⟩,⟨(R u49 Z2515 49),Z6448,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3234 63),(R Z7218 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4704,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5726,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u100 Z2690 100),Z6742,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3434,Z7360,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3524,(R Z7504 u88 88),(R u1 Z8 1)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4753,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R Z1920 u102 102),(R Z5796 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2764,Z6775,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z195 1),Z3764,(R Z7694 u94 94),(R u1 Z195 1)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R Z4989 u76 76),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨Z2142,Z6028,Z2142,Z2142⟩,⟨(R u113 Z2955 113),(R Z6913 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4076 u76 76),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1375,Z5141,Z1375,Z1375⟩,⟨Z2328,(R Z6222 u82 82),Z2328,Z2328⟩,⟨(R Z3123 u108 108),Z7115,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4484,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1631,Z5591,Z1631,Z1631⟩,⟨(R u113 Z2540 113),Z6556,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3265 63),(R Z7253 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3604,(R Z7529 u88 88),(R u65 Z29 65)⟩,⟨Z935,(R Z4840 u102 102),Z935,Z935⟩,⟨(R Z1950 u40 40),Z5825,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 Z2820 63),(R Z6805 u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z244,Z3831,(R Z7730 u94 94),Z244⟩,⟨(R Z1176 u88 88),(R Z5010 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2168,Z6088,Z2168,Z2168⟩,⟨Z2997,Z6972,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z440 65),(R Z4116 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,Z5178,Z1404,Z1404⟩,⟨(R u48 Z2360 48),Z6284,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3177,Z7162,Z3177,Z3177⟩⟩,⟨⟨Z693,Z4536,Z693,Z693⟩,⟨Z1729,Z5651,Z1729,Z1729⟩,⟨(R u113 Z2573 113),Z6624,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R Z3316 u112 112),(R Z7288 u82 82),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,(R Z7566 u88 88),(R u65 Z62 65)⟩,⟨(R u20 Z977 20),Z4888,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5856,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2866,Z6826,Z2866,Z2866⟩⟩,⟨⟨(R u86 Z287 86),Z3875,Z7763,(R u86 Z287 86)⟩,⟨Z1248,(R Z5039 u76 76),Z1248,Z1248⟩,⟨(R u44 Z2192 44),(R Z6128 u94 94),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u63 Z3025 63),Z7000,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z485 u26 26),Z4186,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1471,(R Z5455 u102 102),Z1471,Z1471⟩,⟨(R Z2399 u102 102),(R Z6390 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3211,(R (R Z7202 u82 82) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R Z723 u94 94),Z4628,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u100 Z1797 100),Z5696,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2636 113),Z6719,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3380,(R Z7319 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3704,(R Z7640 u94 94),(R u65 Z117 65)⟩,⟨Z1023,(R Z4918 u76 76),Z1023,Z1023⟩,⟨Z2119,Z5968,Z2119,Z2119⟩,⟨(R Z2907 u88 88),Z6861,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z343 79),Z4002,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),Z5094,(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R u48 (R u44 Z2249 44) 48),(R (R Z6180 u82 82) u88 88),(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,⟨(R u44 Z3087 44),(R Z7043 u82 82),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R Z562 u76 76),Z4422,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5485,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2524 49),Z6460,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3248 127),(R Z7224 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4724,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5735,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u49 Z2707 49),(R (R Z6750 u82 82) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3456,Z7375,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3557,(R Z7510 u88 88),(R u1 Z15 1)⟩,⟨(R (R Z810 u76 76) u112 112),Z4765,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1930,(R Z5801 u102 102),Z1930,Z1930⟩,⟨(R Z2778 u22 22),Z6783,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u1 Z206 1),Z3773,(R Z7701 u94 94),(R u1 Z206 1)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R Z4995 u76 76),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨Z2146,Z6040,Z2146,Z2146⟩,⟨Z2965,Z6922,Z2965,Z2965⟩⟩,⟨⟨Z406,(R (R Z4088 u76 76) u102 102),Z406,Z406⟩,⟨Z1383,Z5146,Z1383,Z1383⟩,⟨Z2343,(R Z6230 u82 82),Z2343,Z2343⟩,⟨(R u63 Z3136 63),Z7129,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4504,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5603,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2544 49),Z6568,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3269 63),(R Z7257 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3616,(R Z7542 u88 88),(R u65 Z34 65)⟩,⟨Z963,Z4852,Z963,Z963⟩,⟨(R (R Z1998 u40 40) u47 47),Z5835,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u127 Z2837 127),Z6809,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z260,Z3845,Z7738,Z260⟩,⟨Z1181,(R (R Z5023 u76 76) u102 102),Z1181,Z1181⟩,⟨Z2172,Z6096,Z2172,Z2172⟩,⟨Z3003,Z6979,Z3003,Z3003⟩⟩,⟨⟨(R u65 Z449 65),Z4140,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u20 Z1414 20),Z5185,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u48 Z2364 48),(R Z6352 u88 88),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3186,Z7171,Z3186,Z3186⟩⟩,⟨⟨Z702,Z4550,Z702,Z702⟩,⟨(R Z1736 u36 36),Z5656,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2597 49),Z6668,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3323,(R Z7293 u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3668,Z7601,(R u65 Z68 65)⟩,⟨(R u20 Z981 20),Z4901,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z2089,Z5868,Z2089,Z2089⟩,⟨Z2881,(R Z6835 u94 94),Z2881,Z2881⟩⟩,⟨⟨(R u15 Z305 15),Z3880,Z7767,(R u15 Z305 15)⟩,⟨(R u90 Z1262 90),(R Z5044 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2229,Z6140,Z2229,Z2229⟩,⟨(R u127 Z3049 127),Z7012,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4326,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R Z1494 u94 94),Z5459,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6400 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3220,(R (R Z7206 u82 82) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z732 15),Z4662,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1801 100),(R Z5717 u102 102),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u20 Z2665 20),Z6729,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3397,Z7330,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,Z7649,(R u65 Z128 65)⟩,⟨(R Z1046 u22 22),(R Z4955 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2128,Z5980,Z2128,Z2128⟩,⟨(R u49 Z2920 49),Z6881,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z353,Z4020,Z353,Z353⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),Z5101,(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨(R u44 Z2258 44),(R Z6188 u82 82),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3099,(R Z7052 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u44 Z581 44),(R Z4434 u102 102),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5491,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2528 113),Z6484,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3252 127),(R Z7230 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4736 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1874,Z5740,Z1874,Z1874⟩,⟨(R u113 Z2727 113),(R Z6754 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3465,Z7395,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R (R Z7514 u88 88) u94 94),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4806,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1934,(R Z5806 u102 102),Z1934,Z1934⟩,⟨Z2790,(R (R Z6795 u88 88) u94 94),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z225 65),Z3810,(R Z7708 u94 94),(R u65 Z225 65)⟩,⟨Z1142,(R Z5000 u76 76),Z1142,Z1142⟩,⟨(R u44 Z2150 44),Z6052,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2987 u26 26),(R Z6949 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4095 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1392,(R Z5159 u102 102),Z1392,Z1392⟩,⟨Z2348,Z6244,Z2348,Z2348⟩,⟨(R u127 Z3153 127),Z7135,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z677,(R Z4518 u102 102),Z677,Z677⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5618 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2548 49),Z6589,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3273 63),(R Z7266 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R Z7554 u88 88),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),(R Z4869 u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2004 104),Z5841,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2847 127),Z6815,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z270 u22 22),Z3854,Z7744,(R Z270 u22 22)⟩,⟨Z1190,(R (R Z5028 u76 76) u102 102),Z1190,Z1190⟩,⟨Z2182,Z6108,Z2182,Z2182⟩,⟨(R u90 Z3007 90),(R Z6989 u94 94),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z459,(R Z4154 u102 102),Z459,Z459⟩,⟨(R u90 Z1433 90),Z5192,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2368,(R Z6362 u88 88),Z2368,Z2368⟩,⟨Z3196,(R Z7178 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z710,(R Z4600 u102 102),Z710,Z710⟩,⟨(R Z1763 u102 102),(R Z5673 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2621 113),Z6692,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3327,Z7305,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,Z7609,(R u1 Z91 1)⟩,⟨(R u20 Z985 20),(R Z4908 u76 76),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2105,Z5894,Z2105,Z2105⟩,⟨(R Z2885 u40 40),Z6842,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u15 Z318 15),Z3886,Z7806,(R u15 Z318 15)⟩,⟨(R u90 Z1268 90),(R Z5049 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2237 u108 108),Z6160,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3057 127),Z7032,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z512,Z4348,Z512,Z512⟩,⟨Z1499,(R Z5473 u102 102),Z1499,Z1499⟩,⟨(R u49 Z2510 49),Z6416,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3227 u94 94),(R (R Z7212 u82 82) u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z743 79),Z4686,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5722 u102 102),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u100 Z2681 100),Z6735,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3413,(R Z7350 u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z141,Z3741,Z7665,Z141⟩,⟨(R u86 Z1053 86),(R Z4960 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2134,Z5996,Z2134,Z2134⟩,⟨(R u49 Z2930 49),(R Z6901 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z376 u40 40),Z4044,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1356,Z5125,Z1356,Z1356⟩,⟨Z2300,(R Z6198 u82 82),Z2300,Z2300⟩,⟨Z3110,(R (R Z7084 u88 88) u94 94),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z619 15),Z4458,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5496,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2532 113),(R Z6497 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3256 127),(R Z7237 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4742 u76 76) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1893,Z5745,Z1893,Z1893⟩,⟨(R u113 Z2738 113),(R Z6760 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3491,(R Z7440 u94 94),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,(R Z7498 u88 88),(R u1 Z5 1)⟩,⟨(R u48 (R u15 Z765 15) 48),(R Z4748 u76 76),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1917,(R Z5789 u102 102),Z1917,Z1917⟩,⟨Z2750,Z6767,Z2750,Z2750⟩⟩,⟨⟨(R u100 Z180 100),Z3761,(R Z7689 u94 94),(R u100 Z180 100)⟩,⟨Z1075,(R (R Z4982 u76 76) u102 102),Z1075,Z1075⟩,⟨(R u44 Z2139 44),Z6018,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u113 Z2947 113),(R Z6908 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4064 u76 76),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1369,Z5137,Z1369,Z1369⟩,⟨(R Z2319 u47 47),(R Z6212 u82 82),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3120 u108 108),(R Z7093 u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4470,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1628,Z5507,Z1628,Z1628⟩,⟨(R u113 Z2537 113),Z6540,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3261 127),(R Z7248 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3596,(R Z7525 u88 88),(R u65 Z26 65)⟩,⟨Z917,Z4831,Z917,Z917⟩,⟨(R Z1945 u40 40),(R Z5816 u102 102),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2806,(R Z6802 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z237 65),Z3826,(R Z7727 u94 94),(R u65 Z237 65)⟩,⟨Z1167,(R Z5006 u76 76),Z1167,Z1167⟩,⟨Z2155,Z6072,Z2155,Z2155⟩,⟨Z2992,(R Z6956 u88 88),Z2992,Z2992⟩⟩,⟨⟨Z429,(R Z4110 u76 76),Z429,Z429⟩,⟨Z1401,Z5173,Z1401,Z1401⟩,⟨Z2357,Z6272,Z2357,Z2357⟩,⟨(R u127 Z3165 127),Z7150,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z690,Z4529,Z690,Z690⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5635,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2569 113),Z6616,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3295 127),(R Z7280 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,(R Z7563 u88 88),(R u1 Z43 1)⟩,⟨(R u20 Z974 20),Z4883,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5852,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2859,Z6821,Z2859,Z2859⟩⟩,⟨⟨(R u86 Z281 86),Z3868,Z7756,(R u86 Z281 86)⟩,⟨(R u20 Z1201 20),(R Z5035 u76 76),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R Z2188 u108 108),Z6120,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3012,Z6997,Z3012,Z3012⟩⟩,⟨⟨(R Z482 u26 26),Z4178,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1464,(R Z5445 u102 102),Z1464,Z1464⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6380 u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3201,(R (R Z7188 u82 82) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R Z720 u94 94),(R Z4616 u102 102),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1788 u36 36),Z5690,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2633 113),Z6708,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3359,(R Z7312 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3697,Z7627,(R u1 Z104 1)⟩,⟨(R u20 Z990 20),(R Z4914 u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2113,(R Z5962 u82 82),Z2113,Z2113⟩,⟨(R u104 Z2897 104),Z6853,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u79 Z335 79),Z3990,Z7849,(R u79 Z335 79)⟩,⟨(R u90 Z1324 90),Z5090,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u44 Z2245 44),(R Z6172 u82 82),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3071,(R Z7040 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z555 79),Z4364,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5479 u102 102),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2518 49),Z6454,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3238 63),(R Z7219 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4706,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1854 100),Z5730,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2695 u84 84),Z6745,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3446,Z7371,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3536,(R Z7506 u88 88),(R u1 Z9 1)⟩,⟨(R u79 Z786 79),Z4756,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1922 u102 102),(R Z5797 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2767,Z6776,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z199 1),Z3765,(R Z7695 u94 94),(R u1 Z199 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z4990 u76 76),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2143,Z6030,Z2143,Z2143⟩,⟨(R u113 Z2956 113),(R Z6914 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4078 u76 76),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1376,Z5142,Z1376,Z1376⟩,⟨Z2329,(R Z6224 u82 82),Z2329,Z2329⟩,⟨Z3124,(R Z7119 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z656 79),Z4492,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1653 u88 88) u94 94),Z5596,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2541,Z6560,Z2541,Z2541⟩,⟨(R u63 Z3266 63),(R Z7254 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,(R Z7530 u88 88),(R u65 Z30 65)⟩,⟨Z960,Z4843,Z960,Z960⟩,⟨Z1977,Z5826,Z1977,Z1977⟩,⟨(R u63 Z2824 63),Z6806,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z247,Z3832,(R Z7731 u94 94),Z247⟩,⟨(R Z1177 u88 88),(R Z5011 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2169,Z6090,Z2169,Z2169⟩,⟨(R u90 Z2998 90),Z6974,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4120 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u20 Z1411 20),Z5180,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u48 Z2361 48),Z6288,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3182,Z7167,Z3182,Z3182⟩⟩,⟨⟨Z694,Z4542,Z694,Z694⟩,⟨(R Z1733 u36 36),Z5652,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2575 113),Z6628,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3317,(R Z7290 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3647,(R Z7584 u94 94),(R u65 Z63 65)⟩,⟨(R u20 Z978 20),Z4891,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z5860,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨Z2872,Z6827,Z2872,Z2872⟩⟩,⟨⟨(R u86 Z290 86),Z3876,Z7764,(R u86 Z290 86)⟩,⟨(R Z1256 u26 26),(R Z5040 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u44 Z2193 44),Z6132,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u63 Z3036 63),Z7001,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4188,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1490,Z5456,Z1490,Z1490⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6392 u88 88),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3214,(R (R Z7203 u82 82) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z726 15),Z4644,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1798 100),Z5705,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2645,Z6721,Z2645,Z2645⟩,⟨Z3392,(R Z7321 u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3706,(R Z7642 u94 94),(R u65 Z118 65)⟩,⟨Z1037,(R Z4919 u76 76),Z1037,Z1037⟩,⟨Z2121,Z5972,Z2121,Z2121⟩,⟨Z2912,Z6871,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z344 79),Z4004,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R u90 Z1337 90) u94 94),Z5095,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R u44 Z2252 44),(R Z6182 u82 82),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u44 Z3088 44),(R Z7044 u82 82),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u44 Z569 44),Z4424,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1553,Z5486,Z1553,Z1553⟩,⟨(R u113 Z2525 113),Z6470,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3249 127),(R Z7226 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4728,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5736,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u49 Z2712 49),(R Z6751 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3458,Z7376,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3559,(R Z7511 u88 88),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4767,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1931,(R Z5802 u102 102),Z1931,Z1931⟩,⟨Z2781,Z6790,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z211 1),Z3774,(R Z7702 u94 94),(R u1 Z211 1)⟩,⟨Z1129,(R Z4996 u76 76),Z1129,Z1129⟩,⟨(R u44 Z2147 44),Z6042,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2971,Z6929,Z2971,Z2971⟩⟩,⟨⟨(R u1 Z408 1),(R Z4092 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1388,Z5147,Z1388,Z1388⟩,⟨Z2344,(R Z6232 u82 82),Z2344,Z2344⟩,⟨(R u63 Z3140 63),Z7131,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4508,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1657 u88 88),Z5605,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2545 49),Z6572,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7259 u82 82),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨Z35,Z3617,(R Z7543 u88 88),Z35⟩,⟨(R Z964 u84 84),Z4856,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1999 u40 40) u47 47),Z5837,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u127 Z2840 127),Z6810,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z262,Z3847,Z7739,Z262⟩,⟨(R u20 Z1187 20),(R (R Z5024 u76 76) u102 102),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2179,Z6100,Z2179,Z2179⟩,⟨(R u90 Z3004 90),Z6980,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z450 65),Z4142,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1421 90),Z5186,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2365,(R Z6354 u88 88),Z2365,Z2365⟩,⟨Z3192,(R (R Z7174 u82 82) u88 88),Z3192,Z3192⟩⟩,⟨⟨Z704,Z4552,Z704,Z704⟩,⟨Z1737,Z5660,Z1737,Z1737⟩,⟨(R u49 Z2598 49),Z6669,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3324,(R Z7296 u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3671,Z7602,(R u65 Z70 65)⟩,⟨(R u20 Z982 20),Z4902,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2095,Z5872,Z2095,Z2095⟩,⟨(R Z2882 u40 40),(R Z6836 u94 94),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u15 Z308 15),Z3881,Z7768,(R u15 Z308 15)⟩,⟨(R u90 Z1264 90),(R Z5045 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2230,Z6148,Z2230,Z2230⟩,⟨(R u127 Z3050 127),Z7014,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4328,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R Z1495 u94 94),Z5461,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u48 (R u44 Z2467 44) 48),Z6402,(R u48 (R u44 Z2467 44) 48),(R u48 (R u44 Z2467 44) 48)⟩,⟨Z3224,(R (R Z7207 u82 82) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z735 15),Z4668,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1808,(R Z5718 u102 102),Z1808,Z1808⟩,⟨(R Z2668 u36 36),(R Z6731 u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3399,Z7340,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3737,Z7650,(R u65 Z129 65)⟩,⟨(R Z1048 u22 22),(R (R Z4957 u76 76) u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2130,Z5982,Z2130,Z2130⟩,⟨(R u49 Z2921 49),Z6882,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z354,Z4028,Z354,Z354⟩,⟨Z1341,(R Z5118 u102 102),Z1341,Z1341⟩,⟨(R u48 (R u44 Z2261 44) 48),(R (R Z6190 u82 82) u94 94),(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,⟨Z3101,(R Z7054 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u44 Z585 44),Z4440,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5492,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2529 113),Z6490,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3253 127),(R Z7234 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4738 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1875,Z5741,Z1875,Z1875⟩,⟨(R u113 Z2731 113),(R Z6755 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3467,(R (R Z7400 u88 88) u94 94),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,(R (R Z7518 u88 88) u94 94),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4807,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1941,(R Z5809 u102 102),Z1941,Z1941⟩,⟨(R u86 Z2792 86),(R Z6796 u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u65 Z226 65),Z3811,(R Z7710 u94 94),(R u65 Z226 65)⟩,⟨Z1151,(R Z5001 u76 76),Z1151,Z1151⟩,⟨(R u44 Z2151 44),Z6062,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2988 u26 26),(R Z6950 u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4096 u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1393,(R Z5160 u102 102),Z1393,Z1393⟩,⟨(R u48 Z2349 48),Z6248,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3154 127),Z7136,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z679,(R Z4520 u102 102),Z679,Z679⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5622 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2549 49),Z6592,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7268 u82 82),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R Z7555 u88 88),(R u1 Z39 1)⟩,⟨Z969,(R Z4870 u102 102),Z969,Z969⟩,⟨(R u104 Z2006 104),Z5842,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2849 127),Z6817,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z272 u22 22),Z3860,Z7745,(R Z272 u22 22)⟩,⟨Z1191,(R Z5029 u76 76),Z1191,Z1191⟩,⟨(R Z2183 u108 108),Z6110,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3008,(R Z6990 u94 94),Z3008,Z3008⟩⟩,⟨⟨Z470,Z4160,Z470,Z470⟩,⟨(R (R Z1445 u76 76) u84 84),Z5432,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2380,(R Z6364 u88 88),Z2380,Z2380⟩,⟨Z3197,(R Z7180 u82 82),Z3197,Z3197⟩⟩,⟨⟨Z712,(R Z4602 u102 102),Z712,Z712⟩,⟨Z1765,(R Z5674 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2622 113),Z6693,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3335,(R Z7307 u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3682,Z7611,(R u1 Z92 1)⟩,⟨(R u20 Z986 20),(R Z4909 u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2107,Z5922,Z2107,Z2107⟩,⟨Z2886,Z6844,Z2886,Z2886⟩⟩,⟨⟨(R u15 Z320 15),Z3930,Z7812,(R u15 Z320 15)⟩,⟨(R u90 Z1271 90),(R Z5050 u76 76),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2238 u108 108),Z6162,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3061 127),Z7033,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4350,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1503,(R Z5474 u102 102),Z1503,Z1503⟩,⟨(R u49 Z2511 49),Z6428,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3228 u94 94),(R (R Z7213 u82 82) u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z744 79),Z4688,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1847 100),(R Z5723 u102 102),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2684,Z6736,Z2684,Z2684⟩,⟨Z3417,(R Z7352 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3756,Z7675,(R u20 Z147 20)⟩,⟨(R u86 Z1057 86),(R Z4963 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2135,Z6000,Z2135,Z2135⟩,⟨(R u49 Z2932 49),(R (R Z6903 u82 82) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z377 u40 40),Z4046,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1362,(R Z5129 u102 102),Z1362,Z1362⟩,⟨Z2313,(R Z6200 u82 82),Z2313,Z2313⟩,⟨Z3112,(R Z7085 u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z621 15),Z4460,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5497,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2533 113),(R Z6500 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3257 127),(R (R Z7238 u82 82) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4743 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1894,Z5746,Z1894,Z1894⟩,⟨(R u113 Z2739 113),(R Z6761 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3493,(R Z7443 u94 94),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3521,(R (R Z7501 u88 88) u94 94),(R u1 Z6 1)⟩,⟨(R u15 Z766 15),(R Z4749 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1918 u102 102),(R Z5790 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2753,(R Z6768 u94 94),Z2753,Z2753⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3762,(R Z7691 u94 94),(R (R Z188 u76 76) u84 84)⟩,⟨(R u86 Z1112 86),(R Z4984 u76 76),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u44 Z2140 44),Z6020,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u113 Z2952 113),(R Z6909 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4072 u76 76),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1370,(R Z5139 u102 102),Z1370,Z1370⟩,⟨Z2326,(R Z6218 u82 82),Z2326,Z2326⟩,⟨(R Z3121 u108 108),(R Z7094 u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z646 79),Z4472,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1629,Z5508,Z1629,Z1629⟩,⟨(R u113 Z2538 113),Z6545,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3263 127),(R Z7249 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3601,(R Z7527 u88 88),(R u65 Z27 65)⟩,⟨(R u20 Z922 20),Z4836,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1946 u40 40),Z5817,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u63 Z2814 63),(R Z6803 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3829,(R Z7728 u94 94),(R u65 Z238 65)⟩,⟨Z1168,(R Z5007 u76 76),Z1168,Z1168⟩,⟨Z2156,Z6080,Z2156,Z2156⟩,⟨Z2994,(R Z6957 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z434 65),(R Z4112 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1402 20),Z5175,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2358,Z6280,Z2358,Z2358⟩,⟨(R u127 Z3166 127),Z7159,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z691,Z4532,Z691,Z691⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5636,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2570 113),Z6618,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3297 127),(R Z7282 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R Z7564 u88 88),(R u1 Z44 1)⟩,⟨(R u20 Z975 20),Z4886,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z5854,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2860,Z6823,Z2860,Z2860⟩⟩,⟨⟨Z284,Z3873,Z7757,Z284⟩,⟨Z1202,(R Z5036 u76 76),Z1202,Z1202⟩,⟨Z2189,Z6122,Z2189,Z2189⟩,⟨Z3018,Z6998,Z3018,Z3018⟩⟩,⟨⟨(R Z483 u26 26),Z4180,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1465,Z5447,Z1465,Z1465⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6386 u88 88),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3208,(R (R Z7191 u82 82) u94 94),Z3208,Z3208⟩⟩,⟨⟨(R Z721 u94 94),(R Z4618 u102 102),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1789 u36 36),Z5692,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2634 113),(R Z6714 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3375,(R Z7316 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3699,Z7629,(R u65 Z115 65)⟩,⟨(R u20 Z992 20),(R Z4915 u76 76),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z2115,(R Z5964 u82 82),Z2115,Z2115⟩,⟨(R u104 Z2899 104),Z6859,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u79 Z340 79),Z3992,Z7850,(R u79 Z340 79)⟩,⟨(R u90 Z1330 90),Z5091,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u44 Z2246 44),(R Z6174 u82 82),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u44 Z3083 44),(R Z7041 u82 82),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u79 Z556 79),Z4366,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5480 u102 102),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2520 49),Z6456,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3241 63),(R Z7221 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4708,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5731,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2700,Z6747,Z2700,Z2700⟩,⟨Z3451,Z7373,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3542,(R Z7508 u88 88),(R u1 Z10 1)⟩,⟨(R u79 Z787 79),Z4757,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1923,(R Z5799 u102 102),Z1923,Z1923⟩,⟨(R Z2775 u22 22),Z6777,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z200 1),Z3767,(R Z7696 u94 94),(R u1 Z200 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),(R Z4991 u76 76),(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨Z2144,(R Z6034 u82 82),Z2144,Z2144⟩,⟨(R u113 Z2958 113),(R Z6915 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4080 u76 76),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1381,Z5143,Z1381,Z1381⟩,⟨Z2339,(R Z6226 u82 82),Z2339,Z2339⟩,⟨(R u63 Z3127 63),(R Z7125 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4496,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5599 u102 102),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u49 Z2542 49),Z6564,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7255 u82 82),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,(R Z7536 u88 88),(R u65 Z31 65)⟩,⟨Z961,Z4848,Z961,Z961⟩,⟨Z1989,Z5827,Z1989,Z1989⟩,⟨(R u63 Z2826 63),(R Z6807 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z249,Z3842,Z7733,Z249⟩,⟨(R Z1179 u88 88),(R (R Z5021 u76 76) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2170,Z6092,Z2170,Z2170⟩,⟨(R u90 Z3001 90),Z6976,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u65 Z446 65),Z4130,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1412 20),Z5181,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u48 Z2362 48),Z6292,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3184,Z7168,Z3184,Z3184⟩⟩,⟨⟨Z695,Z4544,Z695,Z695⟩,⟨(R Z1734 u36 36),(R Z5654 u102 102),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2593 u82 82),Z6660,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3318,(R Z7291 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,Z7594,(R u65 Z65 65)⟩,⟨(R u20 Z979 20),Z4892,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2083,Z5861,Z2083,Z2083⟩,⟨Z2874,Z6828,Z2874,Z2874⟩⟩,⟨⟨(R Z295 u102 102),Z3878,Z7765,(R Z295 u102 102)⟩,⟨(R Z1259 u26 26),(R Z5041 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 Z2197 44),Z6136,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3037 63),Z7007,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z492,Z4318,Z492,Z492⟩,⟨Z1491,Z5457,Z1491,Z1491⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6396 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3215,(R (R (R Z7204 u82 82) u88 88) u94 94),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z727 15),Z4648,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1799 100),Z5706,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2647,Z6723,Z2647,Z2647⟩,⟨Z3394,Z7322,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3726,Z7644,(R u65 Z126 65)⟩,⟨(R Z1044 u22 22),(R Z4920 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2122,(R Z5974 u88 88),Z2122,Z2122⟩,⟨(R u49 Z2914 49),Z6873,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z346 79),Z4006,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5099,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u48 (R u44 Z2254 44) 48),(R Z6184 u82 82),(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,⟨(R u44 Z3091 44),(R Z7047 u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u44 Z578 44),Z4426,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5487,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2526 113),Z6472,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3250 127),(R (R Z7227 u82 82) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4732,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1871,Z5737,Z1871,Z1871⟩,⟨(R u49 Z2717 49),(R Z6752 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3460,Z7392,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3560,(R (R Z7512 u88 88) u94 94),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4802,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1932,(R Z5804 u102 102),Z1932,Z1932⟩,⟨(R u86 Z2783 86),(R Z6793 u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u1 Z213 1),Z3793,(R Z7704 u94 94),(R u1 Z213 1)⟩,⟨Z1130,(R Z4997 u76 76),Z1130,Z1130⟩,⟨(R u44 Z2148 44),(R Z6048 u88 88),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2977,(R Z6947 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z411 1),(R Z4093 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1389,(R Z5157 u102 102),Z1389,Z1389⟩,⟨Z2345,Z6236,Z2345,Z2345⟩,⟨(R u127 Z3151 127),Z7133,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z669,Z4510,Z669,Z669⟩,⟨Z1659,Z5606,Z1659,Z1659⟩,⟨(R u49 Z2546 49),Z6580,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3271 63),(R Z7262 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,(R Z7544 u88 88),(R u1 Z36 1)⟩,⟨(R Z965 u84 84),Z4857,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z2001 u40 40) u47 47),Z5838,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u127 Z2841 127),Z6812,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3848,Z7740,(R Z268 u22 22)⟩,⟨(R u20 Z1188 20),(R (R Z5026 u76 76) u102 102),(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z2180,(R Z6102 u82 82),Z2180,Z2180⟩,⟨Z3005,(R Z6982 u94 94),Z3005,Z3005⟩⟩,⟨⟨(R u65 Z452 65),Z4146,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1424 90),Z5190,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2366,(R Z6356 u88 88),Z2366,Z2366⟩,⟨Z3194,(R Z7176 u82 82),Z3194,Z3194⟩⟩,⟨⟨Z706,(R Z4593 u102 102),Z706,Z706⟩,⟨(R u100 Z1752 100),Z5661,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2606 49),Z6670,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3325,Z7297,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3672,Z7604,(R Z87 u82 82)⟩,⟨(R u20 Z983 20),Z4903,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2096,(R Z5886 u82 82),Z2096,Z2096⟩,⟨(R Z2883 u40 40),(R Z6838 u94 94),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u15 Z309 15),Z3884,Z7774,(R u15 Z309 15)⟩,⟨(R u90 Z1265 90),(R Z5046 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2231,Z6156,Z2231,Z2231⟩,⟨(R u127 Z3051 127),Z7025,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4334 u102 102),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1496 u94 94),Z5462,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z6404,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R Z3225 u94 94),(R (R Z7209 u82 82) u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4676,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1809,(R Z5719 u102 102),Z1809,Z1809⟩,⟨Z2678,Z6732,Z2678,Z2678⟩,⟨Z3403,(R Z7343 u94 94),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3738,Z7651,(R u65 Z130 65)⟩,⟨(R u86 Z1051 86),(R Z4958 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2131,Z5984,Z2131,Z2131⟩,⟨(R u49 Z2926 49),(R Z6887 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z365,Z4032,Z365,Z365⟩,⟨Z1350,Z5120,Z1350,Z1350⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z6194 u82 82),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3106,Z7066,Z3106,Z3106⟩⟩,⟨⟨Z586,Z4448,Z586,Z586⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5493,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2530 113),Z6492,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3254 127),(R Z7235 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z758,(R Z4739 u76 76),Z758,Z758⟩,⟨Z1879,Z5742,Z1879,Z1879⟩,⟨(R u113 Z2732 113),(R Z6756 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3488,(R Z7412 u94 94),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,(R (R Z7519 u88 88) u94 94),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4810,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1942,(R Z5810 u102 102),Z1942,Z1942⟩,⟨(R u86 Z2794 86),(R Z6797 u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u65 Z227 65),Z3813,(R Z7719 u94 94),(R u65 Z227 65)⟩,⟨Z1153,(R (R Z5003 u76 76) u102 102),Z1153,Z1153⟩,⟨(R u44 Z2152 44),Z6064,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z2989 u26 26),(R Z6951 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4098 u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1394,(R Z5162 u102 102),Z1394,Z1394⟩,⟨(R u48 Z2350 48),Z6256,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3162 127),Z7146,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z683,Z4522,Z683,Z683⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5623 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2550 49),Z6596,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3291 127),(R Z7269 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,(R Z7556 u88 88),(R u1 Z40 1)⟩,⟨(R u20 Z971 20),(R Z4873 u102 102),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u104 Z2007 104),Z5845,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2850 127),(R Z6818 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z273 u22 22),Z3861,Z7746,(R Z273 u22 22)⟩,⟨Z1192,(R Z5030 u76 76),Z1192,Z1192⟩,⟨(R Z2184 u108 108),(R Z6114 u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u90 Z3009 90),Z6992,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z472,Z4168,Z472,Z472⟩,⟨Z1447,Z5436,Z1447,Z1447⟩,⟨Z2381,(R Z6368 u88 88),Z2381,Z2381⟩,⟨Z3198,(R Z7184 u82 82),Z3198,Z3198⟩⟩,⟨⟨Z715,(R Z4610 u102 102),Z715,Z715⟩,⟨Z1783,(R Z5677 u102 102),Z1783,Z1783⟩,⟨(R u113 Z2623 113),Z6696,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3341,(R Z7308 u88 88),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3684,Z7619,(R u1 Z100 1)⟩,⟨(R u20 Z987 20),(R Z4910 u76 76),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z2108,Z5942,Z2108,Z2108⟩,⟨(R u104 Z2888 104),Z6845,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u79 Z328 79),(R Z3976 u76 76),Z7813,(R u79 Z328 79)⟩,⟨Z1287,(R Z5054 u76 76),Z1287,Z1287⟩,⟨(R Z2240 u108 108),Z6164,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3062 127),Z7034,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4358,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1504,(R Z5475 u102 102),Z1504,Z1504⟩,⟨(R u49 Z2512 49),Z6436,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R Z3229 u94 94),(R (R Z7214 u82 82) u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z745 79),Z4692,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1848 100),(R Z5724 u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2685 100),(R Z6737 u94 94),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3418,Z7354,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3758,Z7682,(R u20 Z158 20)⟩,⟨(R u86 Z1058 86),(R Z4964 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2136,Z6008,Z2136,Z2136⟩,⟨(R u113 Z2940 113),(R Z6904 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z378 u40 40),Z4048,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1363,Z5131,Z1363,Z1363⟩,⟨(R Z2316 u47 47),(R Z6202 u82 82),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3115,(R Z7087 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z622 15),Z4464,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1606,Z5498,Z1606,Z1606⟩,⟨(R u113 Z2534 113),(R Z6512 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3258 127),(R (R Z7244 u82 82) u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4744 u76 76),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1896,Z5750,Z1896,Z1896⟩,⟨(R u113 Z2743 113),(R Z6762 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3495,Z7458,Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35741 ok35741)

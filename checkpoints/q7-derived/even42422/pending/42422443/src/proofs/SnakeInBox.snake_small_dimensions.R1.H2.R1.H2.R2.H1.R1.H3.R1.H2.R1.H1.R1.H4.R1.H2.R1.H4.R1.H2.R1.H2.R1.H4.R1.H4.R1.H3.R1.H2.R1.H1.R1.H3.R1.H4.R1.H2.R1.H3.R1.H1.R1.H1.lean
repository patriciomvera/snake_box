import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s35020 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391773) (lf 57349) (lf 57349)) (node (lf 1315106069458231330) (lf 1080966176089964602) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1630279) (lf 8855419032465845207080) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 8560117987306438590472) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 3162443) (lf 9597722763) (lf 9597722763)) (node (lf 102816082649227) (lf 138551552344160) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532717199) (lf 927841584031531062) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722499121) (lf 120952453464100) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10537312403) (lf 3342709) (lf 10537312403) (lf 10537312403)) (node (lf 134153036513428) (lf 119852807815184) (lf 134153036513428) (lf 134153036513428)) (node (lf 16443482325) (lf 1080981565829988424) (lf 16443482325) (lf 16443482325)) (node (lf 16577781975) (lf 16375513136) (lf 16577781975) (lf 16577781975))) (node (node (lf 85835946946058649289785356) (lf 107212853477404) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 102816351084699) (lf 954848889352650780) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053766813) (lf 14966734898) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609204125884) (lf 127558113624156) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 1204363) (lf 3211559) (lf 1204363) (lf 1204363)) (node (lf 127005338427527) (lf 1080971125838446656) (lf 127005338427527) (lf 127005338427527)) (node (lf 8486466157489704943750) (lf 8855256906177794457646) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835915945) (lf 1044909887589253128) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1171471) (lf 3227987) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 783718697226534928) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62127843434513) (lf 864793389479493690) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679251) (lf 990906273405468708) (lf 7852679251) (lf 7852679251))) (node (node (lf 1237139) (lf 3539325) (lf 1237139) (lf 1237139)) (node (lf 135802102669463) (lf 136347495694352) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 1117009263874277460) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775456441) (lf 114361155321906) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 121508719730837) (lf 963877533915988008) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953559227) (lf 8043564134837543878696) (lf 12953559227) (lf 12953559227)) (node (lf 12987084341976450695248) (lf 13959299135) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 2056439))) (node (node (node (lf 81373256810629) (lf 3277107) (lf 81373256810629) (lf 81373256810629)) (node (lf 57728185999399) (lf 954876383787122766) (lf 57728185999399) (lf 57728185999399)) (node (lf 120410416439435) (lf 9298023799943902789678) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943787) (lf 9932406804) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398537) (lf 3178845) (lf 44533509398537) (lf 44533509398537)) (node (lf 62125695639569) (lf 927837185984806928) (lf 62125695639569) (lf 62125695639569)) (node (lf 16107839694) (lf 981890277923422272) (lf 16107839694) (lf 16107839694)) (node (lf 2007157) (lf 115459861659686) (lf 2007157) (lf 2007157))) (node (node (lf 12416458901) (lf 107214061027344) (lf 12416458901) (lf 12416458901)) (node (lf 12953526455) (lf 9297915703657241051164) (lf 12953526455) (lf 12953526455)) (node (lf 138003407855819) (lf 105015306608690) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599027) (lf 134152767569976) (lf 16980599027) (lf 16980599027))) (node (node (lf 778263) (lf 954870335063883822) (lf 778263) (lf 778263)) (node (lf 2072765) (lf 7822257249148155150376) (lf 2072765) (lf 2072765)) (node (lf 1990887) (lf 1826924) (lf 1990887) (lf 1990887)) (lf 8657969249))) (node (node (node (lf 22541129293831) (lf 3440961) (lf 22541129293831) (lf 22541129293831)) (node (lf 101166412513416) (lf 981902379597906006) (lf 101166412513416) (lf 101166412513416)) (node (lf 1495254455284219916) (lf 981880382721572910) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 16175194347) (lf 127553281785876) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013707411) (lf 3211625) (lf 12013707411) (lf 12013707411)) (node (lf 16308920467) (lf 864793387331960848) (lf 16308920467) (lf 16308920467)) (node (lf 8043744303020015894674) (lf 981890278326222912) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664461525) (lf 127554758180906) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 6107389979) (lf 131954482479120) (lf 6107389979) (lf 6107389979)) (node (lf 16711688377) (lf 7822257242551085383708) (lf 16711688377) (lf 16711688377)) (node (lf 8389369947) (lf 105015708942372) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672658419804) (lf 134153707094086) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 4362346525) (lf 963877534855512118) (lf 4362346525) (lf 4362346525)) (node (lf 96718788228421268288241712) (lf 954855485617012776) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16376463589) (lf 747672308155727880) (lf 16376463589) (lf 16376463589)) (lf 3482023)))) (node (node (node (node (lf 155655) (lf 3359007) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 105557948629027) (lf 1368103) (lf 1368103)) (node (lf 47833655336967) (lf 1116985074618466344) (lf 47833655336967) (lf 47833655336967)) (node (lf 66527500755017) (lf 111059801817096) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11476787339) (lf 3375437) (lf 11476787339) (lf 11476787339)) (node (lf 1540266) (lf 1135043458626453624) (lf 1540266) (lf 1540266)) (node (lf 8781650092566125265038) (lf 1116992771199664182) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225898279995991998988336) (lf 936849882931986468) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10537312389) (lf 3424633) (lf 10537312389) (lf 10537312389)) (node (lf 31339772796951) (lf 138546787188752) (lf 31339772796951) (lf 31339772796951)) (node (lf 1761367) (lf 136347495694408) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 990906273405468720) (lf 2039929) (lf 2039929))) (node (node (lf 86322065875085) (lf 878297596123529256) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227824150620029082) (lf 981870487116922908) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1135028616763703452) (lf 14966784056) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1007735) (lf 134155988795496) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1597587) (lf 3162411) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 113262784528456) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874249) (lf 837765193034842158) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803241) (lf 9395634188) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5301739535) (lf 3375445) (lf 5301739535) (lf 5301739535)) (node (lf 1071961176664260774) (lf 92363808899088) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7584096337) (lf 1116994970222919738) (lf 7584096337) (lf 7584096337)) (node (lf 8255332403) (lf 828753594659766310) (lf 8255332403) (lf 8255332403))) (node (node (lf 12282159251) (lf 3441023) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 1135043453861691408) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2040023) (lf 981902372954128470) (lf 2040023) (lf 2040023)) (node (lf 16712114409) (lf 11946262578) (lf 16712114409) (lf 16712114409))) (node (node (lf 8117414157133615939732) (lf 1080971124227833896) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685107357) (lf 9297942731852075089960) (lf 12685107357) (lf 12685107357)) (node (lf 12987084341976450596896) (lf 14093639762) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 2023615))) (node (node (node (lf 4765048839) (lf 3522871) (lf 4765048839) (lf 4765048839)) (node (lf 57727649128485) (lf 113262784675918) (lf 57727649128485) (lf 57727649128485)) (node (lf 1053962173196812426) (lf 1080959575597318190) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1126030764498567338) (lf 801722100888240148) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 82209907429036952849072136) (lf 3408225) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11216124835161333628944) (lf 1080959575597105168) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 63227757764691) (lf 1135012667535720512) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727597867093) (lf 7674737338654227218470) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1515669) (lf 107214866432016) (lf 1515669) (lf 1515669)) (node (lf 106115288719529) (lf 7822203199355556839452) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956933029675210) (lf 12818907144) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 114361826410556) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319055) (lf 107214061436974) (lf 1319055) (lf 1319055)) (node (lf 532543) (lf 9150422822457658785832) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 8559919828922833928200) (lf 1925315) (lf 1925315)) (lf 17249050865))) (node (node (node (lf 40134926016521) (lf 3547567) (lf 40134926016521) (lf 40134926016521)) (node (lf 1044936279962468488) (lf 1080981571400237142) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 61028197556295) (lf 1135002771931267118) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943823) (lf 91262686642212) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013756563) (lf 3244397) (lf 12013756563) (lf 12013756563)) (node (lf 16443187379) (lf 1116994970222805008) (lf 16443187379) (lf 16443187379)) (node (lf 1744981) (lf 9150666030031676768320) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 936846584397054000) (lf 2023543) (lf 2023543))) (node (node (lf 14698127515) (lf 138551552344080) (lf 14698127515) (lf 14698127515)) (node (lf 33539064487963) (lf 7822284264148849655836) (lf 33539064487963) (lf 33539064487963)) (node (lf 68725987057749) (lf 12819152934) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067245789) (lf 127556905664586) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6510092321) (lf 1080963977066709046) (lf 6510092321) (lf 6510092321)) (node (lf 869299194305118368) (lf 1080956277062434856) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7047274567) (lf 8117315064743311228936) (lf 7047274567) (lf 7047274567)) (lf 3326217)))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 927847087293972544) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 9298275998224501112872) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129453998121) (lf 127552476479496) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624500363) (lf 3359055) (lf 13624500363) (lf 13624500363)) (node (lf 1540236) (lf 864776894657298448) (lf 1540236) (lf 1540236)) (node (lf 6510223439) (lf 9150539923744552026166) (lf 6510223439) (lf 6510223439)) (node (lf 141303419314385) (lf 13288128548) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14295408773) (lf 3539321) (lf 14295408773) (lf 14295408773)) (node (lf 93696104730989123407855654) (lf 1080980466318344208) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104422856248573974) (lf 1135043453861691464) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259515496) (lf 1044956066809086000) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 121506572230797) (lf 878307491728326696) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222026781) (lf 9150666010240467468316) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826911) (lf 12617244732) (lf 1826911) (lf 1826911)) (node (lf 974943) (lf 8117504250012521594950) (lf 974943) (lf 974943)))) (node (node (node (lf 1409359877) (lf 3326251) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663461) (lf 6443040803) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 864786790799114286) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425576) (lf 114358605185036) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11745222791) (lf 3424599) (lf 11745222791) (lf 11745222791)) (node (lf 35737416622121) (lf 92365419511824) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750363153) (lf 9298113878533520130106) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662547) (lf 1044926379994775590) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429905047) (lf 107213658325027) (lf 14429905047) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 7084306414808068325404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626072694859) (lf 1080983764853325914) (lf 67626072694859) (lf 67626072694859)) (node (lf 141303956185273) (lf 7674692312553558081592) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 270363) (lf 819750800632234030) (lf 270363) (lf 270363)) (node (lf 139100906021021) (lf 7822239234749645635624) (lf 139100906021021) (lf 139100906021021)) (node (lf 942187) (lf 14764728412) (lf 942187) (lf 942187)) (lf 2105473))) (node (node (node (lf 13355786375) (lf 3506491) (lf 13355786375) (lf 13355786375)) (node (lf 31339370061833) (lf 1135020368882270286) (lf 31339370061833) (lf 31339370061833)) (node (lf 7315628107) (lf 927837187193028654) (lf 7315628107) (lf 7315628107)) (node (lf 8389501029) (lf 101165002326036) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812111379) (lf 3514795) (lf 1812111379) (lf 1812111379)) (node (lf 11289668611578869858322) (lf 864791188308672528) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 102157552558725185994768402) (lf 9298086860234290741312) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712114419) (lf 11408900138) (lf 16712114419) (lf 16712114419))) (node (node (lf 1515657) (lf 113260637044752) (lf 1515657) (lf 1515657)) (node (lf 16711622839) (lf 9150368772665060474908) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956382669815962) (lf 1004384090159480844) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 12617351228) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564827) (lf 1135002774548742190) (lf 1564827) (lf 1564827)) (node (lf 1581247) (lf 7822284270745919422504) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 74770012209160) (lf 1876069) (lf 1876069)) (lf 17248952513))) (node (node (node (lf 11342520455) (lf 3260743) (lf 11342520455) (lf 11342520455)) (node (lf 10994736874783047434250) (lf 119859854442586) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912858300615) (lf 837769591081353270) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040714415) (lf 936839987327189028) (lf 16040714415) (lf 16040714415))) (node (node (lf 1220629) (lf 3441009) (lf 1220629) (lf 1220629)) (node (lf 12685090965) (lf 963875879145439248) (lf 12685090965) (lf 12685090965)) (node (lf 64327672045589) (lf 1080977167783411784) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986896951) (lf 103361341259824) (lf 7986896951) (lf 7986896951))) (node (node (lf 14698111115) (lf 878301993364799516) (lf 14698111115) (lf 14698111115)) (node (lf 94902964506261946789871642) (lf 9150449837458353291292) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725987057693) (lf 1044926379995160614) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719037) (lf 120960238452816) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 303139) (lf 878307492936286266) (lf 303139) (lf 303139)) (node (lf 1153027620231119008) (lf 9150512894450206359592) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6912794663) (lf 846751500763267080) (lf 6912794663) (lf 6912794663)) (lf 3522833)))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 1138823) (lf 1138823)) (node (lf 127005338443943) (lf 963877535526600768) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035945575865442498) (lf 7822239238048180518958) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 108807456308923179341512744) (lf 8117477194329896861704) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1946296333) (lf 3490127) (lf 1946296333) (lf 1946296333)) (node (lf 61026184060967) (lf 85768349646864) (lf 61026184060967) (lf 61026184060967)) (node (lf 62127843434569) (lf 1116992771199860790) (lf 62127843434569) (lf 62127843434569)) (node (lf 140753663541456) (lf 14764703780) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1237015) (lf 3391869) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 119853210615824) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577650887) (lf 1117005965339394126) (lf 16577650887) (lf 16577650887)) (node (lf 136905775554793) (lf 103366038880306) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 121506840682637) (lf 107213658587176) (lf 121506840682637) (lf 121506840682637)) (node (lf 1423205656265465914) (lf 7084333443002902364200) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 778319) (lf 14966898758) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 1044949470007853136) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483200005) (lf 3211569) (lf 2483200005) (lf 2483200005)) (node (lf 31339370061863) (lf 131952334995528) (lf 31339370061863) (lf 31339370061863)) (node (lf 6107521035) (lf 8043645202929371578414) (lf 6107521035) (lf 6107521035)) (node (lf 7315742795) (lf 9396125708) (lf 7315742795) (lf 7315742795))) (node (node (lf 26939175854089) (lf 3359067) (lf 26939175854089) (lf 26939175854089)) (node (lf 62126769446959) (lf 819750793317302288) (lf 62126769446959) (lf 62126769446959)) (node (lf 16107839694) (lf 9298276008120105762874) (lf 16107839694) (lf 16107839694)) (node (lf 16846315731) (lf 7674692302657953431590) (lf 16846315731) (lf 16846315731))) (node (node (lf 12416376969) (lf 89620666875920) (lf 12416376969) (lf 12416376969)) (node (lf 66524279136297) (lf 8043537106642709839900) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003542139091) (lf 1135039055815114848) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615707) (lf 115461069619256) (lf 8389615707) (lf 8389615707))) (node (node (lf 221207) (lf 864786796906020910) (lf 221207) (lf 221207)) (node (lf 12953559197) (lf 9297978760649094119464) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 15571083368) (lf 1990885) (lf 1990885)) (lf 8658067521))) (node (node (node (lf 13355901063) (lf 3309885) (lf 13355901063) (lf 13355901063)) (node (lf 101716168335497) (lf 116561319559252) (lf 101716168335497) (lf 101716168335497)) (node (lf 6241787917) (lf 8855392014166615818286) (lf 6241787917) (lf 6241787917)) (node (lf 7584210991) (lf 111060607123476) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570256915) (lf 3228003) (lf 5570256915) (lf 5570256915)) (node (lf 12282388627) (lf 981884780365135888) (lf 12282388627) (lf 12282388627)) (node (lf 120410819158163) (lf 9150539929242110165056) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104933028069) (lf 7674692304856976687146) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3959660571) (lf 119859854393360) (lf 3959660571) (lf 3959660571)) (node (lf 1515689) (lf 7822239228152575868956) (lf 1515689) (lf 1515689)) (node (lf 68725987057755) (lf 9932890132) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889558125) (lf 115462009143366) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1564815) (lf 878307492667850806) (lf 1564815) (lf 1564815)) (node (lf 1581121) (lf 8855301938875533361192) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 936823494652755976) (lf 7852630117) (lf 7852630117)) (lf 3219847))) (node (node (node (lf 2885787659) (lf 3424585) (lf 2885787659) (lf 2885787659)) (node (lf 15772016811) (lf 131952334995552) (lf 15772016811) (lf 15772016811)) (node (lf 114912858267791) (lf 7822284278442500816950) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856946225) (lf 101158828245028) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1243039678521843730) (lf 3539313) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 103366442500244) (lf 1135012667535654928) (lf 103366442500244) (lf 103366442500244)) (node (lf 14832804051) (lf 1080980466318344264) (lf 14832804051) (lf 14832804051)) (node (lf 16712130775) (lf 14093533232) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537051025429) (lf 927848736091652124) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178124557991190806554) (lf 85768350007324) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389369885) (lf 778288) (lf 8389369885) (lf 8389369885)) (node (lf 1153060609606975676) (lf 120960372670546) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1368227) (lf 963877535123947578) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 9298113868637915480104) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 1044909887320358920) (lf 15638257831) (lf 15638257831)) (lf 3293461))))) (node (node (node (node (node (lf 90117) (lf 3473693) (lf 90117) (lf 90117)) (node (lf 10773348921001831055364) (lf 1080971125435793466) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 47834058006599) (lf 9150566937645734903848) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 103363220307976) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403029131) (lf 3244363) (lf 10403029131) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 1117024659922944112) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092566125297862) (lf 954863182198407222) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129454063665) (lf 127550328537124) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220755) (lf 3252619) (lf 1220755) (lf 1220755)) (node (lf 134153036562580) (lf 6443040784) (lf 134153036562580) (lf 134153036562580)) (node (lf 14832803989) (lf 119853210615880) (lf 14832803989) (lf 14832803989)) (node (lf 16577781943) (lf 936857579513495600) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127537679366701088780) (lf 1080971123422527516) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 138001260109995) (lf 9150539909450900865052) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053717661) (lf 1044932977064927282) (lf 139103053717661) (lf 139103053717661)) (node (lf 1056887) (lf 14764834908) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1335435) (lf 3227943) (lf 1335435) (lf 1335435)) (node (lf 127005875298439) (lf 1116998271643877440) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729796874311) (lf 9150404811357684154414) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905372803301) (lf 81373255860236) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1140973579) (lf 3277139) (lf 1140973579) (lf 1140973579)) (node (lf 96218744414351) (lf 819747494782369808) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510223433) (lf 8855301948771138011194) (lf 6510223433) (lf 6510223433)) (node (lf 7852679219) (lf 1044949469739221028) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237127) (lf 3359103) (lf 1237127) (lf 1237127)) (node (lf 100617327796375) (lf 138546787385360) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 1135023662652194900) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283625) (lf 115460666966066) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121508719730829) (lf 981891932425502760) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557187741) (lf 783718700582027304) (lf 106115557187741) (lf 106115557187741)) (node (lf 12986944728738600452128) (lf 13959422032) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 2056431))) (node (node (node (lf 1105927) (lf 3359031) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 963883583041880142) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053962173398212802) (lf 954858784151896110) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846250187) (lf 936830091722522644) (lf 16846250187) (lf 16846250187))) (node (node (lf 82209907356971112272592904) (lf 3342685) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 62126769446929) (lf 954858784151683088) (lf 62126769446929) (lf 62126769446929)) (node (lf 1966289) (lf 105559559307328) (lf 1966289) (lf 1966289)) (node (lf 68727597867123) (lf 120957419880486) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1319061) (lf 100066497314832) (lf 1319061) (lf 1319061)) (node (lf 12416639145) (lf 6715398554930970476572) (lf 12416639145) (lf 12416639145)) (node (lf 120410684874907) (lf 105015709261880) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599019) (lf 8560235107285029503032) (lf 16980599019) (lf 16980599019))) (node (node (lf 86441664369572614215221262) (lf 963877534318641198) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 16980091037) (lf 7896044225443127574568) (lf 16980091037) (lf 16980091037)) (node (lf 1892547) (lf 16376127604) (lf 1892547) (lf 1892547)) (lf 8657969217))) (node (node (node (lf 40133315338247) (lf 3473729) (lf 40133315338247) (lf 40133315338247)) (node (lf 127555698237606) (lf 117658683703382) (lf 127555698237606) (lf 127555698237606)) (node (lf 12249124504285802479628) (lf 9150566940944269787182) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16175194343) (lf 9932996628) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 3309929) (lf 14161191059) (lf 14161191059)) (node (lf 8929061901273685835922) (lf 102259413696528) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8929188018558074372242) (lf 1080969471202164800) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980549861) (lf 11409391658) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537361555) (lf 136350381572112) (lf 10537361555) (lf 10537361555)) (node (lf 16711622825) (lf 9150422815860589019164) (lf 16711622825) (lf 16711622825)) (node (lf 6241869853) (lf 1564708) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672658419772) (lf 114362765934666) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6509830173) (lf 981891933365026870) (lf 6509830173) (lf 6509830173)) (node (lf 96718788228421268288241696) (lf 963862685005971496) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892455) (lf 6789149491433807593480) (lf 1892455) (lf 1892455)) (lf 3383707)))) (node (node (node (node (lf 155659) (lf 3408159) (lf 155659) (lf 155659)) (node (lf 30239724216359) (lf 105564055601216) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821735768226848834) (lf 1134999473396383784) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66527500738633) (lf 114358336749576) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13624270987) (lf 3391821) (lf 13624270987) (lf 13624270987)) (node (lf 1392780) (lf 756690501989793808) (lf 1392780) (lf 1392780)) (node (lf 8781650092016033906830) (lf 1135007169977581622) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279995991730552880) (lf 1044936275599491108) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1286293) (lf 3449251) (lf 1286293) (lf 1286293)) (node (lf 31339772698647) (lf 113256140750864) (lf 31339772698647) (lf 31339772698647)) (node (lf 47834326425623) (lf 138546787385416) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440393833) (lf 1044949469739221040) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 103914386186389) (lf 878301994170105896) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227824150619963546) (lf 9298140883638609985564) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138553297944732) (lf 990893079467360312) (lf 138553297944732) (lf 138553297944732)) (node (lf 1007727) (lf 16375513196) (lf 1007727) (lf 1007727)))) (node (node (node (lf 7158066364012550996100) (lf 3195179) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 116561319460936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1477237857751474246) (lf 7822257252446690033710) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 1117024664621465828) (lf 101164465455116) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5301985295) (lf 3424597) (lf 5301985295) (lf 5301985295)) (node (lf 1071961176664260750) (lf 927833887449874448) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510223377) (lf 1135009369000837178) (lf 6510223377) (lf 6510223377)) (node (lf 7718199347) (lf 11140464678) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429642899) (lf 3473791) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651925158) (lf 6420223628153316507676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2040021) (lf 1080981565830070358) (lf 2040021) (lf 2040021)) (node (lf 136905641238713) (lf 134152364916786) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8117414157133615939724) (lf 1116985077504344104) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16980091067) (lf 6863008542915004121128) (lf 16980091067) (lf 16980091067)) (node (lf 843877) (lf 14966997074) (lf 843877) (lf 843877)) (lf 1958111))) (node (node (node (lf 9597689991) (lf 3277113) (lf 9597689991) (lf 9597689991)) (node (lf 31338833158153) (lf 1080977171206242382) (lf 31338833158153) (lf 31338833158153)) (node (lf 8634058124478159274122) (lf 1116988373153153070) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8389501035) (lf 9932505108) (lf 8389501035) (lf 8389501035))) (node (node (lf 82209907429036952849055752) (lf 3440993) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1466419) (lf 1116988373152940048) (lf 1466419) (lf 1466419)) (node (lf 47834460741651) (lf 7822347334334842257472) (lf 47834460741651) (lf 47834460741651)) (node (lf 13724936103172250681444) (lf 8560226090190170095654) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12416458889) (lf 105564055535632) (lf 12416458889) (lf 12416458889)) (node (lf 12953526455) (lf 7895990175650529263644) (lf 12953526455) (lf 12953526455)) (node (lf 8191345281055680184474) (lf 9127583752) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315707) (lf 115461338054716) (lf 16846315707) (lf 16846315707))) (node (node (lf 1564833) (lf 1080971124630487086) (lf 1564833) (lf 1564833)) (node (lf 516155) (lf 9297996775047603634216) (lf 516155) (lf 516155)) (node (lf 1990851) (lf 81372987424776) (lf 1990851) (lf 1990851)) (lf 17249050817))) (node (node (node (lf 9740061023700435124228) (lf 3162439) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127555698237576) (lf 1117010368419266646) (lf 127555698237576) (lf 127555698237576)) (node (lf 100948774286038799349235726) (lf 9150666020136072118318) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943791) (lf 828753594659684388) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161240211) (lf 3285391) (lf 14161240211) (lf 14161240211)) (node (lf 12685041813) (lf 105557948629008) (lf 12685041813) (lf 12685041813)) (node (lf 64327672045651) (lf 9298239982621621616704) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147507) (lf 12348489776) (lf 8121147507) (lf 8121147507))) (node (node (lf 12550627475) (lf 878294296783290396) (lf 12550627475) (lf 12550627475)) (node (lf 33539064422427) (lf 7896071240443822080028) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332555767837) (lf 11140849702) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067245757) (lf 13556875338) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319069) (lf 1080971125167358006) (lf 1319069) (lf 1319069)) (node (lf 1153027620231151800) (lf 1116985074618269736) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274535) (lf 8560036922513145774088) (lf 7047274535) (lf 7047274535)) (lf 3375377)))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 1204357) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 927848738507571264) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768159698950) (lf 7084369475098456277038) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500509225) (lf 9127690248) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7453250302387237781643) (lf 3408207) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 85766739034128) (lf 1433647) (lf 1433647)) (node (lf 7583965263) (lf 9298113876334496874550) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011731804368) (lf 13556596772) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1745045) (lf 3187075) (lf 1745045) (lf 1745045)) (node (lf 93696104730989123407855638) (lf 1117009263874179088) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134471) (lf 954876377143345230) (lf 14430134471) (lf 14430134471)) (node (lf 113643749955258445950943288) (lf 120953527566384) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121508719730843) (lf 92363808899107) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311931) (lf 9298275991627431346204) (lf 68723839311931) (lf 68723839311931)) (node (lf 794719) (lf 990895278490615868) (lf 794719) (lf 794719)) (node (lf 909407) (lf 7748569370736682729546) (lf 909407) (lf 909407)))) (node (node (node (lf 2483101701) (lf 3359023) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174565) (lf 10939531336) (lf 31338833174565) (lf 31338833174565)) (node (lf 6107553867) (lf 7600923345159537033262) (lf 6107553867) (lf 6107553867)) (node (lf 1117024664621465768) (lf 115458116829196) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 13892706439) (lf 3473751) (lf 13892706439) (lf 13892706439)) (node (lf 26941189333009) (lf 1080956277062172688) (lf 26941189333009) (lf 26941189333009)) (node (lf 62127843385361) (lf 963872581281824826) (lf 62127843385361) (lf 62127843385361)) (node (lf 16443662515) (lf 97867675353126) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659209) (lf 107214597963811) (lf 10134659209) (lf 10134659209)) (node (lf 1515577) (lf 756690504137375772) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961242) (lf 1117012562409160794) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712016057) (lf 108863999754296) (lf 16712016057) (lf 16712016057))) (node (node (lf 270359) (lf 878301994572759086) (lf 270359) (lf 270359)) (node (lf 1581245) (lf 7896026211044618059816) (lf 1581245) (lf 1581245)) (node (lf 106994141370981130044981282) (lf 15570108479) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 8658067577))) (node (node (node (lf 11208351879) (lf 3522875) (lf 11208351879) (lf 11208351879)) (node (lf 57728186064937) (lf 963886881576763476) (lf 57728186064937) (lf 57728186064937)) (node (lf 6241738765) (lf 9150512897748741242926) (lf 6241738765) (lf 6241738765)) (node (lf 13429788193594314408036) (lf 8560117993903508357140) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3422724115) (lf 3539297) (lf 3422724115) (lf 3422724115)) (node (lf 11289920813158002606098) (lf 100060390408208) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 102158438002440724053245970) (lf 8043735284817523802176) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664576213) (lf 936842186350526506) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 828750302433935496) (lf 113262784528400) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953526441) (lf 9297942725255005323292) (lf 12953526441) (lf 12953526441)) (node (lf 1810525) (lf 12818939916) (lf 1810525) (lf 1810525)) (node (lf 9298289549712696230074) (lf 134153036005436) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1826971) (lf 1135014320159031342) (lf 1826971) (lf 1826971)) (node (lf 1564859) (lf 7896071247040891846696) (lf 1564859) (lf 1564859)) (node (lf 7315726437) (lf 828737101985251336) (lf 7315726437) (lf 7315726437)) (lf 3162371))) (node (node (node (lf 11342520453) (lf 3293511) (lf 11342520453) (lf 11342520453)) (node (lf 10994736881380117200906) (lf 1080983770423492698) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405666967755) (lf 7822257256844736544822) (lf 131405666967755) (lf 131405666967755)) (node (lf 8855513644349823500462) (lf 990883183660941348) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46731190509587) (lf 3457393) (lf 46731190509587) (lf 46731190509587)) (node (lf 16443220153) (lf 105559559241744) (lf 16443220153) (lf 16443220153)) (node (lf 1531287651155091538) (lf 1117005965339246664) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 7986667575) (lf 13288128560) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698373275) (lf 878304192388087836) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124558541550665770) (lf 9298023790048298139676) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389369941) (lf 12819185706) (lf 8389369941) (lf 8389369941)) (node (lf 141304224522429) (lf 127557308317776) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 319523) (lf 107214866546746) (lf 319523) (lf 319523)) (node (lf 1597507) (lf 954855486422417448) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 9127198728) (lf 16040927463) (lf 16040927463)) (lf 3178773)))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1204359) (lf 1204359)) (node (lf 100616656707719) (lf 981891934036115520) (lf 100616656707719) (lf 100616656707719)) (node (lf 963883583311200390) (lf 7896026214343152943150) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108807751456828358694338600) (lf 8117504215927661133832) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10537246859) (lf 3342673) (lf 10537246859) (lf 10537246859)) (node (lf 25841409253391) (lf 1080949679992307728) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523123217) (lf 1135007169977778230) (lf 44535523123217) (lf 44535523123217)) (node (lf 1153054011731804368) (lf 15570108452) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 3691175955) (lf 3416479) (lf 3691175955) (lf 3691175955)) (node (lf 135802102669491) (lf 1117012562409111568) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430036119) (lf 1135020364117311566) (lf 14430036119) (lf 14430036119)) (node (lf 16712130805) (lf 7674692309255023198258) (lf 16712130805) (lf 16712130805))) (node (node (lf 121508719763613) (lf 927833893154439208) (lf 121508719763613) (lf 121508719763613)) (node (lf 1423205656064114716) (lf 783718698971414568) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1827035) (lf 13557555274) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 1098999263142969436) (lf 2105583) (lf 2105583)))) (node (node (node (lf 9463472261) (lf 3244337) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 131954482479176) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829979607051) (lf 864786792409727022) (lf 58829979607051) (lf 58829979607051)) (node (lf 7315742763) (lf 134149814779916) (lf 7315742763) (lf 7315742763))) (node (node (lf 26939175837705) (lf 3391835) (lf 26939175837705) (lf 26939175837705)) (node (lf 62125695688721) (lf 837765192095219728) (lf 62125695688721) (lf 62125695688721)) (node (lf 1712334) (lf 927847081589669952) (lf 1712334) (lf 1712334)) (node (lf 16846315699) (lf 8117414160427787976742) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237129) (lf 107212852920336) (lf 1237129) (lf 1237129)) (node (lf 66524816023593) (lf 756690505747988508) (lf 66524816023593) (lf 66524816023593)) (node (lf 138003542139083) (lf 1135043453861691488) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615675) (lf 120958627840056) (lf 8389615675) (lf 8389615675))) (node (node (lf 221199) (lf 878307492130979886) (lf 221199) (lf 221199)) (node (lf 16980123837) (lf 7084387486198430908456) (lf 16980123837) (lf 16980123837)) (node (lf 1876163) (lf 884799) (lf 1876163) (lf 1876163)) (lf 8658034801))) (node (node (node (lf 13356032135) (lf 3350935) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160359) (lf 1080980471888609364) (lf 128105521160359) (lf 128105521160359)) (node (lf 7315529741) (lf 9150539919346505515054) (lf 7315529741) (lf 7315529741)) (node (lf 7449960495) (lf 114359142055956) (lf 7449960495) (lf 7449960495))) (node (node (lf 5570453523) (lf 3309923) (lf 5570453523) (lf 5570453523)) (node (lf 16308953267) (lf 100062001020944) (lf 16308953267) (lf 16308953267)) (node (lf 133605361377491) (lf 9298113881832055013440) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028053) (lf 111062083518506) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 6107144219) (lf 10939531280) (lf 6107144219) (lf 6107144219)) (node (lf 16711622825) (lf 9150404801462079504412) (lf 16711622825) (lf 16711622825)) (node (lf 53332555816989) (lf 1004413777510744084) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366109) (lf 120959567364166) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8191210140627507527822) (lf 107214598111286) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 35738222010417) (lf 9150449844055423057960) (lf 35738222010417) (lf 35738222010417)) (node (lf 7315693605) (lf 990866690986508296) (lf 7315693605) (lf 7315693605)) (lf 3285391))) (node (node (node (lf 2885902347) (lf 3457353) (lf 2885902347) (lf 2885902347)) (node (lf 12550758539) (lf 131954482479200) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967695) (lf 7896071254737473241142) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856913457) (lf 103358119936036) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1243039678052057092) (lf 3178869) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 134153036562610) (lf 113254932742160) (lf 134153036562610) (lf 134153036562610)) (node (lf 16443416787) (lf 1117009263874179144) (lf 16443416787) (lf 16443416787)) (node (lf 16712130743) (lf 14764703792) (lf 16712130743) (lf 16712130743))) (node (node (lf 33537319477269) (lf 954870333855924252) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916399648939) (lf 1080949679992668188) (lf 103916399648939) (lf 103916399648939)) (node (lf 105181121531399715726983196) (lf 1826864) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 9445872513900345000124) (lf 127557442535506) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1400995) (lf 981891933633462330) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 963862685677174824) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 97865662087176) (lf 16040911047) (lf 16040911047)) (lf 3326229))))) (node (node (node (node (node (lf 155653) (lf 3490077) (lf 155653) (lf 155653)) (node (lf 10773348921001831055364) (lf 1116999922454822970) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 56630151028807) (lf 9298140890235679752232) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870068535266164902) (lf 8560136001704948105224) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476770955) (lf 3293515) (lf 11476770955) (lf 11476770955)) (node (lf 12684976269) (lf 1117024662070427760) (lf 12684976269) (lf 12684976269)) (node (lf 8191291231262545068174) (lf 100062001168438) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279995991999184976) (lf 11945787428) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14295408787) (lf 3375481) (lf 14295408787) (lf 14295408787)) (node (lf 1499191) (lf 131948912115728) (lf 1499191) (lf 1499191)) (node (lf 16443416725) (lf 1135026961187029064) (lf 16443416725) (lf 16443416725)) (node (lf 16577650871) (lf 990902974870536240) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736280084) (lf 1116999920441557020) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7010609527555859234970) (lf 9298113862040845713436) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138553297944788) (lf 12819300408) (lf 138553297944788) (lf 138553297944788)) (node (lf 1056879) (lf 134155183489116) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1597579) (lf 3260711) (lf 1597579) (lf 1597579)) (node (lf 6715398561535624495238) (lf 1116999922857476160) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120453641) (lf 9297978763947629002798) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789388457) (lf 9395535884) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1140973575) (lf 3293523) (lf 1140973575) (lf 1140973575)) (node (lf 131403384971431) (lf 837761893560287248) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583965257) (lf 102261024423994) (lf 7583965257) (lf 7583965257)) (node (lf 7986896947) (lf 1044956066809085988) (lf 7986896947) (lf 7986896947))) (node (node (lf 1499287) (lf 3383707) (lf 1499287) (lf 1499287)) (node (lf 135801968418983) (lf 1117024657037197328) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711868629) (lf 9150666041026793046100) (lf 16711868629) (lf 16711868629)) (node (lf 17249018101) (lf 120958225186866) (lf 17249018101) (lf 17249018101))) (node (node (lf 6936696433977169445004) (lf 92369916264488) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139101174472891) (lf 8855220874082240544808) (lf 139101174472891) (lf 139101174472891)) (node (lf 12987084341976450695200) (lf 14966980688) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2056383))) (node (node (node (lf 2617319431) (lf 3424567) (lf 2617319431) (lf 2617319431)) (node (lf 31339370061861) (lf 981897981551394894) (lf 31339370061861) (lf 31339370061861)) (node (lf 981897982089117834) (lf 963865983540854830) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846250155) (lf 91269397528596) (lf 16846250155) (lf 16846250155))) (node (node (lf 82209907429028706310520840) (lf 3318163) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 11216124835161333678120) (lf 963865983540641808) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1728595) (lf 1080969471201968192) (lf 1728595) (lf 1728595)) (node (lf 66528306159701) (lf 127554489745446) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12416360585) (lf 107214597963792) (lf 12416360585) (lf 12416360585)) (node (lf 1515703) (lf 7084333436405832597532) (lf 1515703) (lf 1515703)) (node (lf 138003407855771) (lf 105015977697340) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599003) (lf 108864268189756) (lf 16980599003) (lf 16980599003))) (node (node (lf 1319067) (lf 981891932828155950) (lf 1319067) (lf 1319067)) (node (lf 16980091037) (lf 837761896110571560) (lf 16980091037) (lf 16980091037)) (node (lf 1892515) (lf 16375513183) (lf 1892515) (lf 1892515)) (lf 8657838145))) (node (node (node (lf 22541129293829) (lf 3506497) (lf 22541129293829) (lf 22541129293829)) (node (lf 127554691580040) (lf 117660831187030) (lf 127554691580040) (lf 127554691580040)) (node (lf 1495254456089575436) (lf 1080959575597514798) (lf 1495254456089575436) (lf 1495254456089575436)) (node (lf 16175194319) (lf 134150351650836) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 3342697) (lf 12013723795) (lf 12013723795)) (node (lf 12685090995) (lf 102261024309264) (lf 12685090995) (lf 12685090995)) (node (lf 8929206032956583854226) (lf 1116998268757999680) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980549845) (lf 9003001993354556440618) (lf 16980549845) (lf 16980549845))) (node (node (lf 10537361547) (lf 136352529055760) (lf 10537361547) (lf 10537361547)) (node (lf 1531963) (lf 864776895194464284) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 778276) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658288700) (lf 115462277578826) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 4362346513) (lf 100066497658934) (lf 4362346513) (lf 4362346513)) (node (lf 96718788228421268288176160) (lf 981877083783888936) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7449944167) (lf 6936723444023752441864) (lf 7449944167) (lf 7449944167)) (lf 3211529)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 105557948653632) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98530627489893313900199942) (lf 9150666016837537234984) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642313) (lf 115457848393736) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476885643) (lf 3457357) (lf 11476885643) (lf 11476885643)) (node (lf 12617859212) (lf 783712100156669968) (lf 12617859212) (lf 12617859212)) (node (lf 1712209) (lf 954863183003811894) (lf 1712209) (lf 1712209)) (node (lf 111225898279994892218925104) (lf 12616957988) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14295474325) (lf 3473785) (lf 14295474325) (lf 14295474325)) (node (lf 30239992635415) (lf 1135020364117164048) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248672326) (lf 1117024657037197384) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 66528440393785) (lf 1098992666072973360) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 121506572230805) (lf 878304193193394216) (lf 121506572230805) (lf 121506572230805)) (node (lf 9224227823600260169882) (lf 1116978477548699676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135028616763703452) (lf 1044936275599810616) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1007711) (lf 7674755370644922777670) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1089541) (lf 3244331) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 117660831105096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101532530700077023240) (lf 7896044228741662457902) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 9150666052579048063144) (lf 108861046964236) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11745222795) (lf 3359063) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664227982) (lf 954855485616750608) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965201) (lf 954865382027067450) (lf 7583965201) (lf 7583965201)) (node (lf 16577896691) (lf 936839987327270950) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 3506559) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 6715371533333206204444) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16644751572) (lf 1117010363385905238) (lf 16644751572) (lf 16644751572)) (node (lf 16712114361) (lf 103366441533496) (lf 16712114361) (lf 16712114361))) (node (node (lf 8117414155484147122316) (lf 1116999921246863400) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685107357) (lf 7084369471799921393704) (lf 12685107357) (lf 12685107357)) (node (lf 942181) (lf 14764703807) (lf 942181) (lf 942181)) (lf 1958079))) (node (node (node (lf 10134560903) (lf 3359035) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999397) (lf 1080977173353726030) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315529803) (lf 1135002771931070510) (lf 7315529803) (lf 7315529803)) (node (lf 7584194661) (lf 936830091722620948) (lf 7584194661) (lf 7584194661))) (node (node (lf 1204243) (lf 3473761) (lf 1204243) (lf 1204243)) (node (lf 63225878470707) (lf 1135002771930857488) (lf 63225878470707) (lf 63225878470707)) (node (lf 63228026200147) (lf 927847082797678656) (lf 63228026200147) (lf 63228026200147)) (node (lf 13724936101522781798484) (lf 8560280133385698639910) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1319049) (lf 107215269134352) (lf 1319049) (lf 1319049)) (node (lf 12416639145) (lf 783712103512260636) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029675162) (lf 14966390792) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250203) (lf 120958896275516) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269911) (lf 1116988376039227438) (lf 1269911) (lf 1269911)) (node (lf 516151) (lf 864783492264230952) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 7674512142180183867400) (lf 1990819) (lf 1990819)) (lf 17249018097))) (node (node (node (lf 79791760605864921497911300) (lf 3211591) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 1135024766928781398) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 9298239972726016966702) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 846767993437601828) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161436819) (lf 3375473) (lf 14161436819) (lf 14161436819)) (node (lf 16443220147) (lf 927847081589604368) (lf 16443220147) (lf 16443220147)) (node (lf 51132995624981) (lf 9298276011418640646208) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147479) (lf 1044936275599491120) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698111123) (lf 783715955829489692) (lf 14698111123) (lf 14698111123)) (node (lf 32439015923739) (lf 864776896805077020) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389402717) (lf 14966636582) (lf 8389402717) (lf 8389402717)) (node (lf 139105067049149) (lf 134153975529546) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12953329821) (lf 1116999922186387510) (lf 12953329821) (lf 12953329821)) (node (lf 9445602264933595545760) (lf 1134999473396187176) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449927751) (lf 747672312182259720) (lf 7449927751) (lf 7449927751)) (lf 3457297)))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 1335429) (lf 1335429)) (node (lf 100617059377319) (lf 954870336271843392) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023109831) (lf 819750794525327406) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751488355205487820872) (lf 134149546344456) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1155085) (lf 3440975) (lf 1155085) (lf 1155085)) (node (lf 26941189349415) (lf 927827290380009488) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436465169) (lf 963870382258569270) (lf 5436465169) (lf 5436465169)) (node (lf 140753663541480) (lf 13959299108) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10537312389) (lf 3219847) (lf 10537312389) (lf 10537312389)) (node (lf 93696104730989123407757334) (lf 1135023662652096528) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16577650899) (lf 963883576398102606) (lf 16577650899) (lf 16577650899)) (node (lf 13872528070710259515448) (lf 134148204101680) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 88521223348365) (lf 92369916067880) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570860061) (lf 6715398561528040243240) (lf 68723570860061) (lf 68723570860061)) (node (lf 778331) (lf 13289119814) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 8117504252211544850506) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1409392645) (lf 3408175) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 6443040835) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302214667) (lf 7822284274044454305838) (lf 5302214667) (lf 5302214667)) (node (lf 1117024664621449384) (lf 120955675049996) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 13892968591) (lf 3490135) (lf 13892968591) (lf 13892968591)) (node (lf 62125695688745) (lf 1116985074618007568) (lf 62125695688745) (lf 62125695688745)) (node (lf 62128917192721) (lf 981886979791339578) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880275) (lf 101166210285606) (lf 16577880275) (lf 16577880275))) (node (node (lf 12416376981) (lf 13086818339) (lf 12416376981) (lf 12416376981)) (node (lf 35737953558569) (lf 7600815248872875294748) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608357357895706) (lf 1135026961187078234) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854497302812360888) (lf 111063023042616) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 270351) (lf 837765199141748782) (lf 270351) (lf 270351)) (node (lf 12953559197) (lf 819747497601056808) (lf 12953559197) (lf 12953559197)) (node (lf 1892581) (lf 15570821224) (lf 1892581) (lf 1892581)) (lf 8658067569))) (node (node (node (lf 13355835527) (lf 3244349) (lf 13355835527) (lf 13355835527)) (node (lf 57727649128457) (lf 981901280086278228) (lf 57727649128457) (lf 57727649128457)) (node (lf 7315480589) (lf 7896161322331974303790) (lf 7315480589) (lf 7315480589)) (node (lf 1957999) (lf 103364025614356) (lf 1957999) (lf 1957999))) (node (node (lf 5570207763) (lf 3162467) (lf 5570207763) (lf 5570207763)) (node (lf 11289920815357025861650) (lf 927841584031383568) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 102158438020455122562727954) (lf 954868680561950784) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980549875) (lf 97867943788586) (lf 16980549875) (lf 16980549875))) (node (node (lf 1269787) (lf 116561319460880) (lf 1269787) (lf 1269787)) (node (lf 1581241) (lf 7084369465202851627036) (lf 1581241) (lf 1581241)) (node (lf 53332555817045) (lf 9396019212) (lf 53332555817045) (lf 53332555817045)) (node (lf 2072701) (lf 111063962566726) (lf 2072701) (lf 2072701))) (node (node (lf 1237135) (lf 878304194132918326) (lf 1237135) (lf 1237135)) (node (lf 1564855) (lf 8043645199630836695080) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 846751500763168776) (lf 7852597349) (lf 7852597349)) (lf 3187075))) (node (node (node (lf 92368171745412) (lf 3342663) (lf 92368171745412) (lf 92368171745412)) (node (lf 12550791339) (lf 1117012567442522202) (lf 12550791339) (lf 12550791339)) (node (lf 114912858300559) (lf 864791188845625398) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974385) (lf 1044926379994693668) (lf 1974385) (lf 1974385))) (node (node (lf 1243008891726479364) (lf 3482023) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16443187349) (lf 1080969471201902608) (lf 16443187349) (lf 16443187349)) (node (lf 1531274456545771540) (lf 981901273039798344) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 16712130803) (lf 13556596784) (lf 16712130803) (lf 16712130803))) (node (node (lf 8043618171440365453450) (lf 878307490923020316) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 94905178124558541550665754) (lf 954848888547246108) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241820701) (lf 11409285162) (lf 6241820701) (lf 6241820701)) (node (lf 139104664395965) (lf 13959528528) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 352291) (lf 927848738104918074) (lf 352291) (lf 352291)) (node (lf 581699) (lf 8855392010868080934952) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 936823494652854280) (lf 16577798375) (lf 16577798375)) (lf 3227925)))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 1335431) (lf 1335431)) (node (lf 127005875314855) (lf 105564055797824) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035941177349128326) (lf 8043600166933097791534) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136905372803303) (lf 8560226073697495678984) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10537246853) (lf 3162451) (lf 10537246853) (lf 10537246853)) (node (lf 61026049810471) (lf 1116978477548142608) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192783) (lf 864793387868880954) (lf 62128917192783) (lf 62128917192783)) (node (lf 140753663492304) (lf 884772) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 5838921751) (lf 3441021) (lf 5838921751) (lf 5838921751)) (node (lf 101717107859607) (lf 1135026961187029008) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577650839) (lf 981901273442500692) (lf 16577650839) (lf 16577650839)) (node (lf 136905775554745) (lf 108863597101106) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 103914386137229) (lf 927848736896958504) (lf 103914386137229) (lf 103914386137229)) (node (lf 1423205656265465884) (lf 7822203205952626606120) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1827031) (lf 13556768842) (lf 1827031) (lf 1827031)) (lf 2105567))) (node (node (node (lf 10000343173) (lf 3162419) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128487) (lf 136352529055816) (lf 57727649128487) (lf 57727649128487)) (node (lf 99740291233317385788735498) (lf 8855301942174068244526) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7181262891) (lf 8117504218126684389388) (lf 7181262891) (lf 7181262891))) (node (node (lf 44533509398541) (lf 3473755) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737416572945) (lf 864786790262095888) (lf 35737416572945) (lf 35737416572945)) (node (lf 16107839694) (lf 954868679756546112) (lf 16107839694) (lf 16107839694)) (node (lf 16309182643) (lf 8560136018197622521894) (lf 16309182643) (lf 16309182643))) (node (node (lf 1515671) (lf 92369915805712) (lf 1515671) (lf 1515671)) (node (lf 1405158271937331240) (lf 8855193845887406506012) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 121510733373595) (lf 9298276037806919712880) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255332411) (lf 127555697705016) (lf 8255332411) (lf 8255332411))) (node (node (lf 778267) (lf 107214061240366) (lf 778267) (lf 778267)) (node (lf 139101174472861) (lf 837761894499958824) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876131) (lf 1564780) (lf 1876131) (lf 1876131)) (lf 8658034785))) (node (node (node (lf 7305658333200028598407) (lf 3375425) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 1117009268907638868) (lf 128104447402121) (lf 128104447402121)) (node (lf 7315628045) (lf 9298113871936450363438) (lf 7315628045) (lf 7315628045)) (node (lf 7449927759) (lf 115458653700116) (lf 7449927759) (lf 7449927759))) (node (node (lf 10134659219) (lf 3342691) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 1116992771199516688) (lf 12550824083) (lf 12550824083)) (node (lf 120410953375891) (lf 963875879816708160) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980582645) (lf 114360618450986) (lf 16980582645) (lf 16980582645))) (node (node (lf 3959644179) (lf 13087014928) (lf 3959644179) (lf 3959644179)) (node (lf 2039993) (lf 9297978754052024352796) (lf 2039993) (lf 2039993)) (node (lf 6241869909) (lf 1004417076045676564) (lf 6241869909) (lf 6241869909)) (node (lf 68727329366077) (lf 127556637229126) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1318945) (lf 927848737836482614) (lf 1318945) (lf 1318945)) (node (lf 35737953509409) (lf 9298023796645367906344) (lf 35737953509409) (lf 35737953509409)) (node (lf 7852564517) (lf 1044909887320260616) (lf 7852564517) (lf 7852564517)) (lf 3293443))) (node (node (node (lf 5033385995) (lf 3490121) (lf 5033385995) (lf 5033385995)) (node (lf 15772115115) (lf 136352529055840) (lf 15772115115) (lf 15772115115)) (node (lf 131405532717255) (lf 864791190456238134) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722695761) (lf 393252) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10182981046450943836164) (lf 3277173) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1098981675520901268) (lf 116553870278672) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 134705007206611) (lf 1135023662652096584) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880279) (lf 15570108464) (lf 16577880279) (lf 16577880279))) (node (node (lf 33537050976269) (lf 963877533110681628) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399583387) (lf 1116978477548503068) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053766869) (lf 12819251250) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153060609606779068) (lf 14093746258) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1466531) (lf 102265520914490) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 8855401018067335692328) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 101164197019656) (lf 16040911015) (lf 16040911015)) (lf 3293463))))) (node (node (node (node (node (lf 90119) (lf 3522845) (lf 90119) (lf 90119)) (node (lf 1315106069256880132) (lf 1135014320964337722) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 56630687899719) (lf 1080956277062631464) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908841) (lf 108860778528776) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 3342667) (lf 13624254603) (lf 13624254603)) (node (lf 12617859212) (lf 1135039060579942512) (lf 12617859212) (lf 12617859212)) (node (lf 8781650092566125297806) (lf 1080963973643829302) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225344864161882050265136) (lf 12348489764) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10537312403) (lf 3408249) (lf 10537312403) (lf 10537312403)) (node (lf 31339772796967) (lf 136347495497744) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653364884) (lf 131948912312392) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9150697582724241866934) (lf 945870276460675120) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127663781805736280076) (lf 1135014318951071772) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227824150620029098) (lf 963856088607408156) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510666338460) (lf 12348809272) (lf 121510666338460) (lf 121510666338460)) (node (lf 1056863) (lf 15570141288) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1335443) (lf 3309863) (lf 1335443) (lf 1335443)) (node (lf 8486322024707362447522) (lf 1135014321366990912) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729259986953) (lf 7084387489496965791790) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835899561) (lf 828739301008605196) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3154255887) (lf 3342675) (lf 3154255887) (lf 3154255887)) (node (lf 855780147877691534) (lf 864783491727163408) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5436416017) (lf 1080966172667084858) (lf 5436416017) (lf 5436416017)) (node (lf 8255332435) (lf 127550597431332) (lf 8255332435) (lf 8255332435))) (node (node (lf 1761431) (lf 3408255) (lf 1761431) (lf 1761431)) (node (lf 135801968320663) (lf 1135039055815114768) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761493) (lf 9298276022413756923988) (lf 1761493) (lf 1761493)) (node (lf 141303956283577) (lf 127555295051826) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 8117288054694580748428) (lf 107213658783784) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1548475) (lf 9150368779262130241576) (lf 1548475) (lf 1548475)) (node (lf 106390194929471084095471648) (lf 14094426194) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 2023663))) (node (node (node (lf 4764803079) (lf 3506487) (lf 4764803079) (lf 4764803079)) (node (lf 26940786647049) (lf 113260637192270) (lf 26940786647049) (lf 26940786647049)) (node (lf 1053955576127045770) (lf 95663954657326) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15772246187) (lf 93468420816916) (lf 15772246187) (lf 15772246187))) (node (node (lf 82209907429036952849072140) (lf 3375457) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11216124826914795094032) (lf 95663954444304) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 50033618231379) (lf 1116998268757803072) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329415253) (lf 134151559610406) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1220745) (lf 102265520603152) (lf 1220745) (lf 1220745)) (node (lf 16711622839) (lf 783712101901647900) (lf 16711622839) (lf 16711622839)) (node (lf 138003407790235) (lf 1564767) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980598971) (lf 111063291478076) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319063) (lf 95668451147822) (lf 1319063) (lf 1319063)) (node (lf 1564735) (lf 8855274917277769089064) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 76974940848136) (lf 1990891) (lf 1990891)) (lf 17249050873))) (node (node (node (lf 40133315338245) (lf 3522881) (lf 40133315338245) (lf 40133315338245)) (node (lf 1044936279962468488) (lf 1080981569252753494) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1695823) (lf 1116988373153349678) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 7674737328758622568468) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161207443) (lf 3178861) (lf 14161207443) (lf 14161207443)) (node (lf 12416606357) (lf 1080966172666970128) (lf 12416606357) (lf 12416606357)) (node (lf 8929206034056095482002) (lf 1135012667535917120) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298276040563618513108) (lf 11945787440) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12550643867) (lf 138549404860432) (lf 12550643867) (lf 12550643867)) (node (lf 33539064487979) (lf 7600923335263932383260) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321749) (lf 1826852) (lf 6510321749) (lf 6510321749)) (node (lf 114852675792889672121417788) (lf 120959835799626) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6509830161) (lf 107214598307894) (lf 6509830161) (lf 6509830161)) (node (lf 96718788228421268019740704) (lf 92365419773992) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7986815079) (lf 91268592222216) (lf 7986815079) (lf 7986815079)) (lf 3293449)))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952419553314) (lf 107215269199936) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 98531217785703672605851654) (lf 9298239969427482083368) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642281) (lf 120955406614536) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624369291) (lf 3539277) (lf 13624369291) (lf 13624369291)) (node (lf 12617859212) (lf 819740897712504848) (lf 12617859212) (lf 12617859212)) (node (lf 5436465225) (lf 8855392018564662329398) (lf 5436465225) (lf 5436465225)) (node (lf 132507192074449) (lf 1044938474622779428) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1220741) (lf 3506553) (lf 1220741) (lf 1220741)) (node (lf 65424633258023) (lf 116554675683344) (lf 65424633258023) (lf 65424633258023)) (node (lf 12618104422856248672278) (lf 1135039055815114824) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528306077753) (lf 115455969345584) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 103914386186381) (lf 864783498371137576) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548349) (lf 1134992876326617116) (lf 1548349) (lf 1548349)) (node (lf 138553297895580) (lf 12819333180) (lf 138553297895580) (lf 138553297895580)) (node (lf 974959) (lf 7748569368537659473990) (lf 974959) (lf 974959)))) (node (node (node (lf 872488965) (lf 3309867) (lf 872488965) (lf 872488965)) (node (lf 1384489) (lf 119859854393416) (lf 1384489) (lf 1384489)) (node (lf 1477237857751474184) (lf 8855274920576303972398) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 1080992019110461608) (lf 111060070252556) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13892706443) (lf 3408215) (lf 13892706443) (lf 13892706443)) (node (lf 8781505959233624260750) (lf 963862685005709328) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192777) (lf 9150539925943575281722) (lf 62128917192777) (lf 62128917192777)) (node (lf 16846332147) (lf 990883183661023270) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429642887) (lf 3539327) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651826838) (lf 6862945485923151052828) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 1135024762163822678) (lf 1794139) (lf 1794139)) (node (lf 17249018089) (lf 7305757431078695960632) (lf 17249018089) (lf 17249018089))) (node (node (lf 8117414157133615890572) (lf 1135014319756378152) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 16980091067) (lf 819747495990444072) (lf 16980091067) (lf 16980091067)) (node (lf 942183) (lf 14765514844) (lf 942183) (lf 942183)) (lf 9445859000902036996286))) (node (node (node (lf 11208302727) (lf 3391803) (lf 11208302727) (lf 11208302727)) (node (lf 57727112224777) (lf 1117005970372755534) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436432397) (lf 7822347324439237607470) (lf 5436432397) (lf 5436432397)) (node (lf 8389533805) (lf 97866467393556) (lf 8389533805) (lf 8389533805))) (node (node (lf 1543675923) (lf 3490145) (lf 1543675923) (lf 1543675923)) (node (lf 63225878437907) (lf 837769590141796368) (lf 63225878437907) (lf 63225878437907)) (node (lf 102158438020456222141603906) (lf 9150512907644345892928) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028083) (lf 1044926380263669798) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1515681) (lf 13086818320) (lf 1515681) (lf 1515681)) (node (lf 136901614297257) (lf 8855220867485170778140) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956933029609626) (lf 891817738707189768) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250171) (lf 127555966140476) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269903) (lf 1116999921649516590) (lf 1269903) (lf 1269903)) (node (lf 516143) (lf 7600923341861002149928) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 747672307484622856) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 17249018049))) (node (node (node (lf 9740205152082650513412) (lf 3227975) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 10994736881380318601250) (lf 119857706958938) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 100949364644900102929432590) (lf 9298276001523035996206) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911023) (lf 11140382756) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 3408241) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16443138197) (lf 954868679756480528) (lf 16443138197) (lf 16443138197)) (node (lf 64327135158293) (lf 113256140750920) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147447) (lf 1044938474622779440) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627467) (lf 878297595318222876) (lf 12550627467) (lf 12550627467)) (node (lf 67623924949035) (lf 8855301932278463594524) (lf 67623924949035) (lf 67623924949035)) (node (lf 6510321693) (lf 990883183862710310) (lf 6510321693) (lf 6510321693)) (node (lf 141304224719069) (lf 115462680232016) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1581217) (lf 1135014320695902262) (lf 1581217) (lf 1581217)) (node (lf 1153027620231151776) (lf 927833888658145320) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7986798663) (lf 828737101985349640) (lf 7986798663) (lf 7986798663)) (lf 3490065)))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 1597573) (lf 1597573)) (node (lf 96218610196615) (lf 963875884313002048) (lf 96218610196615) (lf 96218610196615)) (node (lf 118211393151111) (lf 7600878309163263246382) (lf 118211393151111) (lf 118211393151111)) (node (lf 108807751488355205487820840) (lf 7674737322161552801800) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1946263563) (lf 3457359) (lf 1946263563) (lf 1946263563)) (node (lf 61026184060971) (lf 954848888546885648) (lf 61026184060971) (lf 61026184060971)) (node (lf 53331750412361) (lf 981884780768084022) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507124957392) (lf 14093533220) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 14295474325) (lf 3375485) (lf 14295474325) (lf 14295474325)) (node (lf 93696104730988573316399126) (lf 117654187327504) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14430134423) (lf 1080977167783559246) (lf 14430134423) (lf 14430134423)) (node (lf 13872528070710259417144) (lf 101167015591986) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 103914654638221) (lf 92363809120296) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311901) (lf 6862972514117985091624) (lf 68723839311901) (lf 68723839311901)) (node (lf 778327) (lf 13288333382) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 8560280156475442823248) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2483134469) (lf 3522863) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241189) (lf 13087014984) (lf 57727112241189) (lf 57727112241189)) (node (lf 7181393995) (lf 7896071250339426730030) (lf 7181393995) (lf 7181393995)) (node (lf 1925227) (lf 127552744914956) (lf 1925227) (lf 1925227))) (node (node (lf 927837190347636870) (lf 3539287) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 35737416622097) (lf 1134999473395925008) (lf 35737416622097) (lf 35737416622097)) (node (lf 101553901350691461298454544) (lf 1116994970223116346) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577880243) (lf 8560118003799113007142) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237141) (lf 116561319460899) (lf 1237141) (lf 1237141)) (node (lf 66524816023607) (lf 7822176177757792567324) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733439179) (lf 1117024657037197408) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056315) (lf 114361557975096) (lf 2056315) (lf 2056315))) (node (node (lf 778273) (lf 878304193596047406) (lf 778273) (lf 778273)) (node (lf 16980123837) (lf 8855256902879259574312) (lf 16980123837) (lf 16980123837)) (node (lf 1925349) (lf 15570108511) (lf 1925349) (lf 1925349)) (lf 8658067553))) (node (node (node (lf 11208417415) (lf 3277117) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999369) (lf 116559172075604) (lf 57728185999369) (lf 57728185999369)) (node (lf 7315628113) (lf 954858784957300782) (lf 7315628113) (lf 7315628113)) (node (lf 7584211023) (lf 108861583835156) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570224147) (lf 3195235) (lf 5570224147) (lf 5570224147)) (node (lf 12550856883) (lf 954863182198259728) (lf 12550856883) (lf 12550856883)) (node (lf 102158438020456222074355730) (lf 8855392024062220468288) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662549) (lf 101166478721066) (lf 16443662549) (lf 16443662549))) (node (node (lf 1946378259) (lf 117660831105040) (lf 1946378259) (lf 1946378259)) (node (lf 16711688377) (lf 819740898920677404) (lf 16711688377) (lf 16711688377)) (node (lf 6510321755) (lf 12819005460) (lf 6510321755) (lf 6510321755)) (node (lf 68727732084845) (lf 114362497499206) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1564823) (lf 864791194952532022) (lf 1564823) (lf 1564823)) (node (lf 1564847) (lf 864783493874843688) (lf 1564847) (lf 1564847)) (node (lf 7047258149) (lf 9127100424) (lf 7047258149) (lf 7047258149)) (lf 3195139))) (node (node (node (lf 1138699) (lf 3375433) (lf 1138699) (lf 1138699)) (node (lf 11745452171) (lf 1135026965952036954) (lf 11745452171) (lf 11745452171)) (node (lf 131405666967751) (lf 7600923349557583544374) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856946281) (lf 91266713174052) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10182981046450943836164) (lf 3506545) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16443220117) (lf 1116998268757737488) (lf 16443220117) (lf 16443220117)) (node (lf 1531287651155091476) (lf 116554675683400) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 16712130791) (lf 13959299120) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286173) (lf 107212853280796) (lf 1286173) (lf 1286173)) (node (lf 94905178124558541550600218) (lf 981870486714122268) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718556701) (lf 1564720) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609606975708) (lf 134154378182736) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 417827) (lf 954870335869190202) (lf 417827) (lf 417827)) (node (lf 614467) (lf 9150539916047970631720) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 990866690986606600) (lf 15638257863) (lf 15638257863)) (lf 3277077)))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 1597575) (lf 1597575)) (node (lf 100617059360903) (lf 107215269396544) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575395639430) (lf 819750796135940142) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789404841) (lf 8560280116893024223240) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 85771370446980) (lf 3195219) (lf 85771370446980) (lf 85771370446980)) (node (lf 91277957943850287122169870) (lf 1134992876326060048) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750412305) (lf 7822284280641524072506) (lf 53331750412305) (lf 53331750412305)) (node (lf 1990771) (lf 16375513124) (lf 1990771) (lf 1990771))) (node (node (lf 10256777044238822162438) (lf 3506557) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802102669479) (lf 131948912312336) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 1080980466318442580) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130793) (lf 111062620389426) (lf 16712130793) (lf 16712130793))) (node (node (lf 121506572181645) (lf 954870334661230632) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559227) (lf 7895990182247599030312) (lf 12953559227) (lf 12953559227)) (node (lf 1827023) (lf 14966931530) (lf 1827023) (lf 1827023)) (lf 2105535))) (node (node (node (lf 10000375941) (lf 3195187) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174537) (lf 138551552344136) (lf 31338833174537) (lf 31338833174537)) (node (lf 129207314800843) (lf 9150449847353957941294) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 945832894810177548) (lf 16040943819) (lf 16040943819))) (node (node (lf 26940249612297) (lf 3490139) (lf 26940249612297) (lf 26940249612297)) (node (lf 62126769446953) (lf 95662343831568) (lf 62126769446953) (lf 62126769446953)) (node (lf 16107839694) (lf 963875879145504832) (lf 16107839694) (lf 16107839694)) (node (lf 9224480056519836713138) (lf 114360350015526) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10805747849) (lf 107213658325008) (lf 10805747849) (lf 10805747849)) (node (lf 1405189058262908968) (lf 9150341751067296202780) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 138003542139035) (lf 105014769737770) (lf 138003542139035) (lf 138003542139035)) (node (lf 8255135803) (lf 12348915768) (lf 8255135803) (lf 8255135803))) (node (node (lf 188431) (lf 927848737299611694) (lf 188431) (lf 188431)) (node (lf 1548445) (lf 7600896320263237877800) (lf 1548445) (lf 1548445)) (node (lf 1925351) (lf 884831) (lf 1925351) (lf 1925351)) (lf 8658034753))) (node (node (node (lf 1122313) (lf 3408193) (lf 1122313) (lf 1122313)) (node (lf 128105521160329) (lf 1135023667417153620) (lf 128105521160329) (lf 128105521160329)) (node (lf 1495245659191197708) (lf 9150548926545760272430) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 7449731119) (lf 120956211920916) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403094675) (lf 3178857) (lf 10403094675) (lf 10403094675)) (node (lf 16308986035) (lf 1135007169977434128) (lf 16308986035) (lf 16308986035)) (node (lf 8929206034056162730178) (lf 9150548936441364922432) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712114405) (lf 120957688315946) (lf 16712114405) (lf 16712114405))) (node (node (lf 3959644171) (lf 131952334995472) (lf 3959644171) (lf 3959644171)) (node (lf 12953526441) (lf 837755297430192156) (lf 12953526441) (lf 12953526441)) (node (lf 51133398294557) (lf 122605479493652) (lf 51133398294557) (lf 51133398294557)) (node (lf 68726792364093) (lf 13288439878) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 2214830097) (lf 954870335600754742) (lf 2214830097) (lf 2214830097)) (node (lf 70922862534705) (lf 927833887450136616) (lf 70922862534705) (lf 70922862534705)) (node (lf 16443580645) (lf 74774038741000) (lf 16443580645) (lf 16443580645)) (lf 3318163))) (node (node (node (lf 5033517067) (lf 3539273) (lf 5033517067) (lf 5033517067)) (node (lf 15771984011) (lf 138549404860512) (lf 15771984011) (lf 15771984011)) (node (lf 113813078204559) (lf 9150449851752004452406) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722695729) (lf 114354578391076) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1243039678521843716) (lf 3309941) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 134152768077972) (lf 117653516124176) (lf 134152768077972) (lf 134152768077972)) (node (lf 134704470319253) (lf 117654187327560) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880247) (lf 884784) (lf 16577880247) (lf 16577880247))) (node (node (lf 51131384569877) (lf 981891931620196380) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001394393259) (lf 1134992876326420508) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733455517) (lf 11946156082) (lf 121510733455517) (lf 121510733455517)) (node (lf 1139548161054572732) (lf 134154512400466) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1315073083908046852) (lf 107214866743354) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1728707) (lf 981877084186689576) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 7674674271766769500168) (lf 16577781959) (lf 16577781959)) (lf 3375389))))))
set_option maxRecDepth 524288 in
private def p35020 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x148e2ce852286530f54194432d87aa0cb21d1c3d307450b8e0fe82e2850707ec141442187f6108220ec3fb083910661fd841888370fec20d444787fa111a224c3fd089113961ff84e487d70f441f543ed87a20fb21f4c3d107d115462cd85508a9b166c2a6454b8b36152a2a7c59b0a9d3ede1fe8fb6a17b0fec85e50b786a242da841c3ff21050ef60f683bc9fdb0f547f6431d83f20c72405c80b038522d646888b4908b242c42250c58cce1a52760cec11d8d430e0f783ee91ff1fe447f50c180a642ec11450bf8c0217e439a50bd80b6180c21050bb816202b401550b98b86007c11450b787aa1bec092832ca16b164c3e285a4a1630e4485850b38e8a16043bd44e387fe138a760cec109de3912858c56b212142be2778f78915f1ef42cb90ab098e22e445d89251236231c45785a50366143a856c1e311a60614403c869100d42460f49090a157058439f84c70a6542a63a383868b53164c2d450a78bf218c2852c1e72139428e33186610b9d42861ea81250651427e0f1856b213b164c3de85a521371c4484cc8cb1213242c48450978b26078c2b585a489c71af4271509582ca026c0d250938f921de2271c0ed09c542462c987c50b4a405c1f2508f87fa191c2e7438987a60e22846c1c5039a054a418c85b1061422e83e908983d607340d4508781c61392842c04f0455420e2cd859d09bd420630085fd0f5d41fe13a838685a707dc169507d83d6054a83dc2bb187d41e63a38388a01f1f2480750778f960fb283ac3ff09c5238e47187e7918a1f9a839c125065d41c61fd85f7083941be0fc85f9044d41b61e881ef076e0fb2835c0a705410e2e1e9838aa0d30f4c3a3838a855b0f5c156506787a207b41f450658552418e337866b0b9d418671a8e3908a238ba7dccc4b198e0adc58348d988a63e0a419c1f500fe09ca416c0d5007213bc7f288239fba03ea3fcc8c50ff11fee42d87fa8fdb16fc2e087528de3180c7dc42138f961df208dc4b503ce1f042c98659079e029c1b288c7119a249447a88091066248c3f688f320be0a8406380c90d121a2c13685eb008a01e4017863b0ba609cc417882d118a240c3ee88d9104600342d9821302361bc40e1879502aa1cdc1c5505f8cb20f3c15d80a7053d0ef61de87cb07dd41763dc83e2a0b7164c3e084b50b4d037604d80dd00a600aa82cc5d920af00cc7f850558bb618ec0fa80791fe609c4829c8291025414641e87f2a09f40c43e387ae8e431c8439887aea09b01fc138483d922620f2825c2b5057e2af2824d0490bba176c7c550499d3a176474f5047848e08ec73750459cfa08d475550439eea17647bb504181da139a189c3cd062540561e49014a07f0c647dc503d810e111281dc16902ca111281cc85d206f249441950358b26169c0c190339192200648d8800a0631d0c3a085cea05f39fc75682351be908a60fc8228a05b021c2234fb983f23ee2815cf75204a3d8a1f8c3d107e140a60dd80c6a04f1d142c0877ca04b115471850238cb20ad434544878b3e02d42435021810e112280fc3c50efd40763e387af0e82190c2e7501b9eea117471850198b2607a480a85a7202f2194467c8d1119d40560f483e6a0271cfc0b08374a0230f4c3a7900f8cc21eba806c59b07a61d443d741af8db61dea0d6c1ad038a06ba102c5d70409402e2f8804908214026101900780da401640a87e5922a1f92801c6670d314006023806e9fff1d1c3d74ffd8f921dda7fdc24f04053fe612482029fef1d6c27886cc9feb13a407d4ff383e200dc1034ff183e2081a474c90311d13fbe3ae86cc8fb71f6c47e86cc9fdb1c14098832c9fd719d425e4fe9827e04cc0ed4fe789de035407e4fe58bba081a7f1c1e3038616944048925118d3f861fc86a101aa13527efc0fd1fbb20643fbc8eb0fed1c6638c87230f5d3f6e33286989fb3199c1564fd7908624944824fcf8c563f2e38f872f0f5d1a761fe8fca863b17e412d831d00ae08aa34bc6970f361a727e5c6470122111a47dc83d122623ea40fcfcf103d3e8605c8fca890f19c424342ab87ae0aaa3c0c59f0ce2122a06ec189032a026c0ed80dd1f411dfe3bf87970f013e860fc809f005606240ca8fa09fab04941a281529fa7167c2434881904e21ce462887290d7244c44047d58faa21aa7e8c86b1f9f244c46f488d91ea2232414c91310513f362288efa9db7049c0ed48e18c7618e476d48a38fb6228a436c5e9081d1f663ec88e090831f6c420483f8fb221b2410c821122a20fa7e5c0331cf91f7e3ef882e910b245441042a787ae0a9a3efc7df11093f26489881e9f8f032c7e2c8cd1f8723d43f6412b825604bc0154fc1825a04a40154fbf8246048401543ef87a20fba7dec74502d215327ddc0a7056e03227dcc05b04550e8e1d181ed07dd1f8e4268925122d0f961e483e48fc3196425487c10b2a029c0f385a7118e23343f187e111721fb44798535018e11543444fb782ca05a42244fb59e6a115479f4fb387fa3d1c22a8f509f6307e400f85c304593ebe0e481cf0355080e0f882029f5b1e7c3cb816707113eae7d28a21129a0aec4dd4fa59f4a272c15b896095770ae41618aba9f4f3e9c5858fa99a0e12ac5824b0b8946129c2478b0a9f4f1294254849319dd3e9615c82c312813e8e0298fa180ae076a7cfc2b905862b2a7cec1e907c5) (ReplayFast.packedGroup 6 0x461e46385a8a30b09d4834518384da45460ac9150a303058c0b2802aa2a30e548a841ab82d206aa449c8bb112545fe3088069219d45f60b39068a2f71e643d0877c851f0a0c147511b8f720e4c88d51798dfa1eba8bbc4330cbe11b28bac74b07121ade35b87aea2e707b48b8c7d107dd45be3ec8814a2db3edc245515582ce4552229cefb08a63bd28b5c645050545a63a7838aa06b029c32c9034a2cf05641c88186a2cb0e5c3dc83e4a2c721e4216516183be456c893c395224d457e7e188cd0b45457605382b7018d456e2b887b70b4d456613a87970f360e2c0e79118a2af23344798fc3118e40dc16080a70cb2408c48c82430191046e15d811aa2ab09d48a9d1190f460e2a8a8c73b06ed453e0f487c50b513b6e2ce8edaa29b1ee41f2876711fa217a8a5c87b1199452608481010055451e4588510a28b02840dd868ca28706ec88d514182b244fe0c388011192168a89ecfc50b5144ee81b87eaa27307540a951378e7e10cc29a51359f820cba899c0ab08dd44c63a88550a25f07bc896c35f07e144ae20191298de60474288512782b215c40f188c9100202640c35125896a0b0c8795123824a0cb2890c0a908de109c345511f856e029c88d511d807e027a88dc3e521f2031a88cc2750555445e3b38807124144560b08534a2270a0c145511184da0a2a887c04f0451433686685a6a05340a40c3510d8bf208a2885c1690a9d442632b846ca20f01a406451058c06107a881c1eb021a069a880c1730ea2153a346c37704da0aaa343c68d0f0a1a1a87fc1e30b4d43ee0f090faa1ef43dc87ec865119e16a287dc7c307c943e63f78864a1ef1f141f250f5a066061a879c7c507ca43c680b85a6a1df177c31850ed91e61a2a875c1872066169a874c7450a9d439e32b90e5880611ba871c13b03b54386201842ca1bf417403a50dd8142032286dc15b0e72131c29950d9919e23da812d0250191435e33382aaa1ab19c415550d38cbe0a82868c0950515433e06490250d15200e0c380cb1f86200a866c767219723f446450c1a0b642ae7e280c8a0ff090c741507390ca233c85a506b9062203a832c1ed07e14176025804d03b54136006880ca09707bc1f8504781e2054a7e3c4b51f8e416a822c1c311b540d60638689204b1fc447c501d8cca1a6a80dc7b70ae2432280cc6670551214e42988d2a01f1d942ec876682370f4c08d40dd807e03727fcc3fd20393f8e2c98fe28fc3155c3f048af8dda22ba7fbc3d520e53f961eb90649f77078c81a4f9d83f24302497d047208916963de85a4925b17647fb492b8bba3fba494c3c92031249e80d8f70924b165485548d988aa236248dc743201d24661e7906a922b0f5c83f49138582412a485c3c920b920b60f8882c920718f4826486d87ea21b247ac0391fc908160f8820491a3113481241af8f8e06ba462c5d71ff10b460fb82d083ff07c40ff43e787920f9a14fc3cf053d09be0fa826e84e707d4139427183ea09c221ec3f7087922fe0f28fba8b4f164c2d3440b87ea102a208c3f508210c561e68314841f07cc107421183e60842106c1f304190a861e782a0862f0f3418b4311879a0c421b9c3cb06e508060f8820085ab07dc16a486987923e721f1c3c907c50f861e483e089a70fe4269440d87ea1032207c3f5081d104e1fa8412899f0fe426744d787f2135a268c3f909a114d62ca853488db1664236480990d22022433c86910cd214e4348852909321a4424483790d220da3f8c8690fe1070e46881c2900b2344402489991a2226243ec8d1117d1fbe46887ee90b7234443e481d90b620723f4c85b0fd1047e462811e801b231400648a5918a2292479c8f511e5225e47a889690f723d443d48ab921622aa458c90b116121e6485887891fb246c48c48bb923622ea445c91b1115213e48d884e91ab249446a47dd924a1f7245cc925117122b649288ac91232494448484d924a2132421c925108523ae47588fc90af23ac42b484b91d6212a441c9031105215648188549077240c41d4839922a20e2408c91310211f4e48987d2913b244c44e479592561e52491c92f0f292376493879491b724b43ca48d792521e5246ac9230f2916ce46b85b2902323542d9480f91ba16ca406c8db0b65070e40781c2901320440e147fd901a070a3eec8090385047e3fe811e801b1f7400647d78fae00323e9c7d30019081e0f885d9040d0de61e5837886e30f2c1b8437587960dd21bbc3cb06ed14ce2ca85328a1b165c286450f8b2e143a288c5970a2111ae2cc846a88df166423744d587f21352864c5930b4916862c985a08b47164c2d150b583d242d2854c3d3215141de1e89076a10b07e4842508f83f6423a83cc3d320f1421e1ff9086a18f0d54836503f8c0640fa82dc1e720b540563e29014906718f4419503b87fa40ea81ec3fd2079410635e9040a0430ff48104ff38bb63fca809c3cb202540b61fe902ca0170fd48054fd987ae3f627dec5811f790aa61eb82a8855f0f5c157448b8b3e122a2a4c59b0a91112e1fe844a888b0ff4222444387fa110a242c59f0909120e2cf84828913167c244432b87aa0caa197c3d5065d0cc61ea833089bf0ffc26f438d87a60e321c3c3d3070d0e161e98384845707e4115422783f2089a116c1f90459139e1ff84e689c30ffc270422583f2089220fc3fb083d)) (q (ReplayFast.packedGroup 6 0x358a3fdc8a70ff603ea3fbc7f701f54a8e7e48210873b0e74950c5db1b794a261df8302a507004c010809e91c70ccc181439da506238c6da8d53073a355a928c2311aed0e7601c92511b4e03546a783d307aa35dc1188203103620643fc88eb10ae4a846b98285010a49fc6c78dbd0b6e171c17180131fde370c1748d8507b60e743aa809f02ee03f42749288873b4a4c1ce4fef89de1a847f752a1a4a2369c136882d1b864a7e1768288a5074a0c2e382eb1aa60a2493fc3d307ae49e2471cd4f046e080440c881511d61f646de927f1b7a353c2f582370c0e08243d6879f07a2185c4718dc305da0ba46c78d850d2a35dc13183db17b14a766b9929b852a35da471d2511b4e1c3c3508d8505ca0b9c6c78d5709de24aa036c06d11c61862948c67f0c2d4a1e2f486189ad31ac483a4d4f9ad24a1c6a752898e521b9a943d28725120f541eb85f9045a0064021800f20de08bc12e8d631a9235dc01981ff103620643f3885725214a662e38282a52301ac94880bb1b7a36bc6a9809f02ee06746c783db0ebe0e7294bc7e5102a07fa94ac7290c554a4e0bb809ea52302ec6a9928f833e027a946c2032517206c3f3806aa5130f541eb906f04b63612943c3d507ae41bc12d825d03954a1627d9074812f025c3e94d4f9a9e36d42eb8d629a9f353c6b4528387a60f54940c0e105c549f616182bb1869324619a8c90a46f0f6c1ce44ff8d62038c27f90749a9f353c9348d951b6a358c6de85e9246e3524213824f00664a041015237a4d236542f4923704b208bc6bb8d850cfe1c3c100916f0c2d353e6a7927ca50320543ec861924ff19fc6bb527d87a60f541eb8dc31afa1acc17182ed0042006c11685bf24f70a0c1444d4f9a9e36d293cc085050549160d182889a9f0f541eb92791ac6353c6e18d491b7a48dc027822f1aee08b433f85b50b7e17041008817102a23a43ec86170e1249ec27485051aae00e4922527b9b7a1b9c3aa927b0ca618ec6b9527b87a60f5c14183c1010a0a426a7d26907aa0f5c2f185e9045a013c6a75279a4f2093c6b15279a4d236546b19271884e00cc938527787a60f5c93ac64701220a0a939c67f0c3149c60239004a4df00cc10247e182c21cfc3f0526d8f8a155c494526b907e1f5a922c0d324893fae2338fea9617003440d4afb95f62c2c6778495160549a61ea83d724cf180c02d822ca4cb006404f5263903a3fc2930c4710d39497e1ad8262881717a4205525d8a6e408292dc51324b3014420f525790463fc20ebc7550b1d072e0eb81cb02a5495635886e6a4a700e407d525187a60f54927c0ed0d7a0b8a926c0952221492e47486528b1b14dc2c65249906e248a923c7f901f5491607d8fdd0409104621385e9008e1042921c039248303ec7ee8202a47f144c91ec5f7083d48ee35580db09a548e64758818a46f0f541eb9235809e08928e8c65923a148ce1e5873b11a948c60fd81f9055148be4fa8a450e7e05841bc522d8fa244ba915c7cd0c521a5235bc6bb0d6d48a663e8c7509622b42913c73b0ecd489617080ef0d620bfa8d7c02b217646ba911c03903fd1f8615d87e0a44302640ef8186a43f0aac15682790432173a90ec6ed0e21486e32c84b305761a2a90cc7990f4e1a528e4c1e7015247242d448b3815222cc4568897118e11bc3c29206a42f07bc1f4500580de4014101521582e61d442a650cb8f6e432a87cd0f907cd484e0ac92118e760dd2834c3af20d1483e3db85590b4d3e562ab843309223e52906c7c5240d482e1dc83eea413079c24f9190a40f079c25885a8a40b1bcc08e8314a40715c40c351178af2445a900c81d101d47fe16586c1060147f64798794a3f7092c7415117872a445a8fcd1f923f63a2c1238eeca3f709541278e78a3f337bc70082491ba547de7e0802b05b20cb28fac1e302b6156c87ad0f5219147ce0988522a3e31bb438a51efa0c223647b340e781d6039c0ed4b8b8ada15bc2ab8b8aa3db045c0d251eb8ada15bc2b38b84a3d30ecc1f7435386a61e6c1f851e782ce0ea40d251e587a6059c0ed51e382ce0e2a8f0c671016a12228ddc11d2375217e427885ea07340e414f517d876245f28efcce5198e125c66751dd8e7e445257dc4910956128c57d503583ca417c3e1903710ba0f9a31ac1df0f6a026481a46338c6616d431a502983be1fbc4029028a3b702640ef84ab22b647667e280c6a30b059c8c251d78162087c15651d5820a0444015513d83ce44f406451bf8ce246fa8e9c2a703aa0cc28e8c2bb0d11473e8ab811a830b46c40c251cd8ada15e45c651cb82520ca28e4c46d238f225c46650cba192432c3b251c58152029c62950cd8f6e43328e1d0bb055947061ff83fd0a9546fe05a82aca37b059c0d451bb8de60c4a8a3d147112946e608e86f3208946de0b681daa36b153c8d9c1cf1fa546c64028850a22f056439d9117030d46be13b82aaa35b0f2c42687dd06ea0464165832ca357073c2a751a9842a0aa415387a7234f0754197415d82ba0dd28c6c3a12319469613a90d5816a43528d1c2090c0e09a28d0c7a50ef945d61e99174a33f00f482e802aa1e707a4879519d82e60e228cdc8b11195466645d88c8a32f0f948cac1872327201443251918152031a81ac64f2069463e3e49002a31b456413a83ef038a07248a9518b8f4644628c4d12b115a) (ReplayFast.packedGroup 6 0x13bc47f5325a3f209141298ddca64701e431d8270a643177c39490a6a63f17cc2fa87aea41707b4905531d8dde0c4a98dc27525c14c66042808105554c5e2d391c708dd4c5601080130332027a989c1690a994c462e185bb0c554c3e02c841aa61b07340e381a6a61717ec20e530980aa076a983c4a3094e129458f530584360cba8fdc25104ae47ea96ecccd0936330a703ce07260a109c96e53059c0e382c2118e109c0f381c96e84291ead4b7696e8f72842317ac10853039ebe3d843ad8f5aa5bb10a42128f5ca56308d494652418ab643228dbcf4d08a23d1a696c5930b2e34b2890c6570152219443187ef113223cc89080c8a2cf19a42e750d98576029c25a91d920b524a63e28928a0d31acc3735053811e14f42244fdf8b3646da6e0c7cf25b91a360aa81cf0d19249649291990b4536ae0f181869b3307848b34d7b8f7a47c247fc03911fd35b635182d29acf22742694205840a37026a6c0391fbe080a30dc59f0975112e06a9242840b35b48298d670bae081430d80391b3e36ac06a9240840b3664303844b028e353421382051af5414e86c8d66a0031ef48fa4ffb83e223d482989029b1309d4834461b9ace00e42eb8d6d0c3635342138ffa8c3713a46b380390bae35b42ce81511b12093410192b1102a1f642eb8d990b3e186c30b84230cea4c0a7fdc24f20021f9440a8ffa91cb00c480042058066175c93988e5103a08126b6c59d0b3e35b2980cfdd24a540f67f88d5f903603d63fc80f49abb00ec042809e9ab748e41014d51808a4012225cd5f089635442cd859f1ab611349808d5c9ab740f46ad50838a06161a7e3c1e71f8d367e27d90828897367c22590d09b3f370422a8d9e918b00dc46253038972369289ec5eb008a090c108507383d21f1483983e6a17b127c054913c9b3316742cf85eb0bd235b66b690bd1b3143661248d7a8d13436434448d78e22242446b48ff8d4223fc7f353018f561e742cf869509714bfe84c8716a5fb05dc97b52fb8d461b3297cc59d0b3e465a225c59b0b3e0244323844aa5ef1d542c552f587861de23c2c7850b4d4bce4848716a5e303ec47fc8ff0d994bbe08b81a8a5db0cb419782db043a173a975d0410a0d40e6055865f20714ba63e084b520b64b9e86c868aa1db43b443152e5852a0842841c6b121054b8e0d28586a0830ffc820519780a2106a8a1c579095a02640ef87b5072e0b0c8a19196a5c31d440b9838aa5bf114c71452dd83de0d841f852db83f2098a882c05b22094b662c985690d92169496bd0990e294b561d590789fff1f247ff52d3869a0cba828c0d30d4603ec82882d4a50b039c942527384aa49ca968c0490421498e93188a6a59f18bc31886650e414b362fc92a48d4f1a9c35583749fe73f7c7f952cb8f4e1a4a964c7450a914b1e3238448a58b0f1414852c38cea130a960c28b05220e9c14152bf875a0a4295ec04700d54aee0a7813d03b54ae62c281690b1d4ade2c2858f256b05a42a852b388ce12ea365c7550d9549be127926e840b093c10252b18e1214b2207c5e9084e011c207524781aa491a952c31904554a863a38778a53717a4213861aa4a30b9414851f383e2229c40e88f4a10f1424296482390463fca6d3c7a10f32365637187789aaf1c148f943d18b6e16d4238841d078f006422342cd806e00cc6e3420f84f605bc1c240fd8a6e421a03dc8d5120a1c5a003c00709d2358c1ce8d4f1afa354c6ab807b060e361407e820f00720e741e38d7c841f17746ca40fd9aae00e407e92a11fe103f66c78d7d1aae034c01c84e910361fe407e817f1b5e1404180407b9a9e49440698039253a370c03d8d8f03fe034c2748813103620f43fc82d301fa1aac0bf8da709fa36ba03dc03901a6353c1e8820e800f358c1ce8d4f00f635f46a98d57050a00e40698d73000e0b3494d820ea53b1774351820305a61aa641e8812859b49446a7420f859a204c10185ad0b560b4c410820e859b3f2441e92a4800f358c1668d53073a35f46a783071b0a1aa40038d9585e6370a003cd4f050a35cc0f984ef09e2369c6d788f51b7a35dc409863b046220a47e4890304e2366c003925d0a6e08442e384df0be2144c6ca46a99a9e354c1e8c28525390b366a992b3073a35f46a78d5325620c1c6c282851ae6034c1c781f307a60f5c1e88c2b186a0bcc1668dc3077e0f0447a8dbd1692317440981e10eb620f435452b3850a35cc94d8d4ea5630a146b98d4f07aa0f5c94d8c18a55f0084141529187821b9a93fc1e1232d464e1ac82fe8d530b4c16a830706da061c8c9890a8d4b034c41143c781a6495a0bdc0db02f50b463ba858e82f71aac26a407b9b1e354c6b1839d1aae00e46be8d471a9e0be4180817b1b7a176c7f888131036206440b8815105220f43fc88e90fb201ec6b9927f0b6e171c6bb86e704621c243958db50bd64a4203dc85701a6353c1b3863b00f60b44137820b255d05ee6ab87550dc61b746de80391a8e176c7f888131032205c414883d10ae23a403d8d7324fe18dc2df8d770ca619fc33a862b1b6901ee0698d4f078e0d9c31d826f04e60b541cc839b05a2194c14e829b00f61a9435487c302f60c3482252af87a60f4407a839706b22eea956c7bf0e2a0f9c955c86712214aa63df83e6a54f16dc2e386e6a237079488d52a5841e16bc169439d873a))) (q (q (ReplayFast.packedGroup 6 0x4d147eb8310a8d71ef43df8ce2a6b31efc9ac54698c9e2dca26cc54f09b2163aa33c159276d51963d182850712518a939c5e924e540260199008a00f00cc80381fea60b4c148fb54638c820a0aa30c5df230d517e2fd8418a8bb007400c800f04363f0402e545b8c820a22a2cc3c10daa424aa2bc1fb051551563df87c31a19514e1468389050551463648f84a89f1b243278f8a8ce71eb43d187ab0f364c7c8c385b70ce5512e524848f146d2d9e5a28b6716aa50745b24cdf9876337466680ab289531fe6638cdf199e451c63f543f8f5a1e8c3d5879b287d513631f8446a897330c666914718f951264ec89bb1426283ca0e8a18a88f1eb43d59445810602040ed544389561244555544180aa10729c9c6ed08064e4c288543fa10208b2a1ec56b202d50ee26d8522a7e705340ed53ef957a30cc60993f327de30ea9f9d3f3186d50e60f5810b06b2422c0d4807300e2058c0b2802b03fa0be2a15c11d285550de089852ca86b0b5c96a9433839a0cb2a18c63f20594f569ea8a1ea85f073c1c6542d8922168a3f1c7e3244d50ae2ad815b1fc543ae2b790eaa76f15c49db9202a8531cec39c8ca1233a3382a13c56f1f7550961d4933d85be4cf2a11c33304c14bfe9e386ed25fd474e0fd81f903fa474aa10c7a7260a3fb4098930b27f6148aa0fc497080616a48e39132a83b02ac24b9146a837181c9d25419868a4fd2a0bc1e7093e16a245dc599224a1cfc45d5415892245528cec2df23394dd6196832b025a08a23fed3750ff9504e1168260a82308b4134540f824e14b2a06c1670752502e16b8388a81307e40fe832aa5eb1e8c3cd92f4922f48cc39d8395122e1d9245dc8bb11b9501e2bb8185a4260e540ac8184a30f17cc31551678cda459a3c1c0a9080622cc237851111221e0c8c3540585be0e22a01c7b30d921c52a00c49b228d4d5608e9354a7ff059c96a53fd842e0172410c60d27490b5641082d4a7f707f41ff86bd0b9d4fe616d832ca7ef0d1489153f585b6448a9f9c0a9228d4c96992825123f14f5e9eb8c40a7e305a427253dd8f6e4f729f7cc33092e30c29f6c169034d4fae1ac826aa7d30e4c39d93e78d921d929f2d3c90d2d4f8e05b81daa7c3078c54853df8f36412a9eec56d0b41224e892889322a94f6e2a881cd0a454f660559147823a451a9ebcc3f0d9230d29eac491094632ea9e9c73b06e5451e20186f3228d4f4627c85509d4709241188dea9ce339c47514ecb8c2610ba751cea304623b2a738c249047a39c29e7c2550476091c73a53cd8ae611929e5c6c909e5442e2c0910aa793199425d53c78f7a16a28afd15f01854f1616b8aa4a7870b5c7f653c18ad6168a9dfc54f277b154427c858ea7770ed48b94e3d8ade026471e504b86aa412a9dcc11d0a1d42b685685a6a76f40cc86453b58f7a30329d9c2e305fd4e3e257938e904f209c96853b18f6e15a486453af85ae0c028a3d14708dd4eb62ae84331ecd4eae2b88397202d4ea61a183029f2710cc7c953a782a21cd29d2c33726894e8e2ba8e34a74308541a18262a73f0b5c96a539d9d36091c7084e1d9c3a1f9612a82491bb11f5e3f287d6a7370b2c98e4e1d9d46091c70e50f18f8a43c4434539988061bb428853978f8216a29cac7c10b414e4e0df846ea723109c748538f8c1a4cea9c6c49726a14e2e1c081daa6771f0499d85a8a7133ed471553878eae23529c2c5f108254e0e0b9816b09c94e06098832ea5474a8c409537f89621ef49be524ba496205a9bec1e70b524dee7e280c2a5a317c4968483990722054101537983c20e5c485535f8e664d7a9bbc8b9224936563d1879b1b294dd6422931c9a4b107405882a6991f349466b8337191d4dce1bd82fea6e32f6419b8bb6a6df094c11c8e74a6db015c115536ba6d6380411e8de2a6d7095411d8eb6a6d3094411c8dcea6674ccc74e5343a6863a7289ec05b0451207e6e7823d1bb917ae2f5913d103e18629b3c6ef25b14d9602c851b083d4d8e33f8f74a6c30bb42f0500b863a076a413c82710e6402a9afc72d0bc1458e8b18894a297452c2d4535d8062375a9adc7bd26954d661f192f3a5e621829abc1e926954d562018510a6a307a49a85353884e3d7a80bd0b5202e21a29a8c7c521fa21a29a7c11306054d360a38302a6974bfc2d45349842a4b4a9a3c4730d394d163778716a6873a642288e92a6830144838533fa13216a299ec167071101ee377807aa67723344798684a6731ccc3195337854a19ca99ace9308aa3892999c45b1c494cc6239902ca65f014420e532d81a635b2952c5b90b6a0c64952801b05c54ac60b180ee81bb07e406e528580664ac2890c4b322413fce01b8ff2904700dc4114d9f9b3e4a128d7d231235d487e831921e924b155449252d98f664b62939c5d324e522ce24d88b2a393127c8e4520383c6480a31ac4ad0c69447e0f2911ea483078c92050d983ce43628bbc0370405457601c82029fff0f4c7ff5035858640d28aac0ab22ed44de1d69154a24b058489b50e783ca457224cc49921cd436e0f391248abf157c86d45a58b261692990c25d26414cae3e883f0a60b04b498252d3824a4b4a909c395242546161d79184a2cb07848b2515b83c6456a481c1f5120523d60f888f490d31f1443450c78f96431a7dec59b1f794ca62118e90a64f005400b90a291ff) (ReplayFast.packedGroup 6 0x523c15b8c6c982f0adc62c4b6795de2c4415c8ac295bf0e9c1c54acf8f3644bc2628b4315be12ac1ac81e7159e1ef404a85a9119a3f0c60b8b670185305e33280a9014e26fc54a4b6b83ce4f1a5b3c05f04d52b7e5a1866515f60d645a18acf098a1ef454a8adf129a2d460f485a895bf231c44888cb1162199433186610caa2a5456f85bb12a6253ca10939312ad2d0e262835925b61e6c8978fab0f4e4fac56f803b024a4c140a694469637059c1d68388961b51fc57c4adf84d6098c027943e95b723f43b04ad989522bd256ac26b04c601c41164acf898a1e6c8978f9f159e2a563d3835927d6098c96d8071287e4fd454a4acf9846259254ac665214612eca3d4a8fa6f6169a511c7a328b251a485149cd8f7a4bfa4d8c2b91519258e575848f15d9245e07684e48f07510429144c58f3644bc2624673821641f2262c3590f4e19cc3128661098a4fd4a049491264e428c93c802505120efc04f44c58f06258c33986250c0e1e8c3cd84c528b20f04849877d05121b042a981fb2146276450f8c230dde4292262c5f306b219cc31289630f0626c433287a30caa288c3d984c5290a330c63a8a0b1976164ca0b83cd0dde428c46388d524661ce464e919d198113162f983590ce618944b187831362288c33286610c0e1e8c26289cd0a4e2a3c48b86ef13b2516c5aa4a8f96da287c99e4917922e029c3d980950962481c9be88cb00be242413087111f621b24a2d8b68939b195454a86552892516c5b38b6a922f26eca2d8b44898b17cc1ac86730c4a258c3c189b114461ecc33286550f4e077c48b8c7d2452304c63b92070ae2029ca0f88cb262e31ec45584010a4e049c2918c79098a4f2a48bc5f306b219cc31289630f0626c451187b30cca181c3d18655079a1bbc54780a7159e149c4e68a1d199a287c66a90a30b321b242bb89170e22328448283a728522352567c9cd152b4b7466f49cd82ee1ecc04a84b113992a3e332865518764fbc2938c3527ae427a511c665012a289c6738cc918823344a2d87bd092e029c4e6d37d00be0984932822c9363199433086550f4e47144e68ce5144a331c6678ced23be1edc903945b214631fc46588c716e2149c09388ab112215c466c846f0802148c26293fb0d6213d407882fe8f07258c33986250be6181c3d18a230f0651641e0828903f62a3c85147838be619cc312896314460adc3038095152a2a3ca2d878313612a3e15b948513662a3c4e449b196862d345478b468f071efc0f286650f4619541cb948d183e26c460b93b7200247240dc8155183a10c42a889b32146305424b878309b6306a54acc2518d23134547c6ef066e4d2a511c2b70cca02543d189cd139e516c8518b5128b231bc1cb87b9056e312c629849b238a079432a87a718ce288c2b8948b23ea049c200943b18c5258e33986250be6181c3d1896315ee2b4455e894b129a1bbca2d90a31522516457c87b30cca2bb4575865515e6078ca0f857121922bc4465852712122bbc364871092c719cc31285f30c0e1e8c3cd89630f7e2a3ca2c83c121261df414486c10aa607ec85189450dde1c4448788cf216a521a547c6250cca19842f98607012a1e8c56f8acf151e4cf44a2944b16362572547ca9315322a547f48a8e959f19943d181e1072e317c19b8943128a2b545698adb2146125c2b8900122822b648ce8ace95bf2c245918adf161a3fa624b8b1b8dde0cdc9ab4963812a1e8c4b2896328b6428c54e945903c22c6c59487b9072e4edc590467386b217cc30380950caa1e9c7cf867328c218ac3349469292e3fa496981252246524412e927905120e3c175815303ba31943de938f189212c499d82c3056e31b45a79467185d4e3e632907b260e526c57a938f15f1526ea3f938f1536519c5734fe986b251842f9862b0ce6525c2dc87ad0f564994941822d04c200ec04f80af010a020c1448fe929330e9c9d95497877e042c181549591aa1d5c388549385762d12a48c7a30f4e0e9ca19c2d728660e22a47cceb05763102a2dc7a328b55236377833726b12c6e0ad8159163551a61e08d94a6774cec6758ca316de519e2b89140a6774cec15d94691882519c613538580924e12a2dc3bf28b64cf2a45c7b7262d52261dd8212a697079c9a553578f7e4d5aa00c1e70dde4d2e3de84b12695317e0f093ab26b21bbc56d4c23944a0adc4e74a23a38a288c15b8c7f199e126c6634a23a38a308c6258c532802317a4e6ca23056e2732a43c95b12ba428aa42c9bd056e283aa41c41700b94cf61df933d051151fe56682b9164d4cf60fd9279267a173a58dcae9233a2c6a624d47f189141ee575907b160931966329482a67712d499d4c6598ca0b0ca435483a90a2c7a633cc67056e3392632cce3056e319283dc2b9157d3e7ea418f9f19d20adc6354f9f9f3e41eaa41d4831649521e15d8c3aa90b2b1c15c8af2a9073e7c57b548185120fbc04281c528c951fe16182bb1861008e00a8023013d51f662382b71605499600792649893312415b8cc4a897512c24884a314514f6e3d187a727b551ee3128696a33b0e9c8ce547987820a42a3bc7b319cd083e1d382d7041d51d636a82db05f551ce1df8290a2970234a31442da29610b29c7c64f271d51c63df83e296bf0e4c5af4f9b8c9e3e6aa37c5fb0841136626c8550a8db193c8664fd78dde)) (q (ReplayFast.packedGroup 6 0x1bd42e754f5871e0c0a859c7c70dba42ca832c7cf06ae419287cc1e521f1433e0f280a90f86195c25090cea9e70d741ac8632a9e30d447fb50f9a1f20322a77c6fb269153b616192d2a0db1f2c1ab906ca9d70d5c1f54eed8f823bb2a74c4410915539e3dd84b51dda232c466890911e61c443c7868a9ddb079c25a85a89d07025400345218a42016420f42b985722e9455982b717b12d9e60b8b6684833bb4741824d048239a2a72c5ff0f5d538e98f862aa0f753343194c49989241ea15cd4e305860ae455054e397320aec55354e1a20a0ab4338945ea9bf042408083d72176076c0b29148a9bb48c401590bb009e0ab2a6dcbdb156a0b0c6064eb78462091475b54d983f20aba9fec07127f9535e0f283e4a9ab0efc08581aca5bb1eec96e52498b320f3c32f92490541534e87c80c6a9a304940a952258072357c10145cd8b961734912802aa99f1ac426f54cd84c217e431554cb8b8218aaa64c5c12881528e03a804b00a21222776ceed294639e202ac41f00aa3f4aa63c05100e94bce97983e6a98b190c22154c38f461e5c34a52ed8f7612bc976485390a61692a60c6dd297f0f043bf54bd803249eaa5dc7bf297307a487e52978f461e5c34c4db98c4618748184b0b8c3e18948184205840a36e207fc6290f9a1a6a07cc0bb252e01aa002c0ff000a03e20ffc1f1046a011458581fea96f096c99c54b5848e529a036c0470cfe174c12a85e9084e01b2a59c0d501a63c8aa58c5f3252952be1c98b2ea95b2cc45ee8395177552ae5ff8c0b0aca2cea826c56b209952a66858cc3072e2de2a35c6e5269d50ee98b8f3c91ff177447f4fef8bb23fba31ac2bb0c6922be2aa88ae84f709eca1d4ea78c823a9a60fc7bd183d51663dd946a8e831d04a2c53f98dfe4fe2899c65f2265529e2ed9176a8331bfca0c54258e965092885c74522154e063829380a27b180c89e53318c7e4cc2967c59f259d45fe259917ea8530fec9eb4eb18f461e6c2f987790dc650a2741ceb104663a0aa07d40f1913322419c833b18e932266448335198d529623b930aa94708dc754502ba056113e227845b089a38baa50cf3f1e6e116c7154f6b94d229cc2638a5a889f38e42278f6a9e172fa42548be69ce339c4785549f80a24c2aa4eccd516d2156c669549b894a347a68bc4a50946123c68b5499809e516aa47c08f0a8605d2a43cc2b186a0e445a4543b82de2b7a9e7d43b1c953c2e73f8f0b046e3ab2835c3c121253b363d1879b0ef92ec619b8bb09933521c19a833b19313a8e9e78ea3049e08d476645fd8bfa089a6fcc63d20d6240a344c7c10d11207e40f8df8a81f2f345f58337175d4cde16b90a89d9f503c5ec4ea78bfa4cda710cdef1dda090c7544e01a1222f9a6f6cbcd12522f9a6efcddf1d9e3a9c11a8e209bbf38046ef82371bd938061278e00a90f339419c8c7ca8ff2f5c5da8337181151260f481e316614e564679394a79f37a46ed82371c3d41362aa8b38a00f01248264ea39d4a090c7394e7783f60a2240fd3cf1d46207a73ac247200d380673b82431d4d37861258de09bd70c0c18c83009bbb177478a4dcf9cea37ac6ee8dcf0482374a6f5ce01049a08cc6f54e01a892380273ad47f04ae08fc1258e74a8ff51fc73582431d1551fe12782351d6d51de4d6898b066e2642a33c5d70bb63e1aa2dc5fd0451512611b8de2a0ff3d042778f389d7b372c70a84ef1c1937e683f8df91d7a374283fd44920fe39a2a24c24f046a3ac2a1fcdf9049a3742a1dcf0109de3be275ec24f046e3782736c6a10d9937967368e051baa08dc6f24e6d9d7a3a3c1218e6c9d7b08d41278ebca85b3a5c72084ef1d3d50a636e8630a8433bdc6f984251de544fe2b781e3227d503e5e3839116794fd677b8efd085237ca942c04525094fbe6f98efd084e3bca9ebc52d024e148a6cac7a30f361de46ca86d5214549fe1c8927ea6e34dc460653cb97ae2cec1c88bc4922f128c2528a788d7b1af448b53c78072372a764c047008a3b229dfca0513fe275419b8928a76f0e444ff538f8dc617829bec44d1de949f677b927d1df94dee3d1879b0ef2365436a9166a67b078c8a050ed8f8643b487d533b9a1a0cdc643527f82b249fa993d40f02a54c5e79b92ff88463cca270c0e709c14bb69cb860d25cd4b76306868aa5a71f0c1f3529d81a64a7293ec4231de543f687e90148d131a242d1522983d243de3e290f6a3eb1b7439a51df8686502497651c585d601028cec6ed0a190e2e13a8167075a0e2a875c275075e0a22852c2e30601418613a83a70511409e1e087a30f361de4a3486d520c532e68ad885322a113660b684d896c732e41c9839716c532e65c9839119714006a4c83029fd301cc1354cdf878a409a668c7bd267e35ea23dc47b016d333e31f8473088533363d687ab0c820a0c8a5808903b5306e60d82c3291d31fe2be877698df05349f54c6d82b2317e25581e718bd31a6364856921951316262947905160a441d3914b24ea51cc634858b11b131a63d193be91b341848f788d908ba3daa633c49112a5318e8aa91c72859317e04c90ea98a725d415b896e984b49d41454b43822e06b2567c64f244d1f8e3f19150952b49e414444c5898a2d0c567879b225e2a54611c95d13920adc50f4c1f8f7e51da60ec03b013d22ee2ae88ba982f49f460b8cd69837) (q (ReplayFast.packedGroup 6 0x147c5c38d2d03ae1b741ae8d2f0aee1b14389839707d63372389c0271a5a164c2cb851f170e075c36e8d2f0aee1b14274858f1b251b162cb859303ae1b7469786c10f1a06f40db8787071e1d9448f8921100a219c0c386c507663372362c5970b26459405e8b168a3f164c01385971a5a298c53281d70dba1b7c368906522ce337428f83bf1b21147e2cb859314c629942ca8d29071e53dc970827d0dea403223ec5f724b1009e2c98595004e340c01385950b261b12205c3e725561c4a013c47d091a009c240851f090610fc1fe870103b216440eb94fd03ae164c2468a330b9e177c20586931135147e3d0851f122d12060ec81d50b2212343d7848108fe29fa240c5230a82120a23ec027090229fa013c02703ae29fc68c871b0e5233d42c9866508fa102c6594d1983ae29fc2c98d710cca3464a308cb39966341a6b8c02714fe1234244851919eb54e46a38a6f8b221ebc29d8db0804f12340138fd30cca16542c99534804f0ff467a848d09d2075c2ca859314de139428980270912459c2ef840b1a0535be2ef86e68cdb19b420a84889a33075c332847d28c2102e2058db694df16542c98d031a8e075c67a85930b2a29bc24681271a32122420a851907fa16443d786430b9e177c349953099eb29fc0eb86b10b22049c68c8d4729f932ce6df867d1b6d29fe6df844d1b3905b60b6802a922f073c23f855090e336e43d741d78b2a164c0eb88709147120c24287a7096f075429141f7839e15420ebcafb096e075c0fb866507fe3fbc2c99537122e550a290c8a319fd07de2cb8593091a120c2898cf483af075c57d84b71fde164c24681f727b60fec2908fd32a7e073c53f8c958e8a1542290cafb0b261994290889b9a0e12b4581452195f6199498341f7891a165c2c98d2f19fe1d142a881cf094a3f4c3328d2a83af2bec44d84e9096e165c2c9848d0a42075c2968cff06ba55047e98483039e02cc2a8841f0f421e5c2fb873483af12dc290848d1fde2bec2c993db07f6551c7f7889b15f612340fb84b7196614843d192b509d2075a290c48d1fde07dc25b889b15f632cc3aa84e90b260ffc290851309b6120c332891722cd14862cb8593091a33fc2909541090514862c985970a5a138c85b8c9506ba441429085f71b0636341838d708a4314b41ae925b0a4219cc2c74cb389d206dc2cb8593220236dc8d983ff2356144c88285f714c614b4659925b0a4254ec38f835d29e219cc2a7908d192a2e1c0788577280e362c1838d6ea357120c24287a3235546ce2a4854b0f4646ca898c1732261526e2468a5719ee2964a9f86652935226e2ca85932a6e226c2938d1c913754dc2cc8593113612347f784b72a6e164caa2848307f6551ea9f8a339466129c4ad55459fde54dc0fb85910f361e8c3d686652a8a1494a718db6aa8b19942c98d12aa87136c8b355418cca228aa9fc4831fa6144c20a81cf2a761542a9ec5190f5d4f6e9ed8482aa771d243a685ce896f12dca9cc4571b7d12de6d884b72a6f165c2c98cf599fe129c58b48a3894a34aa25bc4b71146408467a55359a0654c62528d309a3f023c2244d198f4e11f42914d178a3611fc0ed4d139a3e129467b4917922e28ca451c8a309d214f429b84b703ee3fbc6e28db71b5213bc6ac8d131a8e0ff42c985290286051c76d8d4b08fe4f5c6cb86fd084a28ca689d02d19eb355422d8dbe9147149c45146fd8bea1bf42e748a38b2633dc30ac4a7161d12de31f84b7087e18542cc85931137149c68946158a5237142cc85931a321b2468d85990b2612346778d170f921a6225bc5950b2621c20fbc5950b2612343038dbf0cfa07dca99844d08b636746aa8615096e2bec21f88719a061b162538b18896f146c6a38591205a408423f853d03b60664a968d4b1aca10a425b8d788c2b165c2c986971a551756066924283ef36fca9881f70817108c6cb41f79b2e36fc33e844d1b8a17541fa85e9081621c43ea883f11d6228c46f861508b607dc6d48d9d1aaa021c44d41f78baa13e46ce8d550a6e497435e8cf50c6e35fc36281f70b65415e2cc859500fe18f421e44b78b32164c25b4fefa0ae371244dcfef2a5e027c277889aaa6736fca98c4571b61226e01f8d58896f030425b951b113533d62ca8cf4aa5f16542cb86a1099d54b601d8087013d415e6df845b08ae11346aa8db120ae36727f7c19f034635647f78d90a0af021c2db925d1b5254b4453881d1aca174447a8d59028e415c6a5552d8d4216542cb84d701aa3564a95c03f251d54a60a38d58aa4f0214015440b8b32165c2055525849a4572a91c5950b2e0354268552181c600aa206c0470819547e35582d2aa3b1f2c1f5551b903a49baa8cd39723361442a8bc571072e436aa8ac7c10b4d544e3ae85d90ca537e60fa8df8a1e307a487847fd81a2033c06987fcaa230f5437d87aea58f0244963550b80b6542aa87c6230c3a173a7d1cfa3045954366eb93911d35542e301841caa1316fc2db8630a36305648a891b12441402e8058fd8aa0f0064056822b1fb1540e34e9503088d541635c86b50f5d540e05682aaaa0341c42fb944100b63f6241cc839058953fe2fc822aa9fb1abc35687aea9f7096c8535107857a079424d9106822b041c08a90baa9f31f3480154f79a5e0e4c65950d38156434a87ec7c303d212bc87e46f58dee) (ReplayFast.packedGroup 6 0x1b2a1e8c02f08b63c8422a8f1f0c620f447428f1d1dce011c05d8247251652d20d0c4551e3e116c7908ff31bf600bc1178e851dce529c05d881b0fce06841e892bd1e39068604a84551e3e116c79082c90bf207e480383fd08ba3c940d08f19206254ec2c24f19873a36047e742c9a68e0a2a0d0c22f1d0a529c40b883b08aa3c7c22e8f25073a116c7908ff31bf63b9c05d825b1e2e17e40fc900707fa19d4348868f24560b241ed8f19034241942e7858f0a5a2c2c2ce506588aa3c7c04a900d8c8e0a2a6f0cf270bf207e480384551e3e0ff41ce8d810b6216b434f86a11bc23cac2e7863f0c863a1438c86310c561b9c11786750eaa492ca5347498c5e1a4434787490c86191ca888871845641bc02982aa8e931a3c34885f903f20ff437a85cf10e21ebc3a485849fe709747f9500788ba140c7924ff3809e00f403a4fef88e2107204bc0d507f200d40f888f51fe6025c4094ea98a6e13926f0cf271b87177c7954dbd842a0ab26dac729279d36be37d94f09b370b5c85b4d93872243ea6c7c159072a061a6c6c665082e12226c5c7cf29d521c63e3868f10e13616008803b2225360e6c18ab705862f726c1c2bf05822be26bec295264535de2e384e48b3b16748bc4d5b8b8216e431848bd877645c244bc6b705c506d6219873f02c244946ad88bd036a225c2364287874e0a1a1b8c15906e135ce1d3931a819700f4a9040c5818a06d40654d71857e43f26b6c1cd0711358e2ab84331ab7169c8cc85349aa71e241ba4d49814e031a6a3c7bd285535163e883ea9a871d2ca024d4187765472567c7b5159d34fe1a083e89a5b0af419d9014846708cc11a8dee9a5737847544d29857619643e08eed096a4b9a68ed07f1ca1337666e8e3a9a331af46ab445988b2115c71c4d1381b6547a354c0db0d52547a67ac5d7040133767c5845b1eed32ce3d39499065d32b6314869688473d3c7a484231e89325e31086270b9d31863d083889843175c79e462d8b8a16f43164b878b7e16dc3154b1783f6536253fc6fb065929be16c832894c746040d24a33a1461a521cecd771a9e0e745378d49047629fc531800705120bc45c3439d94fe0e746be8d7714c628cc6b98dbd1a9e0f4c3d6879f07aa0f5c6da86950cfe30bc6108367060e363c6c282f1000d29be5378b8704be2c5a5c3cdbd1ac6176c531828914fe001c1ce8d7d1ae618ec6bb8a331a9e3614183820110260bdc414883d1b8609c40058d6c962f298c1448a7f000e0e746be8d771466353c1ea83d7172a0c1c1788d8494ff298c8684a6f9aee353c1188d6294c7298c6a983d707a649d46cd84551b79298e6de83d707a649d46cd8095010a001c01f8451251e36ba52bc03300d528ce6a782951ae5247639490ee922f0d147fb489b8cbe4f62421c6991f4d20d60f9900680db02ec03647938e524f5a3c8c5dd1ab639b23c6c4a92a291e1e06a84ef0ec71a8426a467d8bae093c937916f25351646951820289031f4434a440ba27a02d4a8541d98ae2078c86541d787ae19bc3d741c183c643d20dec5f7083105b60b8816c836f022c223402795f6075c01385012a65009e0eb80270e4a06dc2c8848d2a661dbc95c8a7f0a6e14b43cd879903b212020dbc5930b2a009c44d81b71a06165c69483330f321e4c3c681bd0382325c7f69381059608242058ce106762ffc9a493c318c232d458c84b3056e34c448c87c9106a34d4427839306e9102e2c985950f0e340a0e0c5930b2a226c0db8d03066e1e1c67041b78b2a164c681889b004e16542c98763036e34d43e587c919c2102c69841b791361e444888867120a210c01387970b2a06dc0e085930f0e338433e94708f0f009c2ca85930fa254c23b1c89b0f22009c0eb86c10f1a16540e087870b2654c43e487d11a6a1d8c670479183ae1b043c887870e291d8e3cb8905120e210c47e87630cfb0e3c1cb8393171232d47d6940d05964c7464b440b83ae1b043c881b70f0e19f4340840a9137009c0eb85950b261c94699466d8906245c7e941d98ede1e7c0ec858e890312dc24441d983d6345a013c1d70b26009ca9b9533090216e40ec891d0a02526a0ecc1d72a66009c2ca85931136075ca99850103ae1204013859303b2199468941d98d5a1acc2c8859329fa40341ea8d4f24ee34fc6a08cad191a0d9c18381d8890354cca9b802703ae164c2468a3314c6140452b8a6f22ce54fc21f85cf0e0212043364a6f8b26009c0eb95330a0212342ef901d1a25298e1ff83fd07f64f6a519d533004e24760eb85950b26226e2808d1c8d4b0efc0d44693aa76173c21f854e8a43488c01c86a48a3f0cdc48e8909280507666a182f31a89009ea9980270b2e164c0ec8d2f03ae123428f85df203a148228fc1d709d2076428f87090dce154c2c785950b26165c0138d2903ae1ac435792b50d5a07646978d4714de1994290cd2b0c9e36fa0ecc5950b26165c0138d2909d2075c2c8848d0e8a226c51985810a421a4c7e9848303b2245ca7e9075250640aa349c5970b26226c5318a6526f514862cb8593004e12340eb86930bbe407429046938b2a164c2cb80271a5210fc0eb889b0e8a298c53286d526f6173c2c985970b2212346a3931f0d261482519c5950b26165c69489218e8a1df244dc1d70eea54ca389c58f24291b160b987510711147e2cb80270b26))))) (q (q (q (ReplayFast.packedGroup 6 0x8c40a88d60a0cb41946e082b90f9a3fe483f8694a38f5414272506580a201d401d9065238d4a2e5e682b71735471e02880750076471c145927511b1471e61e805100ea471c15c8ff91b0a47442df87c924b249de293858ea4b7469c55851d19b0a542434a51c780a201d48d9c03b28e5469e5d182b717ad45e615b8b96a2df00eca848291074236128b1d3ab1665440616b8330a1f717fc3829258a1eb1b04a7a50efa2c644ca871c393244d4346322837f0505333e0a88885910a4dbc66750878ada159c5fc507f8bee14a492c5065874e0a4282ac5410a0d401e5cc9133179d3fe6332949e9fe74eac5454fdfa88a4f8a210d1bf270251bc21082ad0bfe469a675cbdb17920e4c6084b27964e0af4675428784ea0a1a7e7c2bf15dd3c9615e8ce29e3f0c8c9c547e38f6e15c43f14f1d9d3a3c662268e929dab46fca268ed4969f2a6c15b8b4e9e2f0efc1804ed58d3a0aa2674c6b109c91b66a338e9d0ba63a6a367c6cf0db2173a341cce90d064d8a674cf730d023e1a66bd4db19ae0b0415f8af699af2c9415e8ce896232c4466b8bf49d6f46fc34e4cd7857a335a759c2c105862f42754c3d7015a023c0ed4e8b974e0aec55a4e4f8f964a826fdc1fb00a20fec01d9526987b0d546f04ac995920acc1588aee959330d415e8ac283eb171c0fa491392262b2415982b115e92b2656482bd187937861d992169b8741a417c4d81892a2fba6bec3b520cd1cc61fd81f90c061cc43784ccf910a39ac11e8e8a910b092475b48738cce1312417caa7066e2a8a415c291010a0a22411c79925951cc69fc85ce893302a424c91c71dd916ce0f1855b0b4d139e3e490c489c312b48e84411824a4db2164c5370d7908460f794d083eb09e47f240fd81ce14dc27c84e11d52145c2e380fc8343011c2f483f9005e174c0fa80790c7616cc406883f001a132c208406d88aa3c7c036809121a1025e280871b0a5901b60d08eb3012e116c79084551e3e3b9c1648dfb008a01b41088f1d24c23b52164cee703423acc04b82c9118a3a12164c45b1e420e746c0845d1e4a115478f8813105235f476a86470d3a414c23a814d21c5084611e8d7d052a20ac44282108343025c2e984551e3e116c790845d1e4a1b2c78e8ee70cfe01b46fd81a11d0a3b9c46282490d963c742f488150fb2185c0a884430e12013c1ce8f170e1e3cac280852d1fda05341128edb0a7a1c820d0c04f1dce1b2c78e85e903f2181c1fe839d012a08bc12c8f171d0a0b2446288150fb2185c3878f2b0a0204ec039814d098612ec01586950f9211d47ef858480db00bc03640fda0a6076a04bc4551e3e116c79081a11d661b2c78e8f2701fa110c2fc8e4f012a3b9c39880970032024411482c90555025e04b84e68e93190c29d844889cf3c9c07e8e4f03423acc22a8f1f08b63c843658f1d1dce1cc42fc82290456139c3904731806a08bc12e8dfb1d0a011c07c46cb88e2542a04bcee703423acc07e8e4f006a010c0278dfb012e08bc07c8e84812f1b2c0d08eb30086115478f845d1e4a116c7908f2701fa17e40fc8e4f07fa0e746c082270e4214dc29d84bb1e4611cc21f84c30d221ebc39886311b863a1427780968e63188c37a4721a58e435422246cb83423acc02d8057009e115478f845b1e423c9c22185f907fa0e74a2e84e7088a11242db86432a124b3c53f44e788aa3c7c22e8f2508b63c8479380fd03423acc2fc8e4f1b0214dc29d94b31e4612ec23984c30d2254443188dc31d0a13bc411444388ea12ea0d0c0fd1c9e00d422d8f2108ba3c9422a8f1f03e6068404584751062111c34e85370b7e3b54a598f23288201e41fc8f1d0092003441786ca834308240d08ed50886116c2618f208887115478f845d1e4a191c963853b20a63f6493a83a70711068622d8f2108aa3c7c221847308ce068478e80490be20fd40f980fd1c9e00d4793839d1b021174792807909ce1a447738d7d105e21cc0068413019a52cc28485370e41139e03c845b1e42115478f844308e6119c0d08f1d009217c41fa81f301fa393c01a8f27073a360422e8f251dce35f414a882f105621cc006888508260334a5992d10a1214dc117823909ce18cc78b87312a091c86a8284e68887116c79081a11e3a12f422a8f1f0d3a3b5403c804907ea07cc07e8e4f006a3c9c22d8f21073a360422e8f250d1e3b9c6be8295105e20ac006888529664b4429b822f0472110ca628f170e4254220d0c45b1e42115478f84710e9103f679380fd034120c6045847508891b2e6be8ee683433acc22d8f21073a360422e8f2508aa3c7c0d0853b0d963f2c22e8f2508aa3c7c75981a10a76401c1e8845b1e421d24233847108ea3c742f88049210e104c43a8831103a333c319822f294e3a12667ceb308ba3c9422a8f1f1fb23b9c6be8ed524ea0e241d683af0b1d1d2622d84bb1e411b2e347847309711ad62e085b90c55068622a8f1f258e3b547738e85052a415207ecf27200e116c790839d1b02117479284551e3e07e42fc81a11e4614dc07e8ccf0b72541435a86910c563fe42c241a19e4e37840d043d18a7a06342c341a188aa3c7c22e8f251b020e7422d8f211fe637ec2fc900703420f443a4870908b63c841ce8d8108ba3c9422a8f1f0ba2370c3118e8526be1cbc38f84b91e2e11cc12587af294e14ec40c858511d6) (ReplayFast.packedGroup 6 0x25d40b4838f02160692a4dca1f2956154ca4d54ab943e52644ba931d14361564a4dc4691376196433a894d1f56079c25a8688a6df0ff41ff873b26dd46662b881e30f6e157c8cc90c8a933287c0f187b70af205dc3aa8025002e0ff41ff894d013e12ac46c85a70b162324898880127c627c2a45c3b506aa419aa37c3bd130911a661e8468a8cf02546c7545d8b2616645245441931a44c44d1542b87fa0ffc4f99131145d501e0bb858aa80b279c6ab8a64a8074d8c63353f3928a355c4ab53ed838a0fb29ecc7bd0b4134fe0f683b51a7d430e1db87d12185412e3e8904a927724ec98e8958a7674ecc53e87c115094ece3dd87bd14f54dde1da83e89c7b38f4540537394f6156c53952c992e2355c4be47e3872a1f8a71ec55b14ed385e1fe83ff25911e162558495149111a6234866726e511a650f894d26c6284c24a85cb0b760fec1fe83ff03ce38f42a99377143644c44f887852766289c3db85a7119220049ec84691c2e28949f189750afe285437386c91ec14f8e04c8d8e9c2f1e149b18a1327b211a44a6849526e6007c00b83fb27c618a450784bb132201d40348e16a7c74dcc3e6936327b712ec34d53d99c7a154c4a69363142612540f393b3144e1edc2d388c707fe0ff49bb8a1b226227c40548599291648cc9ec8a190806283a9ecc9d90a5228924ecc3fb07fe1bbc37689d91aae28629d9d36326e612ec8c74785929a4d8c50984951c7a154c05481e70f0a117c9b183fd012a4eca3c2c889111a2244466878508d94dde9b183fd26ee4ece25d902aa6ef25340f39363142612549b98025002e027c9bb84bb200538f69b18a13097638f29bbc55726c6284c3d887970b4e0e2c463937713e138f64a68495004a005c1fe8f9514364c744ba809f1c794eb698e8a1aa6f70b5c17d5373944225349b18a130cae128450f84bf0f824dcc9bd8a272717193c7ba537ba6c6284c1ff8fbd230a286c4f8855703694dce4a684a1004a005c4ba809f013238c29b1c67126c54dbe4f887392262286a9b6c403116644aa9b1c3fb07fa02d424553618b9600a41818301068e0b8a991d323057a0ac44a05323927e0adc4c44dada2e636b43c9c793263a042c96781cf26be4c8a3c9c7930a5242929afc3fb07fa199424550a58b9616ec37383fb07fe355c01481eb021606a40b390a48f271f243be87a30efe45ec34a83fb07fe1e4a6d6d17307fa0ffc4c08dad0ad215544c392c912fd4d1e33284829b5b260449d81e70962168c4638025002e0fec1fe83ff1ef23d6c7b38dad268e25e4332848b013e072405a8e3508a645c462953479302164c1fd83fd07fe100c234897d1aae14a44b8898527ae1ef437787a111aa1524298897ea66b1e849eb532387fe4c8c99a8a45148615742638f78a66b0ff420193ad14c14c8e1fd83ff1eb63d642768e56a63b05a48e0530b8ae6157453b52f987f64b9e7c08e0f084e3d6a8b9d17312f54aae1fe88d8a2e74b3c0b48a5502ce27dc0e7815514b245cc50a89550f8a07a439f92ab1482127c6b152ab87f60ff424586710cca27043f08a5aa2e745cc96781cf14b205a452a83fb07fa4aac2428f9514814aae52d92cf039e255452c816713ee05a452a83fb07fa12fc3f092aa8f0302d43c052cf83d6042c0d44a7f85ae29fa965c9df1aae294a955c78113814a8e2da85c10c3a28ca950c6fb065642fc9ba519782c6041c0d4516f8952193c34450658de246fa346c3930e761a32826d37306051cc60f591e488434cd474e43f199aa0af4587437f86fe1cc421086f12a16014403a803b11b211c449383452942413412284571d390d2e0f787d106960fc2826d4a1048a3a62205c1eb27d90dfe1bf916f0842102ca858ff92232465c1eb805100ea00ec14890651fa6053476d853d20994196028807500760a4420590d704f2465c378813121f63fe488c852907ae4be495090c50f92419429392b8a543356c34892a10f5d1cc61bf916f0842102c86b82790de243ec8cb8ff90262446429483d725f2014439886990f5e1b2c03a803b218a0a446ad88d925431db43a9853f27e51cc61bf91970a4e01441bf916f1ff21084205919721ae01d401d87c90f6209b488c852900be10043988607214e1a442ef92a12556337484392cb17d64a8c55a52cb85220e3c3648bc1155a51cc8d88b36a5572adc5f692a383ce12c421652a19812302c5f986c919b947461c98c6888430dfc8b791970a523fe402891bf2032107403a82750b6a1704009803d23a21f240a8852708421b9c9d9529190be4de2947cbbb17ba49668938b30a3a312ec34c5197a20a46fc8cb516f8e6241fe2fb92590a5218ca68bc68119711cc61bf80511a2e46fc86a86030de2104487d8345224601d401d82790e624d841484d1786fe4be40289197083a542c9858d170552073c0e4907f068a108283fc27507ae437c01e8529002617042da82e302a2149c17c929105fd419609893f2a09b004c008819302e93c2e9838f0a9b0b0b0c5eb4d61a09a52aa68bd1bf26160ab2667c7af0a82471a1bfc051227a01d4832837f122637048b78cce86ff419489e8ccf00a201d401d85f72682496483f950905220a2c1bf8d850d220df46b0805100ea00ec97c814d1a2e40aa1bfcd6100a201d42fb907f24b23fe497c953d00760a44145837f23a135868328d4f0472)) (q (ReplayFast.packedGroup 6 0x46f29b7c0a9014e4dbaa6dc39f06820b5c17e54d987f60ffc4ee8d5714854fce1fd83ff27e55306377894ca9570fec1ff89b31aae270a964c3fb07fe1bb437792c8a93729846ab89e295b72b6c4645499877a13d29dbd3b71301508e39d873913f54f561e483cf08d227229e6c40322654eb632b865926df29249b189c8a6c30b0c15d846909ea37044e7510988664422971d2bf13fd480661e84f4a3db02644ae517d813243628afc46909ea362c4e751558e721ee43b2485f90be484a0e9c1d30f5d0cae37d832aa2830ecc6a2509d81aa489282fc1a3013d32562cb859509ad10ee1e683c9067910261c78c94880f1a842ee81f1007223d406a8813103a227426984d5080e1024407843b0fa53ece0f885db0c7248047f84dad950215845384dab8956079c8af4d6d9b8213d2656c11b096a455a64ac3db242e13d2633d485129d318e9dd84f4944f00cc2f88590944b0af4159846913791f3e1c783db09ea1f3c1f54a219342100c4ce4a1f85ae0cac19487a11ad9286e32c8657149e4d8c4e74a198f421de250ac1e5060a007c2e1822d2456285415b88bf07ce017ca114a1593a6273c3e493a51427181c34a49f18d364d8c25d49d9812a030a4c8c7c50dd21e8438889758d8241aa34dc1e70f8a12ac2d488cd1f86232c484887912ea017c4c8866701fe463c34d8a890c0e4e944f789bb869a0854130499187b20fec77b82b7290a274c70387c90c52131434c4975917e43344ba87c9231e26fc34c8cad015213140644975a19a0fec1ff89d314a228fc33380ff15121a6c30393a521c225364f78d5714d91a6e33380ff151228fc1fd8e070d3605443cc934928760cdc4f7493b891a433463348858aa615c42ac893a848322141204793879a0f3c4d947678aae224a3b0c4331ec512de25b848a89eb287c3b08a270f26385c50d8767012a11a427a8a21137625342ab90d88f271d9c04a84f51442253423489bb0aa6436450f4767943e13d4510894d08d226ec955855321b225343b08a2707fe1e4c50d8fbd0ecd1e4e4a687930a5e11a44dd84f5144225342a9905b118e40dc82f826d0ec2289c2c387e122fa27c23c9c761144e160c3b3c09912e913d63b08a27129a1d9c4c88553143e079c3c989d914264d7c0e781c903aa168c4648801141e286c27a8a150b0625d404c815b1b560e3c1484a0f87fa0ffc64a44f58ec2289c50f85530f26079c2d188cb1156283c27483fb07fe286c2c38c63034a289407887a109ea148c2638a1898c7161c3b083c3144d28963b09093144d283e274855307fa0ffc36087690eea13dc2a880f125c527664a68a1f0f26079c4c885530ece11a44dd89d918c6286a4ecc761144e1e4c0f3855308d200942e483fd07fe44c47de828313e225d404c828d071e45024c8d2ab0ecf1d84513894d004a005c04f83c50ece28542c188e38dca1dfa3b3c761144e0f140bb876709d236b450747678ece28944ec83fd0ec2289c8858a1b0aba0f143e484691376067c50f87bd03ce1e4c2d388c71122455450986650d2a181c507909d26961b0447147678ec2289c23489bb07fe530436e819f25ea48ac4c882b3279d1d8623489bb07fa0ffca4c8975143e1edc3b0936f275a1d9c3ae93cd23da4ad42bf87a3142a1b2432785a1144a2884466922b077e3f0c4c88fb3129a029c0f382b3018d47b650d936f275a287c3db8469137625340f385a7118e22448f69155142547b69b093d523d94d869b08760a3db4f34a4c89750eaa4d7c0e781c90b0a0efc8f653d5a6de4eb450f87b7129a079c2d388cd1f8611a44dd80a7279a1d9c360949912ea02540cf81a3018e0acc4c8835906054f363b0936f275a1d9c3ae949912ea0ff41df91b6a75b287ca4c89750aa615649d6536f943e25343c9c48d096a127c51090cd14251d9e50f87b7293225d49b7846913761d9c50a93cd255602544a681e721b2169c51088c911fa1d941c78793141d4f363b38a1f0f6e4dbc3aa8469004a17241fe83ff129a079c2d388c911fa1d941c78585226249ea9b0c64f14411d9e4a68761293225d43b3864f144215fc50d8a1f0f6e4dbc23489bb03ce169c46388c9112223f48aa876514260e3c9af81cf039247b450f949912ea1d9c2bf8a1b08d226ec3db81e70b4e231c448915514261d843278a210cca283c9af81d5119624240538095033e2a3c02f8069132248ac83e8a250666276438a4767943e1edca4c897526de11a44dd931d2556286c04a894d03ce43642d38a21118e232444888fd0eca0e3c8aa8a1326be073c0e48f850a0a06a23b0d49b14421d8424690cd27a91d8650f856d293628843db949912ea4dbc23489bb0ec24c7450d93cd118e232444888fd22aa1d9c509838f26be283c0e781c925de36b2866c3fb07fa4d1a3b0c7550ec214bc2c290cd26c24f369ee8a1ea6c3287c2b6949b14421edca4c897526de11a44dd88c71192224447e91550ece284c1c7935f039e07248f650cd8ec252644ba8095033e253450f856d293628843db949912ea11a44dd80a703ce2a3c2d3805f118e23344488fc322aa031c50982b326be26440ea835920f91d8650f856d0f6e52644ba936f07fa0ffc50d91310afe28549e685a7219a23241c788fd0ec21b043648a250522067c9b053cd943e15b43db936f03ba1684464888b11fa4f343b380952932) (q (ReplayFast.packedGroup 6 0x4d4486582970e1e3b824b4c11306b2170c56a89110f6e25044db9207120e24144e24911874e0b5c17c49078ab2232447e83d9224e0e4c62991550d8253da482c3fd07fe44c4a7589b7224e25ba478c5530ab215c4517931d12ed1a160148359093313d40f783e9076613d21dac02906b204641da81e903c613d46be8986876b00a41ac83b5130e07ac24c937709e9126651f852714da2a2408c8685150e18344b48d29093223c2342c3b5130e07ac544852714da1bb408c87bd147e044c34288ed26ae16a419b88cb119a25a44f788791f863f5402f90e1117e23c6528936313a523b62468497219a2942342c3b5130e00a451f852714da2a241ac811907f6181c34286c111da4c5c2468cd091db07ac08c8a890f7a00a451f8113066e25a425589ef240e3f54466805f1f8622fc9d089d28d0b0ed44c394f700510ed60148a3f0a4e29b454483590232044c1fd83b50d0a183498b8a87091a48b466884f50d8253d49a843b582322a243de8029147e149c536835902260ffc4768969240e232c466890911e6487436085070aa623c419b89ef120a2a1c1da869b0976017c9af81c929a1241686d838f275123c623484f513a648b490d8a8691db1ef451f860d0e1e2a1c91684f5076a181c1fd805f084e42347b0850125f2470471e43b5947e25a490388cd1f8612ac45f89f113a500a60148a3f00522a242938a6d0dda04644d781130c261a1419d84f503de0ed2375c65f283d1a16376934b12d10ed64d78613003e005c4b4807526963f5419c89ee805304642938113003e005c01481eb076a26844d6899900ea24fc7ea84b113164db44ce920126c60cdc99194ba876b53ac089868514ea156451e87b7076a13d43759073057a2592375c1eb003e005c199833513da01d4a6843b587b2482c1da87d1120e2a1447b84af27291a16a7587b70b26149c2dd85c30d0a184c31886eb06660cec19c846909ea42e490587990fa23fdc3c989eb136627844f189050cb21bb439c91fc8dd705dc293811309d20feca4584f50dd60d144768151091a381a476c1e926ae273437789e08dd707a41fd83ff28763d0c729848d01aa00149ab89cd0fe61bac6b3468583d623b434281e909ea0d549bb48ed86660cec19c846909ea42e490587991fee276a342c527145a53ac0f587b70dda28bc2ac90c91196234c48488670e2e183c51d83bf22e213d4696894e80530464342897712d62614964852712fa1edc0898613122213d447688f11212487438b86c1067225c4a6d80289223184c0f4833b1ae227344c1848d092e43344bc48ed92d611a427a896f03de0d54482932b13051a164768684920f28f48af8a850c222412342c1190ae2149c3428a3d14d626b44838a4f26c6273c90082b12121241e2b887b703c643244638891119621e424b84032266273c23493ab2122094c1288c6e8d0b149c08c81130d0a15c4483920107b24eac8489477024a244449f4c6f892e4382488d3ab066615c43db81e32192007c00b951700ea4c8c89389a902a6199c4c681c92231241e08983ff0a0e12942c5811307fe0ff489880298b9600a423484f5217207bc1aa83b307da0bf43cc8ff705c5241625790228d0b15c43db81e32192232c48483fd07fe1b0428090cb0e6e1cec39c85492856298453a89a30c264872252c33b27550466252898115021a1408c88ed872e4802342ca7d0b76170c318868491af0b048bf4685946e269c3098981004a005c108895d00d247b404f8dc88423007c00b8074823328dc2528981150229f43d9852714ca044c1ac811911ae084491684f503c2523434289e714923f54201805f12ba126c87790e1139221dc35291a9109a460c4ff421194fa129451b811906b2260454087b30226007c2e18a7b262223b423484f5139224141089410920b017c4ae81df26de12cc15d9025243523b69d688ed12b9235e51b8119130207740e481ef029a257427a948d13ce235c53d93ad11db0b0c25990ec91af2a042938a6526be292420188d70d4a27fa46bc95d26de0d64a0287b30e7626ec13089c918460824924411993022a043d9852714ca044c303860d14f648b427a86851492100c3528c6f02311a961fd83a71e8904663038a810f6626044ff8395245a13d4342945d14920d640ac873b07f6100c08c870f1e651a169b191ed219a27244ae848d223d12965408a7d0f66044c1ff81eb29d629c42ca8739094a141c8de85270d8227fc5328a3702c21a1453d88d70c0e184c4d3922d09ea0e4c08c8a4926be073c35241198d0a29ec91684f506b227fca0293d502321c5419b89e71faa017c4ae849b2742272432f88bf0fe2248a08cd40527aa243c48288b5109a23549cc935506ea197c08c89e70596272410a832891af2a043d98a710b2a1ce43428a7b03d646f44ff94050e22241c47e890f10fa2a0453887391b5a44943b28a49071e4d7c0e792ce8d0b50149ea93ad0c1a235a252ca8129d629c439c8595280a1ecc9ea891114f64eb432788d5146e23b430684a50d09244663194eb14e2501454087b30a4e14045328a3729e253dc4d386130e2e24444338f8d03ca2572a7bc359292d3e3651b83d907ce2574611878526c63e3452454f18666525a7c6c3fb07fa119c219840309763e32a75c57f26391e1624690cd0f0950161fd83ff0dda1bbca0251bd8752) (ReplayFast.packedGroup 6 0x232c48485950f920f2c207802907e60fec1ff88af099a14b49eb8d570dd2193449989db27e652ac4c886090c1622fc4068063023d197639f85950f920f2c2078029148222bca6c86ef0c9906d60d080290cba06d41ec895d09764d8c4e48c23005229640f281b5091a103c3df855d0e7e0fec1ff852d1aae279c19b83e710ca1fbc43e90e7222a1a2622a8efe836b103c3df90cd149206d432f918f1391197652c855d08d2272432e90cd1492224c3c2895c8cbb11a44e484f50aba12344498969149119363de90b51196231c48488d5274a195450944e1898e4ee2249c6ed0dde4b2a14fc6570cb253649b194aa8343103c01483fb07fa0ffc24984e10342296c53d8a73115e29a426188a28343124c270936327660f2c20781a10b2a1cfc14f940513924eb44ae8795057612b447992dd146d0a7e39f859526c64ecc1e5840f07f60ff42ab84a90b42233c14f88db0caa130c241429f8dda1bbca5587e127e506861e5840f00520fec1fe83ff14aa29c44e2867b12b2159c2c984a90b42029c15d8d290cb2079c86c88c7119a1a2481b88d51f86115414f873d01923d540d08f6489274ecc0148467097e193423487670cae124c0da8a5514e227144ac85670576079c8e490d90d120254468464da76600a432e81b514aa29c453989590ace12442d081e90586472446686891f8619323b3ca7b14e6272c24887668cf70fec1ff86ed0dde526a0dac67b0aae12440da467b8796103c01494051176296232ec78b0cae29ec53981e9092205846b144e1a7660f2c2078029148229245268a450b2622bc25485550e7e53642d086ef1196233c46d89090cb226fc2348337274a19ec4944463a66a25e2207ca7d005229742b38025002e259432e840f130a027c2c78453813238d2207c965081e29f4255802914ba159c0f385a3119a23cc23189cf0cba2a243db84e1150a318c4b2840f14fa12ac0148a5d0ace079c2d188cd08c6273c32e8a890f6e3f0c46488fd07fa0ffc15b90e721c62814898858508a5197623189cf12ca103c32e84f5056e3bfa32ec9651276259423189cf14fa12ac0148a5d0ace079c2d188cd1f86439c32e446392ca103c53e84ab005229742b381e70b46232447e888b10020ff41ff936308d2293c3e2896b08c610cc53a9131140a3664871898522162a224b5c09528f2259404c8985012a11a44b582c3150a199c53e87c5081e12ac0148a5d0ace079c2d188c911fa0ff41ff8a8921c6281489883ad223216147d7496b9dfe103e4b2840f12de25ac4e7496f94fa12ac0148a5d0ace079c2d188cd1f860ff405380c708aa3bd2207c965081e2a144b589cf05660adc4d6922d09e925ae4b2840f150a29f4255802914ba159c0f385a311a6219c4668fc3119624249b18469149e25bc4be875512d525f69b18a4f14fa2594255802914ba159c0f385a3118e22e4012801707fa25e42c28a7523de449404f838b140925e61fe83ff0aa24ae42a4496f80520fec1ff9334881f103c15d82c312dd103e53e87c1143612ac0148a5d0ace079c2d188cd1f86103c4e79363149e4724326c4552411103e974864d0f8212ac0f385a3119a3f0c1fd83fd21b2029c8ab8455019247247aa840f1fa24a6a4b8c3f303ce473a4b7c469139d25ae4b280a914fa1f1401483fb07fe28f429693d7220e355c3d389ad13da27c450a4969a6be072445e493b813251ba483c4bb28752416309833926950ede1db877a896f0fec1fe83ff0f421e8c25b48858e8e1b9483540298052009400b88850b0623c604f947891db199434a488580520ffc37281130a0d1a9e4a7936308d227c45148a3b01524422352c4ab129d1a1624b84af1499197686384f488d71ef492044098afa385a1dac3fb07fe1bb4a60411991da12bc5434029823200a41da8685110a07a43db83590a4e044c478865d08d60e3c18185010ada3cec2048efa8cbb4d8c5358a4f092e16a446588c710f222c4426912b120a27b2235c1e906b20fec2358337291a4bfc9a8446b8f6e0d642b690c9118e232c426846b13c2244410a91a9127627e2235c8b110f24d8c14987b707e6432446388c9109a224447e890513ba125c20193992726467435281bf03721e2c32e89d508d6403c1bb86a71bf124169b1835907fa0ffc4889349042a4e844dd91a90f421e9c85082ad0c0e017c13682cb039e31bc2a8922e91e307a43db8359147a28b447890c91196231c484884d120a241c80b833713b6244410a91a913e624ee850826d05964f4a483c38f08120c0c3608d7a910b0f641ac8113110a253c51e9485120b23c48399091066e0e4c4ed891113e522160898359120a241c442896520e6424419b8393128a24444a4490782260d6448289070f6e007c2e19207096223344698fc310ce439c45f916529ae025402f838f07260c0c17c850129aa25cc16b9412920f273c4a087b7240e12c446994bb10ce0cdca6b89b3072625aa482c11306b20f643db85271f5625a4303893b139e270c4a086ed240e4d2c4828337138a26cc483896b922226da49dc35903d200942e482b712ae24ec4b286ed26ae0cdc204894512220a0c4a4873b004a005c44290cb0d8253dc04f828a92d30f6408983591f5607a41e487b70b26149c01285c90b862b54488828312d20adc4428957127625244b290c90dda1cec1c988cf11b6)))) (q (q (ReplayFast.packedGroup 6 0x10cc326823d07dd114e0b383b1259d08f64f180d713f6103c33d87bd023200a41ff85870b0a4ffca4c82cb274a0cdc188810b20e61c5411e86c113460d6468e43ef81ae27ec012801707fa0fbc04f91ee87df059c1dac3ad259d0b9e53884331491068606b802907fa0ffc0d08a03226229cc53d82e71ed6130c1fd83fd07fe228c52684910ec10b9e0d08a7b07fe0ff406b8a03226229cc1fd82e714d2130c4518a4d09223e4a173c1a114f64ecc173811907fe0ff406b8a03226229cc2ae840f076a0fbc24685a1119622ac27943ef87fe0ff47b28f6f089a3df21dac6ed07fe0ff48988a730d922a1c3a383b127fe503416589eb023a138445b88ad1092231c18990b50b4a0ccc27a81dd20ed0b9e0d083ff07fa035c501913114e6260c08c855d0052009400b8587013e114c4b042138c1615cc1da8986836b0ffc7bc41a18232035c0d08213036a0b9c70b89fb0aba147a0dac2130342046406b840f0052172c2dd86e7036a281a173c5530426068408c83ff05ce4f3c1f7810b08d10fbe078840f0f76035c1ff8fbd141e27fc4b9815509523eec04c894885cf154c06b802907f60ffc3b7877505ce283c4ff81c509520fbc27a93bf0a67355c29642e7853e154c08c80d700520fec1ff89fb0b0e131c1de89f909ea27fc6ab84a9277d084e0d0840f00520ff41ff9131042614cc34082e70b0e0ef49ff84f505d21a22173c6810a660ffc1fe91310232103c01493cf0b0e0ef49ff84f505ce1a2619b8eea8d0314cc1ff83fd226200a42c245338232147c1ff83fd226211aa109c1a1042614cc1ff83fd226204642078029036a3c0414f84eb098e147c53b89e30b0e1d1ca06453387fe0ff489881190052172c2dd86e70e8e0a7c26389e3281a25fc2c385750a3d0a7e1ff8ef884270ffc1fe91310342046401483fb04261d1c14f8d57281a29842ae85870a3f0ff4299429f84260a7c0d0811907fa278c2ae851f0a673c4c7e68f048a3f06842078469077a13d44f381e925da276a234c0290b0d084e0d08119081e00a42e585bb07f60ffc373894d036b1b243278f14834306841ff86e9005250a20d0c40f0f76046406b83fd07fe068423484a9036a159c2d0852f22623ef450788cb119225cc0aa89091002147c10992211291147e06b840f0f761c5c306942a84270ccc1ed8d4109e906d60d0811908d6431c27a82c30426046423580291f0606d42c344cd8f421dea234c4b708d2272415d895c88d7159c2ae8a7084271a0433f81a1081e1eec06b802908d61b04388890f0782233c2d089ff0e8e12dc27a83bd0b0e084a25bc2c312b911ae0d0802907821dfc2c383bd09ea0b0c0dac1b5077a13d48c28fa4836b035c4a441a1881e1eec08c80290b9616ec012801707fa0ffc37381a122624c2c2c288d9036a2a0425485a1119624247c1867f0e2e0ccc1d384cd07b613d4833809e836b1b247cd41a18b9616ec01486e7081e046406b944f140d04660148a590052035c4fb811914be068452d840f0f7612dc4bd83ff07fa44c452a893708d612a41d7851f036a270228fc02901ae27dc08c8a5f0342296c20787bb096e0ffc1fe91310b0e29549b18a41097e3e5225bc4b7230a270225bc3b102ee45cc52c85530952168449b81b592e225520d0c02901ae27dc08c8a5f0e8e0ffc1fe91310f9206d41d790930efa1b042c38553081e1efc01480d713ee1d1c0d0940d14b2277c85a833725ad06d601481190a66297a08cc02901ae27dc1ff83fd22621d542c288d9023225ec1d691728233009400b929281af035c01481b5023225ec1fd83ff077e45cc2318584823304642e585bb0052035c373840f0d9215cc7c2840f023215cc326851f09ea00a406b85850b1e12dc4bc451f853a50143d9829d27d2147c4f3465d9f163db422a8e3a8c9b0fec1ff8d57005214b225bc79724150a7639d81e923a1046606b83fb07fe04646ab8a6d081e00a452f829d14ee22bc54043b58aa64c74985411981ae2a0408c838f01ae06d44c3840f0052297c14e8a77115e29b42c290a4853b035c0da898700520fec1fe83ff266a4ad208cc0d713de06d44c3864d081e0ed41e58119263a2a042a985930f7a0a7452884910b42231c46988d510ce197c32e89d2853b035c0da898707fa0ffc95a8029096e14b208cc0d71502035c53b81610b2a27bc0da89870c9a103c1da802914be0f2c3de85550232231c469884d11aa0ddc14e88670cbb11a419b8868853b007c2e189d3045a0a742c283bf1d7504663de85a1023228fa326c3fd07fe1cdc39f92b514ed182e2bc857514bd13361fe8493a36e3d420dac025002e05dc04f802901ae05dc2c792aa80df1f5c03740d7804a035c00b83ff1f7a23c20d0c40f00520fec1ff849281af0d9420781a10f92035c53887bd12b2079c266848d0b52232c48481b5086f00942e48469086e13d2266ca710eaa103c2668533a18613d2266c7bd12b24334522941711a6219c34d8d2d134506d62078a710f7a00a41fd83ff27ae14b43d38d570d2a506c4f140d7836a068406b846909ea00941b285c9086f0a0c0128017117a0eec0f6809f0519035e014855702c21cfc2ca83cb03d242d446388cd11723f0c88a9125086e19749b1935f219a028424687dd01ae27044aa82b7023f1a2487340d78e7e058485a88c7117214cc06b88cd1f86) (ReplayFast.packedGroup 6 0x6e403e802907fe14ac7b58f38837300a41fe83ff2262280c53d81b9071e0e4c1c88a872166260a0dcc07d07f60ff49a89017091a1a142a991aa823f01f4a1e40ff80fa0ffc79c40f58de6138203ec07d0052480407f840f07f603d453d87c3275a25740f284b326de45fc4d3811f0d16181c93e93ef0982017c9b189c9047a082492f411f805203d42958a590a52299408f8a71098e06e208fc8f910ce23bc47e807d14f6480407f83fd07fe44c44ff8d9313024c74885855315020e4c56740f581fe103c1fd80f5023e508207ac0f526c601f4014852b01fe0ffc0a382730c0e1ca49e78a5b12aa34a44e04273881e03fc1fd927d023f01f426140f5a4021f1403e80290a5203fc20783fb0d0a2d4446688f301ea29a452186570d16181c260927c81eb00a429580ff081e0fec1ff80f51482047ca10927d028e36d208fc07d097103d607f840f00fa1a141fd840309723c0a03ec0290a560ffc29480ff081e0fec03e90cd284249f40a38729279e29645208a530806125c781407d891a00a4295920101fe103c1fd84bb26c64d7c05081cf053e1f145a888cd1f8601f44aa89c1117e017c03493ef0c52267a03ec48d005212ec9b1920126be02840e7829f0f8a2d444668fc308ce14a407f83fd00fa3bd44ab811f138501f690087c516a223347e188c703d203fc87b8593079200942e483fb07fa0ffc7798ef51df2142c26387dd00fa3b441418365226203d408f89c480fb01f431e836b04e61f7c21e429f805214ac1ff8529240203fc1fe8a6514b225740f28ef51df2131c53891312382283c2a889ff0aa62a0439b911b072611548a642138df60ec20dcc29f01ff0ccc24c842d081e084c07f936328ba0f7c1ee833300521f3c1fe83ff057a2674294852b093602a451089a1134e267c459936d0b52262c46386fb112211bc3c7878b0a2214340dc84c7235a5102216c029081e084c07f936307be0f7449f89530a52094c128895712ba100ca01842c842703fc9b183df07ba103c014870904263e9c21b9361149a14a4a778462886f4d8c2078fa70052254c4ae89610a5253bc9cb895708a62512109c0ff26c6084c01440ff87b200a42078fa5264611ac4a085291386308c0d0920d118e224421b89bf0152100c237865501fd10de21b802888d74c8c7d283df07ba00a420782b70a52255c4ae86eb086e254a231c9eb14f646245344453a33644aa207c40f066600a4384894f24020f6408d9361290a28ec1f7d3630425046e0148a370a5628ac4a781e7034243dc1c7839b00be0ffc2948a2d07fa046c51f8393072e27cc4bb810b22621614845411b929e079c0d090f7071e1f142d483ff023628bca158fbd07dd046e3aa88c71122253c0f381a1126a08bc01483f3124a1a9c4f989bd0236505451d8a29086f1994915439b929e07940d087c50b520e6c4668a291f864d8c45f89bc881f00a400f8017129e01d44cc8a37144a35b4014852b14560ccc19a89db216e049416b867313e60fbe8588976876b1f343148734836b19640da43b18f8e47d21cdc0a9093e42aca0b42e7846634aa11ec8bf22762462109c66701ff12ec07f41b584120a820d0c4b10d4904663db90c881eb0ff41ff89592262252206bc39f242d00a601481a1091a4334a254029823200a410981b50232035c20780290b9616ec1fe83ff01ea1b9c11e85852262281c3648f6c81eb068407a83c100520fec1ff9335212508f61fe8f6681eb06d41fe8f670d821d540da811901ae103c1fe83ff0eea3d947a3823d1c5e0b9c9ec88cb115613dc06a817d006a0e6c07a885885cf035c01483fd07fe27fc89892e30b0d08f60da80d7081e00a41fe83ff012a117c447888d0fe223349ec89ff2262161ca4c918512ba439c4e441b5823200a40da82138aa611ac70b8212836b035c1fe83ff036a44c44ff823d07fe0ff48988fbd141e1d142cd81a10232035c4b983c121261b040e887c9081e00942e482890506199c86287af0c0e1ba484f423d87fe06d401483fb08c506d608c840f0052172c2dd823d036a29c417386e70b0a514453b41b5834208f49af81c9039e02849b1811901ae103c01481b513fe25744e483b50e8e0fbc2c383b127fe52643df82b721260ba4177939f264e279c02f833721f10fbe012801708a6260404f91ed27450ed608c840f0052172c2dd86e70b0a514454041b58b2a068411e935f039e02841fd93630232035c20780290b96007c2dd80250b92170c00b83ff0f7a168446388cd1f860b9c373858527ae14b43748d57045a1e4c0da8095013e0ed4503942312920a0c4db86c911aa079c06382971dc906d62ca936307fa06d429888d525be3e1436489d305323b0a173c40f0f7a1684465890903424d7c0e7936307de0b9c21b84698e8e0ebc849443783420fec9b180d700520ffc4a489b70a5a355c21b82b7277d0fbe9af81d50cca167c06b840f07f60ffc37486ed1ffe148c4fc42e78052431c27a86c1081e1ef406b83fb07fe1c543888333066e0cec30382e70a662752173c5c3273e2b544c5423d8342035c207802905ce1ef42d088cb121208f44fa83ef0b0e1614a4c874708d21b04a0689dd09231bbc19b871488d31d1c1d8909287df103c08c80290b9616ec1f786e728a229421f7c0d713ea06843e4874707561df211ec40f0f7a16844658909108a)) (q (ReplayFast.packedGroup 6 0x7b60e383ec835707b40d542af8f6e16a211bc237055e0c541b584be846f0abc187823706d20ed424f836b12bd08de1878237055e0d4c0fe81f903f648c480c82a7127a1e9c32a879b0f46257c05081cf0392474c1c6912d0f82252c0f489471286164c1b7830d0782259c18483bf12710c2639d81e9079a164c0ac915b0ae2231c878884d0fba0c241ba430d879a07f40fc81fb1e363b641868eb886a70db411b82af03f207ec91882a70f3607241a991e9131d0d4e157836d24621e9c8e9879b06a644bc4eb4353855e08dc187836d07360d4c1ac81fb03f248c43d187ab0f3640641eb85bd25b6282ca71936d0a52285a1a9d23103f607e415381c906a50e6e91881fb03f20a9c0e4879b062a2844896899a86db0c3c0f382af06da0b0c87b82af061e0e6c1b682c303fa07ec77483671da50db60fd83b506d60db491887a723a627a49a88337150614a451c936d14cd0e6e157830f073607f40fc81fb2462406415387a3285e28021dac31503f207ec80c8a4a8737079c16190f706df07ec1b6c38f05110c3e1578315148e08dc4d2836b14f2195c2cc81fd03f207ec91882a712b60da43d3879b0f4602840e781c923a60e344f289fd061e44b450e430f879a07f40fc81fb05861f0c0f28ee91da63ab4186c36d06de0c34187904486d707e40fd9018846f0abc0fc81fb20320abc18a823706d60da44af849f14950dae2de85c5045e07e43178e70846f0abc117831503f2291c53c895b05820da48178e7f1d5a39c402f82370c5a37048678a1c86d30abc18a836b06d2256a1b5c2af062a12d42508a4686d312744a84315816a19c458b42af9cee271c15783c113a10abe1b4831512da30f44dc83a7136a515c04a8d99100e0aba011c31500450da618a896d0ade271a011c02328ad0d5e3e48920862b0efc73b43139aa60c4a15cc11305fd0abe0f1857111a6046214fc1fd03f60eac854429b8cd60aba139c7a10f320e7c9f68388847b144c88242058e361c943d741ff810e44720dcd10521f63fda0d0c6671965057e47a80391abd046e2958584822f00343a5874f2a1d03fe2f8883480fb078c0f081df15e501e60f1856f09560264547406792260ae2014c5510a961d142c7402596223acc7e78aac803f380c2138f4e801b480400f800d096e007c51b802526c6003490087c3003e01f44ae8a4903ca4484a764025801a48043e1801f00fa00a41f983fb022e4eb451b89c912ba40d49b781e529da43e48bf886510ba218c03389a70fde40dc479835b018e246434585290a5603fc03c939114ca296426581fe803f00a46b68117001a19d403e802907f6046c9a8801f05860afc1c79363129e24fc260835b004a50ec394934c8237003403e90fd0d4a08f2012c02502bd045e08b86a5146d045e00684af09662572012c07d00520fec02f8e070e663cda00bc4271e650036006811b00520d6c00b80251476098c1f78fb081b31f348624025801a00a408d835b002e098c7d8936300fa0fec483401f9f4a08f200bc029001a0d6c03e86290e5228ec7a08017003e3944014835b00fa0ffc79c83fd1e6a0fec79983f3080e3a1a00fc029001a18a400b8a5b14f60d6c03e8503022e3cec4c193730ae210245434017805200341ad807d07fe3ce41fd8f330e523d046c3811b0c5227ac1e68a3b003e00942e485c307fa13a468e84eb0a52051c0858a691ed629ec6fe8983023a100c898842503c6293450185a326c6056446389cb045a0a0c3ee8eb505363b5a006c00d01b2068490081b9129e005c00f80750976057a0d0c0d9001a007c014801707f6253c03a81a10e664fba0d0c07d1bdd036600b801f00ea0364006807d034228946f78a25005208141cd8a368343005c00f807501b200a41fd81a10e664fbc01482bd040b0d5c27a41a1801a005c00f807500fa37f20afc07d00520fec70387331bf9036608d89a9131624fc4cc80d9091a126c866899c81b300a406c8273134d03664cc80290a5237044d089a709ea4db40dc899c801b046c01485290a5608144d4898b1342267c00689a680c7197ca0e400d823a1bcc2cb83cd133224c403e83f307fa0ffc49f936d00ce018c0f381a1133a4d8c9af89890142073c2b385a31196231c46488b1108a1f7447e85110a1e1384189831501b217c426489a322621544507898d0e6e26bc1b4815f0f6e48cc006900f0cb62032139cd6d047b01f408f4205823608141ae8028840b007c2e1822b00fa081411d8eea8423159c494420580fa3ad20dcd3632645047e3e294b8823748040dc80290a56081451b8a2b023600a41a88125240229fc33989f312ee0e4408f411b82360842102c11b003e005c03a8205005236bc08d90b90a560d44092920120fa4d8c014807d07f60ffc53f823d1a3a1ca4483423d80fa09ca102c0291b5e046c85c93630a560d4485b812524020fec1ff8d5700fa051c11e8a7f05d60bbc7a0820504e72964520897b13ee0e449c6420581fe01f427582051e5a41cc9db423d80520d440a381250ce5081603e83fb1e6637f474382471441046e01494ef06a248041ec820518ce046a102c07d07f600a431483512876123437d90b71b5e48041ec94ef1dd6308c9a8838f04120ed410287cd04d6053414480290df60f5400f80250b920a0c1c18f1f08f61eba0dcca3b00520d441fd83ff1aae) (q (ReplayFast.packedGroup 6 0x27ee0e481d50e9a054a4fcc089016d27de0f581a48f5b1e7c3d6869493eb3e1c9a98e1293e704dc0a181da803f007c7a249f19fa6542c70349ef8d3a40aa1d8c9e50f420ec24f6ce77039e072408a81a493d70c1499649e99cee1f242cd869493cf162c2c7865f27a100a6014858693cb1b744f1c7c70ef12786115860b0932076a4efc01b0c5927760e789db839206a24ebc7a10f2e1cd24eac1990322076a4e9caeb0956330a4e8c1eb1db5272e1eb82a50bf2272a4e7c249048e38124e5c62b0b931724250414b84b2443a09cc14b0272255a4e4c14b0272076a4e3c34324cd271609d814d03b51bd645986f49387250411649c18c16076a4dfc0e1005526f60e781d501dd26ee1e982dd12ae00aa4dccad3160e0cdc57549b780e207ac30581a8936b4c0491145498cbe15224d9c7990f4e1a624d7c5bf050526b656382b115e50df6145837d052126a62ee915c934f485493a49a595fe0adc65f49a399860cdc64249a18c8e4b024cfc633133b3704033499b856e2e7a4cccabf15d60ac455447679fee36bc2fa8630803b006c00e80190c3a1d9a2a2c54503a1264608982fc931f0e0c146498d8cbe153a4c5c2b3057a30da08bc3d3022e1eba4c4d25128a60e9c88949778ae215645bb416f82de05ac0154133807e04cc09f895712ee027c0c48942930f3bdc9be8efe825304a407749858962047a4c1c1c9227126061ea812503b525fe3e68629218925f62fb936492f70f5c09381eb0b863b6c0a980730c151d36081810f07dd07de21f874d03ee122a4bcc3450ce507b616b839f03d90a06140816f22a525de0118957007e138404f49738f5e167ca52493b8aee24ea4b8c05700a6076a4b7c1cf20763edc334848892db397c72e84eb1cc925ae04681da92d31cec1ca81d891af02a432b88d68a630d0c29846af888e1114321854c8d5b1b9c4b486ad0d5e1a3c34887ae92d3532c37348598bb608022cfc59f10b117ee2cf85fa8d9f167c36742058b3e08124b3c59f1d5125962cf8fde92c3167c667495f8b3e471a398c59f0e6125762cf8fca92b7167c95d48978b3e225a07ec59f01f9075e2cf81d68b87167c2e149598b3e402a4abc59f288925562cf950492a7167ca7e49518b3e3e8a4a7c59f21bd25362cf95109297167c98f49498b3e3ffa35bc59f0d6d251e2cf91e481cf167c07344c78b3e131a4a2c59f22e9250e2cf905c9237167c48d49418b3e420206ec59f01b912862cf84a08e33167c38c493f8b3e40423d7c59f0f5d076e2cf81da927b0ccc8fd9325287d24ee3d993e690870ac41598af08f57167c42c841c8f3b501c6a6461b809e0974886459f8c3636943d5879d0b3e210a49cc5c10b7218ba49bc8150fb24a1a49ac033046a3542499c25b259924c61838d12924317e431749138bba4bea483c60d0c222cfa477c8ef16fd1e2e19d8c908a6b23347e1888e88db006403a443382b610cc22f8889112222e4236878b0a690b5637991bb117a144435582d525a124162b6892891f314ec82a48f1a8f612dc34c48ef96be2d92468c4c90d0922f637993b884e70e4c80b41ed868209cca19832d0f2e07b245dc1511dd522de2b690f091671b7c368847a915f1f242998698915b0adc15e8ba2915702bc05984ca9147117477f4893895615b4879488f83ce031a3c7c0a70f1d22360ef857927c5220681c83e490fb15bc8be485980b24c22424c7c121fd20d604c9028904305cc3a883a728150ede3e586e5076d0db6a0682d709320db240fc4490c861df2403c1eb211a06923f0c0b300551f7e1e181690b024b3a3ebc1e718d11f3e19b94708f2b0eac13e8da708f50c262bf83088f27027404d812a8f1f12d40f390c08003000400480fa8f0b035426a477b8b8a17e42fb805d00551d9e31181170cbe05d23b0c7450ef11bf639c855911aa231c08c46f58f4e1e6c39a46cf88f6246c31546a78ada45ba352d02525b91a6e1e281ac8bf717eca7246938be2012414a841311024b42006c00d0d9d1a2600692a28d0b00348e14681801a409a0fac00d03e9032e00680ca8cf7003464b466b801a1a4a32fc00d2a75196e00686fc8c9b0034519416d801a05b231ec00d14c518b600694dc8c1700348c045cf801a2c2a2e5c00d1b71172600686f4822b003408a45c3801a537a2dec00d226916ee006950e8b3700346ca455d801a477a299c00d144514c600693048a3f0034a1c450d801a459a285c00d235d13de006921e89eb00348fb44e1801a4522265c00d23a913260069062898f00348cf44b9801a3e7225bc00d214512be0068fe481bb003406e44a1801a413a24ec00d206112660068fc0892f00347df412b801a04aa015c00d005511ee00685ce8627218442e8845109a0c4a237c2a5051511ae01c9256865707f40fc83470655074e0fe81f9068a42820e8c1d103a5118e01d905e88a71bbc4824233846208ca21bc74518fd10b605893fc881f177ca584409810a5192203c0b31b190ffe3338dbc87fb175ca9243fb825229ba1f9c3ab266d009e0138da287df0034149823721750fb60f190ac87bf079c54743b58f7e20821cdd3291d290e363588d9e86df1efc9d2436d8f420cc21b5c2e71cd239e411f8dd086d3052418042418482054440f435382b2488218ac1690afe440a187c4511c1d0c3625591d90b4d0c260b481eb25dd) (ReplayFast.packedGroup 6 0x32c45b08cdb072a327a493cbed179a0e4c5de445988b2249a658cb61072e0e446584eb9874e4eba22cc4591f06116c71a4eb3a6663a526d6c19b0326076a0cbc76b1295063e0cb818f03b5290e3d38a429b2735f404f43eb8f320faa072c0e51b253216372830292db32144b684f11b593abe7118e6308aa3962754c397245138a631f8448914738a44518efa9cf339e477a47358f8e1cd2501c3a124e918fe31f8a02999b121424191e103920754666471d8c8a190438e4ea5a37e4b02747c56f16fd2efe76a8bbe9cf339e477f4e8ba0ca4782744c5671ee139e622a8e289ce70e0494c82e29ce3150c2834e6b99722eea734c3c10761394e37d84f49c7b1c0c8874e2f81220a32317c5bf0b6e18ba710c3b30521385e2b5856916fd2e161608b849787059c68f4bbfa58e1b1493a46eb97862efc3758b969c0b0e4c5e24bc197822f449a88bf298d752a408f8b6497832f045e8839317f12e461cb8c9c970b0afc5794b6196c22e141c98b68920f241c5c8861316790ad615a8e04964b2cfc6048c1119722f2215acb25056a0b045654b2598d60acc5924e059d1630326ffc4c90559045e3e681168c7b39dc31e45c383d6170a07cc24701f112463df84908d0b48c4342468180461a020fac5b703e917ae2bc85ea89ef008c27b44af804612ba525c7bb149519a60f1901a83ef19a40fb4281815a0a024bcc12512f137e63de9096885b048c2164941841225026f8c597237125661eb89588ffb0f343fe40f9806603e26a3c3cd1a8d17ae1ca91b08487090c2f544f5a81213d22cdce770b3537be27d92549bd30af408f4d639506302a5c0d1eb1ac62e026f1d24f04fa4fea6eed44712ae1e7c34c478b8f1631e419c8cd895932b245e88aad056e2e724ccc99905660af46184dd58076027c236c01108d92fee3598bfa9ba72f4c2018bce939f273c6ea82551d1d3746673857319a9372661b89cd187d33b660f87b719d9126619694090931297652e81f9065136f6145837b050536e6322828a9b6b0e041444dad89da3dfa6d3ce291dee116c77f4da59bfe091c744437b85160dec1484da38d3a0a2a2ded4090b79367e6b18b8f0ae62e025d8cbf717622f426cac5cb13cb0f044f24d9381d2076a6c6cb0b17ce43c45e64d7196662fb41cb8bcc9adb2dc419c8b549acf4dac7104bcb9796359a5d5cbbb17560cdc5e44bcba95a0e5c1c88bca9acf2d04a578b309ac715d42bc8d229aa70b741c24d5191362f9a29fc9e70a7e07426a6cd0b16f2330c9488b7922a23292249cc0b16762f5c1cb84928a7f14fc2c54d398b8e191453187ae94c3298493a4caba4ce0992616c39119552d2e6168d9916951cae73b85cb0e56424a695cbcd1862082c63a4d1f811a0a0a667ca4f1bee3abc11a8e80992f4a941804c91877e27da642cf85215e25b25a9d3bd0b150b9e2b68c6f0ade2d4c1738b4098ff091c7524c6f8ada15bc5b94c698f6e2b6c2d34c678ada159c66d4c638b9e1eba2cec59d0f5d1a263e6868887571f241d5874721261df417486e525aa05cc2c34c53846639e46e9823b1cd5308e3e4877c97f71ac407742e78562047a119c2e70466091c1228de29773023c2224bb58cb60b8a5cfc44d1c11293e5278de90462376a5bbcf2d0eba3d0229cc5390b092dd61cb935096bf1d1c8494b518e520c0a324c7a10c912ce6087810300552c5e2128e909627492c7f846f58cc2198c37a4b118412089c4a0cd4f12812c3e1fb8fb296172fb45f385711665024e0e6809309312bfe2ab856f16712a0e2b68a8295af05b468f4acf85c60be2547c57116e92a2616b93f691372ed45d18bfb17de123c44d4a878ade159c59b4a8597ae30245e28b3b0f7e49fa49ec93d23f11b9e4a986e6950715e459d4a1194223362540c7010c0929fe4978df282530b64094400d9cee00343bc4a7d8a52517a53dc033251929e659f8b2d066e2cc253bc5b50b821b9a53ac12b0932298a539c7a71fed29c6223902a81ff0fd407f4a6f979a48a45f34a6d8f9a1a2490c86950e6a19844594a6b981648a45ee47618ec2163a534cbb917ba0cdc6084a679cf63bbc1278df094cb04c4382910094c717d43834a619a86423a35dc6bb05f5297e2ed8ddc94bb28141964a53828e294a52dc4c323c1296614282a8866328141984a558f7a426c9034a1392a6284a529c14904c129461ac8982948f291c1304a4f848e08ec7394a4d84763b02525c7bd0f6634e2524c0870915291e2fc8950948b0cdc60a493f854a09823a5c7050a61196e1e987af127e1d2a324c6490cb523ee47d892c94871e843248a0487370e6c74d4a418f921a5251fc95520e928f62cf841e947725c41124773928225423b6c76d0ee528e60e4874d1fa928de1a388b30e6928ce029822a93bf00644ef4a2f8b1e162c27c9130945b2f345f6916317cd28ae19b93aa945325041154a259c5a38dc2138dc694473a642788e9e8867158c2194a2189ba161250ec35913f51d2e3a5847a93bf003c4ef459d8b3a1c0423d4a1b837601e250bca9715de2c3c9d58b14942b2bbc589833715ad284e4aa850694232e0c69093ab1a4d283e3a7847a8ee71dcc3d74a0b9e7613c47a04a079cc2372c2138e56940b1c0c37f847a9407190c3d74a0191660bfa393c5c70e0d1c7638e87270f5d27fe7a48e03084a3d124fec5cf0ef9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f8a3ebc8d310ce23347e191650fad251608c8dcf1306450413481cb012a3bac34b8fd913320b9c00b8401091a3fcc8d3894516d6231c46688911f86401c59a90e727562ea24a2c4711f651eb666a8c8d066e34823c4d229293a327c99e8b68839704640e58243a23a020404187ad13e5072e2a98095023242343c4838f050a09a48a086972986486449e848d1fee072c53c947f267a2b7c5d541cb8d2e24f490c94c313063f648a08269050a49940e5908d0cea090c7d584bb08e2005a121cb5304861db4a5280168f1304643c486972662290469b8302910310fc5024789823242343c486968faf2e646a48aa68f1312ec33294c30d2a1f245a947118f7a4cfc375c7bd0e2117fe4a28f9d1dd10db68df950085fb02244f94197832e2472173cf8d15690466011811903b3377481c41199aa209848a086070232044c081810f1e8a17fc0ec838f07820e9c17b823301e212341b68ac90dd63fcc7a082fd1f1a1e2437782e70d92326a375ca79105e29a4a3f8bab1f1a1b244b442fd9fe60bf4a2481e517ad0db67758a6b14f251fc5d58bb10ad205643db83ec85cf1f5c9a88bdc83b30464148882b223904666a882612a124504347848d211a260c7ec81d921424e047fb82d729a21d9c16587a10bea07742ef906b131e14b4119838f1c020b9c1b685072082153c93a828b012a04645eb8ba318122ac460f911e823304645e08a830ade2d0208cca6b245215b43a8811886db12342a984f906da0a2c1369275164a15442458c1f1102496c2d186eb118e213480993d31809220668e8bd7174622045f74d1d8b4648a43a8436d8aa6123404a836d24b62f062d187510ea64cf459588f9856e2a2a3a9d17915491d469478aa686db29ac75a8a8485fb3fcc7758f8d26b24d6c5eb42e7a7020db491e8019258107666a889831fb24504347869105ce0bf40ec83c10396354434786911f4a0e9c4c18fd922824c9c3a985f50bee252c3a882fe8ea70984a84900b112e493c1198021176236f498a896c83b30e9c1e081cb130609846ad95090a4e298c3d787370ea63e4c80585f703b223e478941d9871e1b041198a7903b251fa17ec1cb1aa21a44130898f1296260c7ec95090d1e0bf417c41d983b229a217ec2fd112e008493d42fd87060a22173cd51039609848a0868f0d22123417e83c1074e0b9c7d282ff249e08cc68e8bc085cf0bf46a889831fb2072c13095090d1e1a447c982ff1aa209841e089831fb24504246850104663cec1738d62a017247417f4f93874e225c00980211f250bf66a881cb04c21a4417e898f0bea17dc4a582f90ea34f5c92787510d79263e48e830285fb098417c81cb1aa21a3c34882fd0a4e298c3d789831fb254244c7828d0706402a4c7cd512a12072c293868f0d220bf453187af131e260c94184bb112e122c3a89020931f1a3c348923d001e006400d809f131e225a82fc49d0ef1417628c848a8f57167c0ed87ab015e00aa2cdc7c90b361a6282ac7c913f9413e4fd8fd8a0730efc81c405d892e01726eec10b206135466a88103021e3d1481a8d51021644740a181371bb935464c18fd91aa240d61458291074e49d48154d51804640c494188af13063f648468261046626cc94b8ff71ab640042ef891d14ee12dc2fb85270a0240d427d8afb1aa215345c58f70a07744a45e94e01979a35c458589991c0140e60858806a06b12244558982a063027404d902f892e41f24b5c08912d53ba64a28ee8962f2c5c6eb441993ea289422e92e6878f106420d85bf078d27f601189fca053173c7fe49618a2a2582813c7cd204b4f9434a502388ea076a80dcbdd023e302a56dc7b715b60462808cab7154e0e4c552500ba55e225a78fc3831e3d3efe36285849b731f3401186b71b7216ea76bc63f204104be097900a984b0e9c6124eb5a12204647df8aa68d771aec7cd4a49810229225dfc0bb1bf909ce5588aa7156e09cc552429581222efa121ceeb1e7e37f479e8eb51dae174c14a8242a01f2a9c9a88ab09fe72a9c5588ff3156d402e05994829fff2a9c5458397156d282e5058e509fcb15b463440179e7a005c6fe4fdf811611227e9c4a709462ac2049c1d501250bf635b895305f93f468f192e129893f3e281858e9f97163c2a64fb39f663cfa7e0cbd120e62fca7dfd25917753ef6281850106053eee15b833717291b4e36986e108f52cd659a913316553ece79d84511e693ec64ab809e9f5f3cfc79d845d1c553e56011849d20d526664cc8f949337266c5e94fab9f2a3baa7d2c9531add3e8e13e8ade8bff542485082eb051217fc1484f9d84fa11ea7cdc2fb25020c0a7cad28b155117fe1428a1f24f10db69c080230bfe107c8df800f003249941b683bf15293e4e04f8dbc820f041c06e4f8d97b60adc5d34f6b848a09446ec4f679bfa02ec7154f458cce1a127a1c33b1a11015602a81bc9b03510c6c08ab09e5b492c1014ee580363b9278fc6450ea517fea8585fe9e37441450f4f15808a1642417c82f15693c4e24584ba947b17dc51e4f05a24e19a2629c48906d702cc886423386d6314c11993689de7252c23d45ffa702106498785ff065d3bbe55484ab17cd3ba68b4847a90e317e44384ee5803205d44b84ed9a6ea41ba769c0e505c53aee4b8910c9a6f14042c74cb1981212d455a43e7a5a60f9ca2c8d3696c3) (ReplayFast.packedGroup 6 0x291e523826a9a4f1dbc3b481d09927336c64983371a4d320e65e8c83066e33ea789cd1119920cdc64547fb8ff63f82788c1f900b600aa4a8c2091a9e534484689509e0f1ca43194ee98a8e1122763d3811b5e14b2761cb7924522d921c0c0e50702225a3d4c7a90a453a86963828a9ce34b1c29e8e708f3f1e7c8d04221844211ea739d4a527dd38265f38e091a11394e96388d8977314f45dc4e4f9c6e3e1c22e8f8097171d744fa425584aa2e2a704c6130c1e341a232c4651191379e33b9386973f075407787e084fb09f41444a7f973e384a118ca7f125e375c1188de69a3f347c9ce430f9c260c3c7044dd19c26382422a8dc698cf08548df46af98ce37422a5c6af0a95387e5588569156d0aa686b8a330551376e7808e4b1dce4a7473e4dc396ce2c343648f9e9a2b164c2cb85991a2936967b58da49437286c62f4c7f856630fa5c5cc7f1c3d2e2654c856d153d088e11184f495072a0c6e18b40958b376c5c58b8f0ac22e220a0c843158904d60a0803f026a042c7d84e1b95462ab45588aa7156e2ad441786ef03d24b6258ecb1d163215845914d3ba39a2e4c2b78d3a9b8715bc6054b1d8ada155c58e49f9854627e24ddcdc3060519f67c88e1b1d4219f47cb432b865626ea58bcb171d29376e2b78dda9c031a747e8408d811a39ca1a3c3471ca537fe0118dfe9a73014c700474f8e9e3e8a1d2c3a51c9d1a262e2868883eb008c0fa49bf8aa623620fec1fd137d0b5608e82d4995b1f046564b518f6652524f0c1f913c128de1ae8b50939707e44e546a589661a9237ec5950df919263d386488c83190469c49bb8df628da45dc1fd13751ab62ef86ac903f22ec9f74795810e207a14fc29f0f2937c61e68df0801b1f1c0064c99993251fa75bc7c7274d156e601855b18110ad68c682b495b312ac56c4eb5869a534237fc5c10dfe4dd2740d1d7043e1e9c2de4d3385762b8206ec2091a9e03723d4c7990f512e865c685631a652e0e5d08b8096d3079c9f04b5996b22e0c19b8b688abb0494502855c86730cec19c8ad09bb715e46ed4e05906a219247fc8ff1e0d360e161949299371bc43c08c9a8907121c89e84829b034c1c6c04b279b062c9c6074e01854608926cac2171b2937de10b850a9bbb09dc1534c1b895e499a586cc1b161912be86a84ae8837538405880b5083534969528368895f12bca8585b51a49376e2b18d34999b49d466649db891225bc4ed405d80ba00aa6e7ceb724e936e670a80bb1c7529369e78a4d1d790a9e1f782a69b2b0a942854d8d83c616a212ac2550492376a6c0cfa9095a12a45814d6d895e44f2655c349195514d629a85a09acf1ef438a4d6390fa2e9a6b0cb3f01322ad268fc2550492375a242c4851a3e2c1415f8aea9aa34354963878099f332f467c82c315f917260fd8219054a17226a4ce7d1dfa093c6f94d3d8136027401541078412353c08349c7938e44f2242caa9179a0b0c5f44483890a120c059945a9a3f0b0415e8cc4895f4354a8584af29920a9a68ec1cf039206921a7c265069e254266ad35119792e461f782aa96b73a04788824f1bed23be4778b5b17220d941ca88ee993744f411285fd00a6122a646c65911b5320652587b70f8234f23f0c0af0fc110562868414985b149c8824913859a17747f8923912252fbe072889695034bac18044cd8f32133220ac41515012f068299022977f05244fb4aef9d2a3afc11a8e0a952f2bbc58a8397152d2ec665b8ce507222e325d5c3f91edd2e862ba857316812d6e6168cc88d73302c7028bd6870f4b8435e8387070a1ae49c14b4b9d3e385411a8ec6966b03aca47446591161192592c09901891ea63d087a70f52167253ccb2101322e322e1c21f0b85296616b8a890f420e1a2e1c1250b8641f244dc4e120f91e26709845d1b8d062e0c5908c8ea340c440346bb873e362a08cce151ec2109c7c441178232045c173c02314d9045e827811905ce1aec347839d022d0bf615b8b2a822f1c7c011811705160a44394895d0c8a36e48688d1f05fa0bfa35dc7cd1fb616264f7828a85cf04640118d95073a046438f889b0d1e1f343d781190c3a008c311865f0c521c7c44d868f022e123411980950e5214ac29491411b5e076435d8bcb0b1229643c48d611df6496c5e5944905ce168c464875110021d4c15b8b4b124a2e823c4cac90f122fca44dc233023218a4295852922821f346d780231fb6400c6c08a7903b2226c8f5858f1ee129e601181d91c01268e32f85508233008c0ec811882f3268c6844119823205e4535c6970f9229aa4b4c96914f11e2e3c58bb095bf50dc8464a6b91da12ea446ccf3066e32020bcc11915be45041348b2514d605e459a882f14d229e47e9947f1506456c04c88c9144a38c440084bb111a11c45d58a2f1c692cd608c8dce964b0464134914102f2359c7758e2b177e3fca535c11915be09a48a0940f14d52b7e90c8ff694d7046413481791ace2ccc55480991c55263e6b88d8c92d335b419d833516b525165ab833716f91f5e2c4896c85cf2a2c99e8aa484872be42b88a9082f3046412181790f92046401181cb8a661a520bcc9832282046413481cb012a373c4a286971fb248642468ff714d229e4a3f882f03be1edc3348571119220046c78bab074e1f5c1738fbb17322eb41e780a71cbe3b0c7a681790616)) (q (ReplayFast.packedGroup 6 0xd640ec503b812a0f7a81cd12719391bd60118c49133248ac314835b0de940c60858a9586864a2417c891120d216dc54a94729d4f001c53542699d4e09a2811c5190835404e8df84baa01f53341354dcd806600e46e6500ba0161ef43df8cc2a01734243e28cc6a013330c25a8cc4a00b3a542eb8f729fdf2ce41814fed84c63efa7eed1bf0c064782272c2ff209a493a073d25d0a6e171c41884e5262a039a7e2c47109753cb60438023007654b424b89d49de7277c03a4e8f93323d142424d4f9a9e15e42b68b789a9f3a3c68540578412353c932805300ae275275ac26312822b5271ec39d007e067c1974c458726311228ec82d1edd126628e813b1d6a298a1f5ca1904590d261a483eb0931387e1ce803f02160cba099c39d007e04cc1348107065d38061ce813294972dbc6c18a908e7b0d64033419d833a07fa167cc1f2776292a0aec73d059e05726d5c5570ac2302a58fc10b163d337e20d91e0963f14ac294816703d6008c1d691e7212a06a471e809d09c6125c3988b1f1c0244c42c28747230a02dc4f1872d13052c7e01181eb075a42548f3809d092e1cc42958167035238f405988ba94bb025406246eb81ca3b4c375832312ad1bfe16d86fe894319149b284a10cbe3c7c52e4a75970a2c7a48ad18b12291cfe3df833b057a4bca1d8c73f0761290e4158530947b2bf42558cf69433187c135432f828604dc7d840938126290c19749db8bbe4a523fbc0d50fed26de31990a7022d10960608424926f0974478c04f10ff00ec03a48478bae093c9378427126d1fc62eb893722b91f1e2eb824f24e1109621290088f3f14dc96347959fba0012047c08f13891e4e3af8f848efb177c394850107ba35ba3bdc4c928c51dce3bc8a40893b0a8c1444007893a001ca7b473f9cee1f1c310862720bd1bae015821b05c504a608092b0800f1ca4a3c812928c22e1c2ef83c51cee0254375819f000e0f72375c129013602742ef862b093a0f14375825f03d60bd4844877b03511bae09485df0c5617e424e8261078a39dc094849d0dd602744db46eb8bbe18ac2fc809b108e098234dc9db205912760948f070939166e3cc8a18893b4b141e2877f033e04a4319873306050f763b7876912a63bca094c12909760f142cd41b1a52e424a094c3c505221e7c24e85830aa619943e48cdf2776181c1e28e770eaa05dc04a809d013606440cc80070d36424c4a587af0e32177c4a985ff0dd229d423d863113aa18dc11788f1016a1f84144848d04da04a438287730a2a1f8406680a10d8219d45cf82cb05d2045c02f81b11d0e3cfc7288039155906c63c9842f0efa21dc43f887b109a1fc4466890d03620f7437590b515ed0f7658c8af315ca0f6c80941b19b56030c0d883dd19c21cfc6504793937236ac0bc477d9dfe392c73e85db24491cfe39f837882531c1c26f81288d371e7c24e8095000e06640c8809b0cca0f1473b87470e861d2434d81db09161e4c51e469b816a49ea24ec6650f92337c1e28e770efe1df434d85df093a1e542fb89dd09151e7e3e483c51cee3f14796879f0efa27f42e58291013a06540c4894f1c3d3f161e2877f033e0a42796c19f2589387e2ef90a705ea045a3bdc1cf02c61dea70dc3c30a3d2ab62ed8f2c9557398c72f84511cb1226601d894e90bf1f844f9484780e21382373c5df0f5e173c37347c184ba46fa372c34d07ff08541ff83fb147210de03983ee87530ea43e093b48753301c3dd8c088747217c8b2432b8dca10da139cf751ec611447b841cb9f8a0312055c0ab204e2ad2055c1cb155a02ac2938aae83971c24558921903960ccc8a08aa7105e448c16b8aa5053a29ac55b41cb89d21c2434b848d2432412c807838f13d2387c70d8a8904e502ae01180ab156e1f240e540ab81562ad455887bd0dda165c34b848d2432530c3aa83a309022a9c8a788cb118e211442683a9155615b41958333105e448c54482cb154a40449e99233245209b414b90d515410ea6959869686573fcc1d4827281571f348628aa10d2a199455580ab0cc219543448697091a2aa48a3832b15450e8e3338aa1079e1e6c32a8ab70d2e530c42383a315164f7c7f64847956a1994555865511310e8e55a86ed0f66165c42388db0e762a941d183a982ce2ad4a0683a9154620bc1c4811d27353fb655a86ed154e1ee43338aa1079e199455586630caa165c90c8fef1fda236c199882f0e764f149ba4fef8cca2aac32a86971133123445a889927262aa27f6c697091a4de443288992266100c5544fe38bee3fba7f0c03320093f4639486ac9f7f004c00d8074816f012c05b4c45856e31324d2c9a518893eae5de8b33155217ac5f64a97952e0adc62e839716913ea61e683c918e9148e3788c9b12c2148a7d1caeb072e2c220c1c1df0132060a7ced03b17593d7e5ec9073180d39ae5988e6b17b937c639d8df09eab3744127842093871ebc18f89c28a83190c2a0902085030a040154e2d9c5a3d5422a8f5e9e3f1adc78f87ae9103220452147618ec2161a71ed3ff1f7d1de63cd87a30ef10ca61948e3d224517ee2fd841e9f2f10841238dd0935f39dc36289af1345156e2ad8b3e9f27533c0774d499a3e35220e8c47303a13ba624581d1811e3ba40e84f919ae229ba307c90716662df43078b7a99ab335467b4f6b8c024f5a68ccd191fd9) (q (ReplayFast.packedGroup 6 0x30fc0148479098627443d29269256e1dd4620811705ea3a0c5df4c41828e3a0c4fb4c3f9a4e4ae25b8c7690ede25025b4c5f91db12d562898d6880f70f3403d4afd81562aca57cc0470be208ec97247fb81aa1fea01ac0350062371a454ccbd17c20af457e4453856630fc60984531875214e6208bdd05662be217ec85305fa2a341588a8a90a72db45988a9116e2114c5aa42fd857a0bf23cac1630a8635dc7db44f39b9a390c0188dd8854319641504435a0aa18941ee885287ef068c5b4415f91d624aa03fc5db24c500b620985af125900267b484551c6e00240168e9b0bb63da42268f731fe2205c474815f1f1218e403f8cab1e9d01fe7b48c4503460a14770807f001200b474d85db089a3dcc01f8e611fe2205c474881911d6204c435815f1f12354c2748e6c82bf002401d8d491ed2057c7bd8e9b188a002401f8e61089a3dcc01685db0c7214041fb858f0eaa4b0c55643f782ee42720afcf691d363114004803f1cc200ec708844d1ee6004c01685db1fe218e4007815f0a02204c3ea81f107ee35a428485131eba011c3e984350826178c2f884c309763b14332878104522944245415f902621ac00580d51ef613f4674852f256610f2004ce9b02be3e2462280090bb613cc92287951c0239823cac5db09e60a243ba80391fe2206c3fc82ed1e4e034c7fa858e89e7008c1ce80851aba54ac0bb8191033239844a1803900563fc40668d5e8013002474d85db1ed238440198ff1102e23a4409886b02be3e242268f73188a140404f80771aa5002674d85db1ed238440198ff102be3114228819f1cc23bf4708881b0ff21e540bb824710361f9c6db8db3244a427400480cf01a213cc52b88a9017e02e43ee479582ee00120afcf69089a3dcc6228e9b18d639840af8e11195a3b0c0bb879520b139b674d8c450bb639b2761cf6918d6398474d88f5103223ac622844d1ee6057c65685db1d8639b627c8f7b0ef639b429792f69d8723d4409809f00ee205c474886b0bb6354e31c858f0b0e1d5429786531fd610f2656c5db0c7213a4656858f0b0e1d5429788f51026205c43588e90ca619d425f809f08ce01dc21e4cad9c2218e40d18f4f20b2205c4748caba586544a0afce611ee60e74011813b029a12ec7d8817713aa057c06687e098d731140cf832f873a0cba626c24b24853126182822c988b3da42288f809853490c0048a7a982b034c35192f08d7b160c2c086bc96d31dd469b4001800229ea3bdd1f30f0d1c4636e87108abb07ec3bd41d383a615725a3c3d9026104a6090812893f302bca74416b82d6354a074c05313f10236074808c957f07a45b4434f869e09aa515cc6b1d850b5616a920492c3079c65643e7a02a0f9a2e4ccab04d50f5e1eb85c88ee3258451f41978ee2065a4ccc33b1f751bf63db86fc80ab17dc02a48539cee417a388c35b07820ec2098cc49133204c42ffc62900460d6c5364131989217fc3e48799026251f47dc89990e220adc5848a2b15262afc1a1857103d22a248918ae30596214c9094abf82621c4415b8a2b152631242ff87c9161251f44dc93aa945728ac62485ff0f9204c438882b716121e644cc947d00460efca39882b013a14c42b689b9202d28ae62485ff0f9204c438882b716122664011838f072e0e4c4158291152628ac5714711989217fc3e489990262008c55f8c4d0e220e3c622839710560a446148b47145702747d682dd00560d6403881d88e2331242ff87c9189a2afc3cc8999026251f47dc80230e222d1c1df94731056027429884ab148a22da388c5ff0f2e1e644cc871118520e9c5158c15068650ca515c13128fa31242ff87c9189a28ac7dc4711826251f455f8fb90f7e31b22ffc999026251f47dc87bf189221cc0118711056e17fc5a386951f7a31341e98c29209b05641c88c5e9f7b266462488730d2a18940988711056e17fc5a38699091a51f47dc8023072e15c48ad90f1224e0cdc6148c15074e09f42ae49fd8376317a2ffc131077e1c4415b8c49133221cc011869513fa30a40b385fe93fb04c4a3e8711056e31247538c4d133215b44398699077e12347dc8c45053a22dc6218f4d06663ef2388cc490e222b8c4fe904d1d4e2c22826c13128fa0efc7dc8999053a2bf47d1d4f70a02147a4fec71115c631244cc88730d321234098947d03d23ee43df8a9302b20e444fe8b09197315c450cd15b19722324136880128ce0a2a4fed479078227a44fe80950aa60702388cc49133221cc34c848d00460e9c3888a9314320f4c4f44a19826251f41d3899900462c247d1857121e20ccc4dc89a59222083c50f821b16711c461d38c49133221cc01181670d2a17fe312861f0bfd0f4e31283d3075e11a44fe827d07b91bd602f93ea8263330c37a8fb918622bac05389991892008c3de84ab02622d947538cc90ada4134a3943eb80be0762098c6f51f722bac2558b6b0f7a079c61880a7189226642b7809900f2017c09883eb193a449c99e8cc9071e27a430386250c3e1c443608f9487d705dc4cc8c4915d6418c93286f51f721ef461880a700f2017c1d3882b223a0f541ac83eb04c10f561a189108263266437a8fb915d6312401186e90dda1bbc4d28c7502620f541a193f904d628649e186250d9e32748938cc8a0c751e41488cc9074e40e681c8668a09b02541ef805f2083) (ReplayFast.packedGroup 6 0x481c4698867209630d46968b9d13c2275456187bd240e234c4338c351a5a2e741a6805f096208dc91480bb03b20f4c9f58b4918ba18948b0913f03a630ac0aa874e93c3315c62d8ac3186a34b45ce87bd046e0d344ea8a1b1692042c1e983bf152927561a6823713aa2d241cb83d318b927561c78ea720612746303824093931b8c36a84f68ed71ed488b4743966e2fcc5e88b7517f10a3e3a1876b051d0dd60ac8374938f09944e3826a873b12ec8298d2681cf0e7407349c5873a27224e1c39d1da512861ce84a0932f0e74796408f873a023a4b5c39d12d50f761ce83dc91330e7444c477d873a1df2373c39d0dcd26561ce8fd08bf70e742fd4523873a148a4c9c39d138504d61ce813487030e741c04973873a3c7a4b8c39d148d25961ce8fb092c70e745f74771873a1dc24b0c39d17810d3e1ce834e92bf0e7476b4197873a065a4adc39d1f49255e1ce89d48f570e743d54955873a3aea4a9c39d147d253e1ce8ee492970e7471440e5873a03924a1c39d1b591c761ce871c831f0e740c7463f873a18fa320c39d0c8116761ce859c8edb0e743b6491b873a284a48ac39d13e523f61ce89c491b70e745144897873a28ea44ac39d13a1217e1ce89708f5f0e744b94783873a2782356c39d0d591b3e1ce86ce840b0e741024765873a2592392c39d12bd1c6e1ce895a8e330e7444b40fd873a03f2385c39d12ad1bae1ce89548dbf0e744a946b7873a253a33ec39d1db519de1ce894a871b0e741c6462d873a1ada307c39d1285167e1ce891a8abb0e7438c4559873a1eba0edc39d03b5119616184b52451100e1ce87c90e8a252a031c7cd1fb6018c4b184a7092a32ea031c7cd1fb61a5ca7c862900c6156403180230d2e188c3e68699096e3f6ca7c8629252e100ca0c8b11182614a423244038b3e018c34b87cd1fb615743148bcf0c0e14a45e98403279a225443c842a8b3f008c34b86230f9a1a6425b94f90c524a5c0989419162234ac756455d856601a46fa4559a682186c2948daf08ca2eb463d8c1318ea31dc15984031e0511962328c31186e30ec9b68c3288cb15642328bcf17ae4db45e64465856611922accbd3131611961058eac80c71a5ca7c80230c461f3434c84b715d62bcc7ed8aed157a50642948ad100c62bc21e5c05110fd0ee61ce818909c206542cf41ab9ab635ba074c0e9010a44740748285242e06ac38483b90a521c94394826b127a2e0c2c7902509863c2c1e5841b0cf90f2e2618f0b00ce3c221dcc08501d230720d5c0e9050a021453b89bb0bbe027c1429217001e3fa401d858f127a2e0c0d5827517963d320d5c229022e019c77d40e9873a0a1404281fb03d6027424b810b205e0be435981ab254e35bc0749279178633a2074c28505f207ec04e8085205e09d41ce81eb010a07ec0748671237e02d43758ef281d30e740fd849703d603a407289c11da618b40278a7281d30e740e780e904c6253a0d5c39d0d6607ec24b81eb0dbe2c7c392871b0e52157434a82051e3e130c32281690cbe06344e2894f1fba03a4131410d9c122fb45f4810d15523c2c0f381ab177a15b43c195148357183c7048aa903ce3c2c0868bed1902119404a82af17d6382446388cf0e762aa40f38f0b17d2164c1dc83cb035631a433b92330dde34fc5d741ab8aa615640d58be487971cec1e58be90e16245446d8b9b0cae130c6be8bdf06823a2a307cf0b155204345f58be917da382464085930c1e2c2c8ad88c7119223f43c18bbd07961cec1ca92270eca1c2c6f34783932e264c8c683a112c22e6a086cbcd17d62fa45f68e091552545c3078783012a4afc5de829d07262f8486d810d0aa615642058be48f072fa45f68bcd1c122aa4a8b860f1e1612144ca87831bda3f1c19983ea8f0715b45f644659c122fb45f4864f0ada2aa4232905a8c0315c40f1915b2066363a111c1d50f0506361ce896b0505046608c8b8b003d0426300822282030e740808109031a217a730cded17da15b45f34e43a79e3f024aec39d12b9131e1ce813f098d04e61ce8139183938de00880211aed37de24b89c09b8f00446e34ddd84ea0a221d6c3ad070935764648801118e21346ae8d8e9bb31b8c23d4dcd89863cc24e0c39d03d627026e3c0211bb936ce083911c9aef37dc3424437a69208543d38261055a0fec21b4d698c1a29526afc3bf1f451b5e1d38291105609f423d86d705be509488e83008e83486463143d586b23fa453b8ad52432448c29882ed10550f4e3e48c630e820f044f494790f42308c41583d3000e4a0ca958c1d05f2098419282e2841f0f541078b3898c70e743e48c630d2935769269150843b0d6c1d3821c886b0e7430f80230f92246c21a43c788e20f1a6a9c4bb1a4f2efc2454ce9928622ea656c39d029a253a655c8a3073a39e45e08da698a73efc74749a3839e11d44d14a0f8cca478462947358d22130a368c11700cd14962928734843b39dc37d8a1f26f650cc10e86df0da2283a646c07102a5168e04c856f08ca168a02ac66500aa4d1a39fc6130e7d31ae0a893f4922b0f3c646438584ea0e140e7891482df01c4039816e988b085c1534c41905630741484bbfa792130a39ac5131f8a00a44eb8735256d1e962ed893488ef01c4039802a8053140425d8477005214b439487250d2a130a014c5011f8a144c25d84770a32)))) (q (q (ReplayFast.packedGroup 6 0x13746d887e112ad0d5e0a2803b0106027c2ca8593078a340c261858106ad103600389948107020404188fc87a308bc478824084970f441258d5887a3051406a85990b2e359416880391fe225d440981770faa21ac44e80fd192a30742d78d4b008e104a168c5db1b7d092e168812b114e227c40e883f0b32165c0a381491a96361c6b28047049600cc20985ab04050b46168802c86cf00b46ac82d185de35fa164c5150ab107fe31f8446828b35540a28a3e82fb13b4a9141459b7e009c6aa817d148e35940a281ff1a9611b4164847328990b26013846d0e9200b416485df0d22157433b863083ff164c6bc824701762ac20a2cd551aca05140be8a47004e00b411794a710261f541688d4b03fe36dc2ef861f0d1e1a4436f908f05150b460138fc51b2e29cc6b5825d059336dc013802d0c0e140425d8bbf08ea486461f88fc83ff009c2138fc51b2d05f62618026828b355451f81ff005a14042c9802d028a35646aa8b7902fa0b446c841ff828a16542c98d0302d232420a2c0271aaa07fc036814483ff28fc6aa41459b2e07fc43a881d028a36fa0ffc03713e505160ff8d4b028a361c6b285db13c235e20ffcd79296a3592095c6ab01b6325206ec53d11f901b6014802c806f16642cb840c805b009c01b8dc500da0b240168d551b7e36c427884eb1ab236a46b280dd1026416206ec7d501ba11446ce40dd81c607fc4ea80dd1b2e29cc6b5402d80da00dc6e285950b2635546df8db10eb611446ce802d102623042bd817703fe0d9c6ac402d806e35546e28dbf00da36c42288d9d0eb616542c9812b0af605dc0ff8d59005a0f44480412b9b8a36fc16488c3103a04aa016cdc5113a54bc6d487d5004e36fc0368db108a236741648d59005a27546cb402d8b32165c023802c8593008c03680371b8a16542c98d551b7e36c46a5875b059211446ce952d02ee110c2bd8d5907a2230a221c5950b2605dc0c481950af6183c460886b113a03f4a9780cb1b510b266a5806d1b6237142789528825741646b240fd810e0214514406d9b8a36fc03680fd034636443ae8e771c7a35642cc85950b2e164c6bc809b013a0b2468d8d351a5e15fc0958d2312ae13bc3f084dd1b510b262ca85930b02001c1de8b1919c21dcc1618d3081fb009c0368e3d1ab237146df85d90b2a0b2401d8d4b1aca110c2c787550ef6204c40b889d11d21e1c6d480e71b3a18e407e477b9b8a26a41238d78888701b471e8d591b8a35942ca84f90ef636a2164c06d1c7a35646e28595059213e46d48787114e0f4640e836791ea3592164c02700da37146df85d90b1e1d5404f8087010a36746ba88e120ae21ac47380fda586194a03fc443132d01b66aa8037804e37146b28dbf00da03f46ce80371b5211746d880950f3e0a2a01bc03700fe54ba07ec4551b7d01b62748dc51b7e28fc25d806d1b5213bc6ac8a47097611d41e8891480db16542c98a470a6e0b243cf84750b0a161c03693ff1aea03f465a819b06ce3642539c5990b2e4e1251fca3f1b61291e22a8d9c947f11746df4a3b8a2611c468a4a299aea415c6ce4a139b6e109c6a549f3828e352a4f0c24522ed275628983c6915b22b45eb82b31875269623a88fc811f091c101408b8116023a193d5091ab639dc6b785df1d620f72190c3270642045a322c3bf048208bc0f582910512027435b816722962f0ca84864512b910960238424930b051c4db466d82d207ac33693d70cfb107c23f867c92bf00247cc4727a04216fc810872712bd19062db85c70c8219324bac039207923ce0f294d286c3008c1f7827706c1235e01d81910d6d21a6922828a8dbb008c039807113810dbe011847900a227021b0c49703b508761b7821d06c60d845648c350666310c561898518ad0876621836f158608dc10e8b9d00d2315c25881e70dba30d45648de9229e48a419a88cd18323f0c0928daf0df62a2406280c91856521c04a80a107260764a6a88fd18ba186c75b8cb3187d1b766e0836e843b087460c8c4306de2b0c36e8c590f9a18a462b852918aa4db44768c4e8dbb315c1b78dc1158630d423286dd163e2d24a8b871118b908761b78ac318ae370461a886918b2087423286dd98560dbc6e08c350726521c62e86dd29ed21a61b78c571b8230d43e28ac3188612c4294920718aa231c91588910caa199462780a921c91a1e439869887ab0f04a0c8a59053e2a221dac5711ab90dbe561836f189e310c24d8c5b046e315c3de81e70b52234c43383b5209630d46968b9d0d0e21cc4348c5d06b2235c5a494f702160efc1ea86251375235e1ac8ac3046e2dd48b08337185630641d389a490d3310c62b8ac3046e1d0463186070b9e1ba44ba8a548d0f30d4561849b0f7a079c2d488cd1f8602a44c2888f217a0cdc02f8c1912f202645a443b598b6310c62b8ac303ce1ef41b78c4f18b20ed446b868717391cfe0f2873e86df310c62d8ac318ae1ef42589207119621e41b783b50d0e2e740348eca8d0f0d7c6f043b598b2183456187bd240e234c43388cd11e6232c48484b116ce30d491494e70d0e34b41da838f0d821d745ce8c1918ba166c54494f7290d0dbe62b8c431586316c3de920711a6219c4658909096208dc332904b186a34b45ce89d518320cdc1b78491297621a430386c10e8253dc54b49d598ae310c5618c5b0f7a) (ReplayFast.packedGroup 6 0x1146990872914a605443cc87a712b60f0417c44438d52216221ed3d706b2045c0748c1a886b1ca43328873254e26546d3902d130d107e3ba85010e520c9c01183d2881f1ca42078b870d6a1df2209cd83136110367c682bd18fd04be09784ba87ef380c707817f1b950c6e18d832504c108a64a0822887df1b74339439b8736489472d43c7814e23ca1dec023096d08de149823709910dbe06a897480f7422c84489dd0db9000e001807a86af000c822434f80062d4218fc0030ff90b26001923284cb000c40541c38006070a128c0030fb9093600188088443000c49141d7800623720cfc00311a9052e73e80391c9504ce0a4831e81031bbc0f292ac801b008c0bb83c5000e00340408fe904c609ac0278ea70db20a4441584c31b0204cc01580cd025b3a544ba8e5a810307ac1ab8007078a0ef4148809d01023b341b78a4100ce465c342408180460f14148809d001a20ac24b81eb12ae067c0c8812c801b020411087690ede160c2c08357000e0f1401183bd052220ac04e819f0322052c006824d0b6a1704326806703ae234424b82e90e023e4a126c221078a0a440c8819f013a0a2441580810046125c4ab824d04f209441f7424d84420ef40068357000e02043b7902500cd00361e28289010208843b4876f0aa60ccc1ab80070d820ef4164824d001a1314520855918ca3e7c3748d6728b2243c46785a1216a2b62006c71d0019093616483c51056008c148809d044206440cc800702960994307802b051216fc12682828593001c0a5826504420f14148819f013a0a2404087690ede160c2c0802304f20d3c2da85c10cde167417494cf05910d3e1108081078a0a2413c882b00460a4404e81910332183c015819f138a0754128cbfb1bb1052e11083c5052206640c8809d051220ac04087690ede0d5c0038b7100ae052c15189c904a1052e114814b13260d3c262436f878a0a4404e8289000e1b641ab836f1d9a290401181eb020e125c4ee81a9138205a4021804f00b64b1c245934309863e9c4f88e1d1fc2382a1b7c09b1c5e2362110c007078a3b34520835701020ef436a86e305ea27741108dff0e7908861e28291013a020417a908913ba0a2437186d5000e3b34520835700460ef428f89c100ce09e41104357878a0d5c1444367809e3f541134357800e0f144f487df258e130c4c34081a9ee0202168c7790b360b4218fc14704d50c660f581a7261a073c36e908c85a310d43b942c989ee26f46bb425185461e0a040d2c5013a02041e180070ee502061de83c3010209440858301203e06440cc83330b060a24003938f05a2412404d859b25ea1af42a980230eaa05dc24b89571a72090416480671c850b261208f0b00460a4c13c91bf08f612fc2f18605059200941bf8ec1285a3af42798f1485a3171c6a182e106c249e2164ce7f1c9a23fc786425182160f0c181412d8d6e260a040c3c3004604b41288345060602041e1819f09c2133402985bc84a300ec4bc412d804604b404e8125138104b61e1800f003204b44ab84cd068a0c0c08385bc849b0b749ff424b88f2076a0ffca3d094618520bec17d1a162de42bb8cf682fb385c5478cfc82570c6458840fd8cbe4d944ab858a80db255c932402d8bbe1b7c23d40278d223f8c2388019037a14640ff4003805a03f42ef80030bee1ca4013862b00da1a443478dbf1b62008c36f847b08a2367431f8519078d000e0018d9681fb000c6cb802702fa03f402f802d0b2e01b46db8d651b0e36c4127812b1b5213ec2898b55047a138c1338d6b239635fc1838bb2825736dc07e8d65049e175c0fd8db701fa35949378813113a04ac1b341fb81aa13b4921417d81fa00b439680271b6e359403682f51b6235640fd8da902fa546c45341fb80da00b435884fb0a262d5451d84df003603ac8748a77083d03f60018d4b1b2e359407e814702a2221c6ac8d87103a0ff46db414581060166011803b00b103f60138145004600ec07e8059892e30741b784ba806f016400d803f031206543d540038496367401380031b7e00b40fd84fb132a1ca42ef803708a236c201bc02d09f61ac40a283f709761da43b7852d1cee0942001cdbf006e284c1258db71b3a174c0018a731ad605446c3824d1ac9000e43a886f103a220c001424d849a051404180230076013c0a3802b1ab2033491281772505092e0fd8037004e092c509802d09f60514998840d25061cd43b8424b9b7e0514013808703f600b427d952d0f2a10340bb85990b2e36dc2e983d11af2092c6b586931aea269434e424b828a008c01d804f028e00ac6ac8d65040b03344ba41fb849636a201bc24b006e36a2001c5990b2a18e421e80031aca0b447f84037804e0d5c6a5803710de220c6df87d511be00b427d86b10b2e164c6bc92731b6e177c4ca82051b3a114482b8db11aea12ec3b4876f03f633fc128c50d059108160a28541005a13ec01383571a9600dc4378883028a039c3ea88df1b7e35e49398db7132a03f41028ed5291204c2102c02d004e0514998820506ae352c01b87d511be36fc9398db70bbe09442fc86910c5509460168027028a4cc410283571a9600dc43a87e909f61ac42ac87711282145407187071ab20c7c6c3825111c90d5e0138357028a00ec041809f004600b427d85950b2e164c67b8d0b19fe12ec68185730a2e)) (q (ReplayFast.packedGroup 6 0x1e143c88fe70a5e4bf207ece7d00021a3c3488171011618a407e8fc50a0213e428184e9045e375c7208e971d3e3a4406a804701fe389405d81f3030a229a0f9c7630a5e3a820c2c0310fd201aa07fc5031c8213e474b8dd70062140474f8431091a13a42a98095010e117c3a488890ab222e429387fb1bae00c4218852f23ba1c9c828831b1d0903f6000868f0d2205c4280904909f2140c274808b0c4a187c01186750842390474b8e9f1d3a3a4c35080d50c7203f428484d3114223a432995130eaa3a3414281a30c9214fa07ece4101aa1a841fc8dd700623a4c25d80571d22122c4c1825b1cde07cc2f880ff101a10e4452878680af015c25d406d8a32156463180fc80af4d9423c806d247900060008e9d1d2a3c64111800102e2187c02b93650c521a1c3e481f4800305c4281808b0002010e01993c68003187c02b93650c52088c34387c902e2140482484f90a0613a4045822f0406204c40d889d0fce07dc0008f771f1639947bf80c101aa010c28484d10a5e113466e81851ed9010e91e804300d50006314808b02e213a428184f90a02088c343822f209207dc30f805726ca1f240008e5b1cba398c35080c10406204c44e844d1cb209bc284923d008629ea137c4cf0a5e116c0c28e22800308bc101881b0ff220643fb8f6f018200020fbcdcb1c1a20b470a41f59d6606142bf926503e90616043858b088a11fc4ab40578c52088c43981710a06022c1be808b06f62c5c11186290d0e1f240b885012092140c117867515f613cc10188131f92015c1498839030a096c75f92d11ead061694b8f3707b627fc4c1818521ae068c4f7418593060fea02bc22301160dec58b822f02e2140482485030c521a1c57d84f3040620644098f751eee13e45d581f10f62189430f867503ee53ec2038edd0c762ab479b895103ba07ac3ab863b15f6140c28084f909d2008c15c82cb0dae13cc2a9828b012a015c624884b105210ec19e833f0e1a1b0c408841f27ba061415b829715322b940cf87ff1b310616628826f169a10140c287f71f1d107e463819f0bda3e3c3fb8e66880f18a431294fb04461a1c3e4929702e2140c045861f0d3a254484681eb16a507de04581f686f7088c31486870fa205c42809049011608bc09891e115f60dec31482230d0e1f4409887c9252e05c4280850301161894a7d94f7143a0fee84690d70d3a2d4a1bdce0b1d2a3b247f0422382e2140c045822306f619941beca5109110dee57d8ef6844705c40458527220a07de1ac811683270274020418b804622ba0b8c08b0c4a18a430f822f031612ec0c987c90d0e05c46d34193897626cc57d852d004619d42c7858525722254111853709b637bc8158e0b1d2a11ec0d180330c6e3d247ba8f770eba2ab20c5c37d0c5214b4312861f004619941bd8691031615642ce8519032607dc006858486fb189430f80230cbe173c2c2437b8cca14b44d992971fb6101c3e4858f0b0a19b42898537268d0bde3b889530e4a263428a8544816f008c963865f016d09fe13f82f70176117478742f7935220644758e3f05a31d6c49685b1155909fe4d4881b0ff2204c44e87910f0e15947f341f58a4e48f205bcb1d26262e242b785791645022e0458625031a02dc14592971366097430f902b08b21e7c6e7908f06f61afa05bc07300e2008c041802b028e063412f92892505024e025818e81171a3c348818d04ba097c312861f0046051c0a6808b0a4e4e04a7b830323263e541d3862d0e32258c927847b004207d405b82d11346161494188d881171a3c348818d04ba097c31286290c3e14b40a3807100e6008c1819193074e18b423d82f707f600ac045808304fe024a17bc0230e32493c32080210a0e118c14542d188ea02da0c5c52d0a2a1bac36785390ab105c634386992862261a080d4b31899037e2bc8aac815f11440578da311b102be22880df0c5202bc28284590d5a0bdc82a40df8c5202bc31294fb0cca008c080841f1f9d02be31480df286e008c31480af0316073c0b9816902e2187c3128665026e0b4459a843f0f52016c59c42d18916144c2a4418b839e05a433285031f9e14f429682d120ba1db2057c0230c3e189432f8665028618a448a885f115602bc05a84e1045a14b438285590f923f3c32f854d09b619aa06fc451028618a431294fb0c3e008c06f891510be22ac05780b509c208b429690831a3219f446c40df88a2050c09b86290c4a53ec12e80df05220a2c1be818b12d605d2228c143026e1c2c6d94193897607dc2c3418d83260544228818d0a021414148882b00f63072228c45101060efc60e44518326063428084358e520db6145861f0bbe228c22c88d910e61a4436f908e8327064c1df8dd50e524c840c6850108da542422c90132581064e39485df031a4c842828d5b02a21d9c7df82f905c605340c981ab80760a420c9cdb50d6d063699081510e52177c0c68147123a356c7df81ab0cc617d43b3819712922b3a0c6c61f2642054401187290bbe14b40c6812700e6294c1b69069086a256c6f7879927ae26ec9978d3703262e7c4a1436d831a054420f87a7097d06360c69055097e0bb4228418da6421ca4529814d0a5a049c0a885df20d237bc953845127ae26ec1b683a7077e063414584c58106307225fc61f00461ca42ef87c90d9e1b9c3588ff927ad) (q (ReplayFast.packedGroup 6 0x4414a85851b049502be3e687330d29015e02c803f807e0cba01bc0230dee015c01b926481171c6418040598a56022c010801b25060164a52922b0f9a006c02b85590046004c3058689001a1a549b286230e6648fc32f811701de25cc6b6408b81161f3401194a500ae15640a280af0002187431190710e6648f49b281170a4612846b640af8f9a022ca5286948117014402d835d022d01de02d8051025d01ae01184b71769015e3d086f90bf500d6025848a804f311c1e38b02800b156432f894a8003000400288a300ee015c0458005006a000431286290c3e08bc011867510e6236422c8691015e40a482480270f1211740358e251c764574278827f0eb6206448988eb01f9009e000800508b22364013808b1d32383c71a8f5b008e03e2057c005000210d203bc0050002022c31286290c3e008c77f8f831c2638e443988d901761164348806b06da40a2035c28b211e1bac05b400580ae0004045822f012a01ac03b8e9d1f06384c6dd80af20923e2c8ae84f11026206c40c88290ff223ac9218c29000a033c06880c1017e02e42bc817f04a209943668f511112213c142846102ba20cc77140af80ee3a74314806b10e6015c1178023015e03dc1e980de81ef13a427d89b501aa3df2057c05700ee3a7401c80011f0608bc07b82e909d213ec79494b31efa488c409881b113a1fe4057817a81ef000406f82f320a902be2b180f680ef0d6402b80f1000208bc33a80af209201dc79d8e871e82282c3ad803922ba2ab440c85b10fb501de0118001015e40a4045806b00ae03c407d904b00ee3a645118e9f0eb62c5466d898306060adc14290d7043901de07d80af2092022c08b806b0c5221cc02b80f10002189430f822f004619d401c915d103223ac07f807712da08f40808573260610947b882ff0d2203b417b4101800225b4312861f045e19d4556863727f60bfa03bc0570cea08bc0458001015e41248ae881911d603fc40d87f901f6008c814806b012a189430f807724a6001406a817717023de207fc03901fd03ee05790490116045c035862910e6025402b80f10002189430f822f0cea13a428380fb0072457440c88eb00ee03fe70a82d11c1d01de8ae881711d2206442588eb10361fe401c92530a4230a421d8005019e055c05f80b904a21ffc07e864b0af201dc0c340fd955a16c431b86cd27f63caa07dc00101e2141c274904901161894314861f1d32375c9a18e9f08ae00c43ad8e95182a1a44742891b27f618fc28a832514c502be00080af07824152057c06b0c5221cc02b80010116189430f80231bde037c27480af0b5a176c3288e991bae4d0c7438e9708ae00c406a8e950d2200b436f863f01f61fcc3fa889d10aa1e14269852f0ac6155c2848831246e298c7468321031e2e3a057c61f0c5221cc01180fd0d2200b431b86251bde015c000808b0cea02bc74c8dd71d2e00c406a80fb0fe61fd444e88e90ca61d7c2b08e8d02f60bb474240af8c5218946f78057000208bc01c915d015e206c9238f7881fb18943148def00ae000411780fd08ae3a642258f7881fb00047b880af1d29037e31286291bde022c4ca92a71366074c21e40af80ae08bc8ae881b0ff200e431286291bde21cc30f80230cea115c0578f6f0d22265401684e9000a18dc06f40af80ae08bc0fd406b80ae00043128629045e19d477d8e7d1dfe176c03580af1bde07ec77c40af80ae03c40a58eff1cfa000411786750eaa415455682850c763b42035ce7d0bb603c40a58203103223ac1688f0080af01ac02b8e4080ef2ab4a89879280d7015c731808b00ae372c01980011cbe01ac555862910e6189430f822f004619d422b8e5b0d2212ec03b847b005a18b48c940778c6e10fc55687550ebe2b141df8e5480af000402b406b8002392c02bc0af14a50006045822f02e2140c2809049000203f40358e4b1b9600cc101881b0fce015c7578e231f8a02ec95e8e5680af01ac0b8850301fa14047328e6309f2397435084e90116372c019822f20920004101881911d624ac72a88131f92392c33a84bb0d1e1a44312861f0046015c14281a31cae391c86a92650c762be45568e450eaa08b42c5865f11021562035c0fd0072000433a822f02e213a427c850109761a3c82486250c3e008c07f8f8b1efe0354035865d1eda015c31c848b155a268c3aa879c80d705c427c850101fe3dfc06a83f91f1608bc274800101fa19d4314808b0a0600e4824820303e6204c44e81f710361f9c25d81f10d1e1a44312861f00463f1423a8f61008e1f4c03b87490ab201ac0c2852f087e066426a406b807236e403540ff845e05c427484f90a02000407e808b0a0600e4824820303e6204c44e81f710361fe407f81f51f8a3d64023810101f238ca080c0010cea08bc314808b02e213a428184f90a0203f425d80392092080c40d87f91026227407f81f508ea3df40fb868f0d22189430f8023010e1d242ac8185087e01b423d8f390c5a04020fac17109f23df4280800101fa08bc8248203102e23a433a84bb0d1e189430f80231eca18e422a8aad2a2638cc3aa8f4b00ae068c24581cf13cd07ce40d87f91026227401c8f0101fe3be20ccc69f08f50616043822f089218dc2e38aad0eaa162c4ab8199093101b629e871a80af000425d84790c3e1a3c3488625004601b402b40ff8d42) (ReplayFast.packedGroup 6 0x2bcc6718b85095a101a1b1caf31986129467184b306c62f5c5c2840686c71284085836300f6126c006811a894b1294a39449b877e126a252c03700c5126e24d87df19ce042c1ae8af3071e330c2538a3705ce130c9c58ce2893751cc5798cc3094e126c7a444a18a5651cc0d18af31986003435784a71ee2126e01b84c2836722d43f7850f037e06cc0634499814240ec68e44638af24de41cb919488131e04204848a88c3269c963445b8f12383a228d1f121321692226c2ad048104b6824812c889746f446b91e6849b0934469444985e20bcc28343b7876e2a221f7c35907dd11160078e808877109c93944158002283a1f3c12319190f760078c4487ab00045354327839e0c9a15ac5c50569023e019808e8717052c6ed438587b20f9a1c0c02316710d062ef83dc83a318fc0e84329824a0ca2193c1c507010aa633382a88283262c0a042b58b6a10520fcc1f90b85074e7858ef68307060c57d8553091a36040e982b50ace07fa15ac7450cca46d47fe843f00461b4c201869683a712ac2b684a3161107361df83088307128c2558557160102b660481d3167e02b45e48159030630441ca87b718be2ad2056c0ad174e060c60881d3167e2ad443e80a7181a476c825840c815b060c60887b703a62cfc4d5918d04ea2f6c21d8397156a435486b8bf10392075405880ad093e2dd4199838b0996054c02f8a1a8307074c59f8327181a0ea41a083af156a32c415a838517b60f546c4931b02aa07140e68c030ab616cc49488c9119a0ccc4008fc3164a060c02f904687ab0c9c6068ab503a6358c59f4385956a0d041938c0d03a62cfc8c68d62856b0ad466b434183a62cfc1a08bf70ad62f241938c0d03c61e3446488011ac236648638bda86832f241938c0d07aa2f6c6588ab503a62cfc43e856f174e21244638d4111720d041c28c0323ba44942188bf107db326c8df43d583a62cfc0ac8327075230341c884a90ade0fb487880f106660f04642432783a62cfc55a904b17b61f141ea8885064d10ce0ad8c5e864f412c5ed81d3167e1f1455a89ab0a66290419383d5a09a2f22193c3c108d21d1c1938c22876f1c0c1ea43858e8a15f41db4111822221420e9cab5187a2f6c219800d1822074c5d383851125074e61e8bdb03d210cc0e98c0d001a304421ec6590d4d10ce0e98c3d19ad088e2b6946c83a710cc0068c1103a64eec55a8bdb03ce0abc46388cd109a3f0c21e840d0cce0e140f589ab077e042c0ec805f13be04ec1118bc90e761a348a289d913ed088e1d6822323cd0e164d5838f19d60e1489b82dd016234f44f6443d956a079c219800d18220abc4668fc327762f6c0e989ab112633ac0f581d90216017c52e91e6886712ac55a41d3a7762ad40068c1109560ccc5ed81d3120a0e3c675840d070a09d4333828705ba02745c8438b87162cfc5f58ab5016a2fc424d80a11ac210cc6018ab51ae62f248b08c08871702d4604800d27762fac55a8bf109362fdc33384bb0d2e4a5c156838b2a063a248158ceb03463d2221dcc11167e30345ed914315690436006810c87e7327c6b98cd2853f0f04a3a943507e61c0c14f443995ae23f221ac64f0ed510960008a4084cf029c0dacd291dda181c4639037036a099a150c6590fd61fbc81b88f70542468c345441f89823e9c77b440789863bda202ce7327e90fee5528bbb05862f1a1fcd3c3074e3c6a00ac00104d50046007801500222ce21e9c73301b10f1e323902a86fb09d4098437b80463efc23684c6800b008c3e6861d0c46051c394871f0e66001434780d112ba197c17f82cd92e60a2a002c71f000214a423686230c3a1f3401180050d32198453840058cca001402a402f859a375c0178e2486db342c8398cc886d7301c5ec8ecf202d06162468d81268e2bea088c8cf241d04160118111099604140c243478f36520219ccd5d0cd10cbe89e85fd09110c860c68f06863b177c0cc403580a200d218dcb071a1a0b0c66342f7957e01f45b641c7aa32100452d417185ee0c742fc8411039a071c12e812512e20004090831b026e1cbc8c981710ce213047d38f3686370c742fc8411024a048409b80010d6a400217bc5f901fd08de11b82aa85a300e49ae42ad8b7e16dc0cc427fa0a623f2137c26d0bd509a63f6867684cb4c3483e42518cee0662125c72f0e3e0012111c03b117507ee5838b0916062bac2528a9283ef08a412041158106027a083c107022a0ab2057cdab015e3012075c0eb27e107d68438c0b0ae62fca0f9cfd31ddd074e6088c09116e2f6a0e5c9fb0559055e417833902ad066631880010c5506568f08ccc831344141304187889223620c2c96b172105fe5588a8b156e2a941da866882e318b483082e282bb0a148e24157956a2bdc19a8adc825f17dc07f41019b8e3b5207fc9db0002247207ec1cf1dd103ee301805b0f0503e61df94731056027429840f78f8a33b2077c7690ede156206fc0010d2d03462e5895c819f3bfc7e68ef4818322b44d68ab0817f091491140b98ce212bca4f8268816f072c5b540af8ada2ffa01bc5ff006d024e932804d012500de1ae802314da00dc25d405989161e041b54037806e1a3c52486230d121f34011895d0e3e197c0028d510916073c0e4889912aa045a02bc21f068d00de3e680591c0200dc02b819503121ebc3d180af022e))))) (q (q (q (ReplayFast.packedGroup 6 0x7ac0068c0f02d2035c78582af119a3f0c0d280950f6e056c5fa85690046439c5d2931b212a02745e384970726076c878849901620ccc02f889a81af02f41df8b3c817b2acc0bb80bd01ae2f1c0ac8c0707523c1460790c71d9e317a06bc0d717fa02f405686ed02b62fd455981df035e303c603919925b2300419981a2835f301c863815b17ea02f42b583b7035e4dc47af40bd81ae2ff40ad8bf5180e15ac26180bd0d76366c5ec8bb7216a232c45880f5180235cc03381d2817b2f1c0ac84c302b62fd4603856b02ee2acc7828c0f218e2f6476787c52162070405e83c11e91035e06b8c0f218e2f640ad8bf5180e15ac55981df02ee42d446988670a5207b49b88385035e0daa0f6c0d7181e301c8638bd90f8a05dc55983b7178e3b3c63641afa1d6019a06bcc070cd2234c43380d706660d549bc8bd881af301c55981df1e0a2f1c0ad8bf527862edc29480ad26ce035c9b841a381ae056c5fa856b17b20e5c0d7909082b707b4199835303de301c0ad8c0f03462acc7828bc7073e0fa20f6c353180e056c60781a30cd2232c48488450a5602b45598f0502262f1c29381ed073e2ff45db8d7b23fe46ea1a9c1a302b6303c5ec8397180e15c42958ab30cd24eac848937100ce449c5e383a704ea29620d1cb3d03d6042ca45852b02b6008c1df83091e1602bc1a9833326e2068c2938be90c66130c0dc804c86a7522c5ec815b181e301c01190f1120a0e4c0338bc7075a44dc8f382dd016234f20d7cd7300cd056e60383bb17b21f14559815b071e0f141d784071679056e60383bb17b21f140ad8353156606bc3a28747001a3004767843316790eee1dd8d8b06a5056e60383530db6160c59e857d1802056c8368b3d15662f643e28c5f071e3b3c3a389e2880f31b45e343539566301c5f483a9240e23347e18f0b039a431c5ec800d167a02641a990e71d9e43ac5d243f3801a2cf21a9c7c503c20f645598f0b21e6169c03388c921d620041a98bc684cf348419d8bf280f301e43d642518aa602e61c790f280f3099c3c58a1500460ccc0388c8300f20f041e68c8f0172094471b8fef0d82272405a841f0586336463c86ef1ad109463c5802300f20f346478a15190612c402f81e7043a305c053865901921a947e18cd9119a132205cc78b00f2320c199879b0f4651a412887a30f36008c1e68eb5017219c4260804c879b0004299874080f328543c58c83096201cc038805f004603dc1e680790cce38dc24b838107e60efc1f7851f0aa612621f9c0791926285464184b116b2456c50a81e720c20ed464f8423195d01e63c583cd000203dc50a805f0666087456a80a714ee53dc03c8b58879b324c50a81e7191e0f3410e8c1708790f366478a15190612c41e682c3080d0f363c580f71926285464184b100e2008c1998cd918f20fcc377860d079a2dac52a88c70d82067ca7b86550cae2d6471b8ccb0ae23fbc8d2838f0825099e3c58a1500460ccc0ec84bf16b2323c2658c930ae2099c8308b610825099e1998266899728543c584bf191e0ccc2658267843a305c13344cb878212fc1998a1d04d643ac4e486b51f35132650a920d190512fe00093ea85430a848734423866e31ca1f9c7390e760fca209c1df20b6436c66d83b5193d0e6e1cd8a4a809b013493e439b88262d3a0cacabb185e0adc573404d8046381c25f943b032a00ec04183d11c02027c6c98177077e108c1ed804d0056026c06684a3200a0e6a026c4bf032a381c01d8083013e012c0268957009e0f4413188fd12de07cc139419585160a441d3819513dd131e22c8bb9205512fe0a88e06896f000489e841489530bc409a8290825b0524096828904ea12cc3998001097646fc64b94fa825b12cc000812d237e3a2c0a48dea825b400c8ac84b30e6600040968d2529f504b67ec80b1039e371c94b84b30756008c76a8afb095205dc4f68d3d0216033409644a996a6153c25444b38756177c3338733004600041568d5b29f6371c8df8fd905ea073c3be8def13ba12ec2a58afb09532b147b843ab8e5600040c582ad0f92003425d9479075620ac14484a9223a49e42ef8301254a46fa254c29105120ab412894fb0e8e46fc93c44a5850a0c0a0c1d091030648a2235c5d708d512862bc883485ab46ec45e80db05a9126e8f58d9e83eb026421a41cd88ca00340fa8465039a02ba232ca830782119424d85530aea238c5f9449b967611962a98aff150e14ac3a284650f923ff43708251204911962b78b330ade2cf42a98aff150e2a2c29580ad0e8a241c31984c308ca1b0434194e688cb1dfc3bb8ffd071e1f2c59e8465166111363db89fd23b50bb619981a382161d42094c3451221026e04d8bd7089a04a41ac807128e6042c01182ed034634f407682f885db026c2508bd68253126c04d8bd7089a008ca39803b00e2129428f82ed0252020c01544a5894a126c04d8bd706b251cc00680e910d1129624d809b17ae1404250c3bf0a3d126e04d94f717ad113604d8bd7004641021b1c34509e9026e579809b094e330a04dc49b045e026c77b80c10cce51cc04e8af319863bcc0348e0a813751cc04e822f06c6339457981eb19862efc25d861300d2026c35b807511e200d42268fb681370d8c672800d183e008ca39809b013a125c08581eb02a60ccc7ea8c7d268a243c42d842e8937) (ReplayFast.packedGroup 6 0x3ddc3ae839906ca45aca31927912ba0ab2024cef71ee6382c7ab8683108e3a5201ccf571d2a054c11780391ee601343e38e0b0092051c72d40499ee63bdc34187f08073054c1178e9505263d5c15380391e6e096c12f8ebf1c16011451340399d2a054c216833123c23d5c77b83330072382c1308319042a204c00388291eee021c02480111cb6260c4168f6f09ca0a4c76e82ab120650c47b14049800e008c59c8048810f0a4c13b8087033901267bb8e951cb620b47b78023005603b48c940399d2a0a9c1178293004600ec12e8ebf1b8e17c402484970b2202fc01c813f1cb5067676e89031ec5002e1428edd0c76240c1388f630016067472d882d248648947b784e909e205dc2c68f7082a70cc40a9803b03de199c77941ef9d2a054c77b83391e6e091405880830d05054e74a8ef706723cdc122833123c20a4c7ab8e0b0066011c3e38f731eea176c70f82031fc2260c4098fc914f64b4475f85f90822054c0f78385016218cc16185291ba50e1677b8245052619d486b8839050a0f6c7a443418292396a19cc1511c163dd47ab8ef71d2a176c04788150fb210ec7b98293048e204c7e492d11d7e0cc4a5b8667136604b414282e527ee21c2198d1e10b110c7e34180b08633023c153c5db1ee9032e10b9070817f46fc14980231d2a3afc1178ef71e6e09849a08f5725a220947e48841102602fc72d8011054e032c79089311edd0a3624a919083bb0564198419b83c60ce20cac195184e34cc0ca8ca282ff042c18c41719c563bac7b38dfd063e045c0b8800103163ebca508fb50d1e12ec0bf853b0c864b1c2c5896103360a320bfd4a11f5e12ec7da895d055a2584743829103ba066c123817f07423fca18fc4c329410bd65bd8a9305862d9213dc2dd0e8e09ec23b42a781c207f44b582a685a326e404c82a1928a2d9214dc0431fe10a56323829a84e71f0c05382a084d3176c58941c185a239020c6cb3105662a420c2c0671ded05d648a810302e903fe6848cc7195242c45be40078e52001c17983410bbe020c83d400781fe17e439485df000e0bd44c2834101fb020c1304007800e03fc2f985c50e520ab42e0877d0bf217d409785df0d8206142618691097600040c6834101fa46fc19983ab05d237bc53b8291051220ac2748461081226bc05081c903aa2b140e091710f52333c0568ff30926397c9a189b5183e079c228831f1765061607f85f30b8a1ca415685c10efa17e40c280830c663604139828904c20ba414a418581fe17cc2e28729055a17043be812f0bbe0d0425983ab1bde0a24230818504e5001e07f85f30b8a1ca415685c10efa04bc003810b001a42240d68a770612147c39890210c6609a40c2869104e5001e07f85f30b8a1ca415685c10efa2774282800714ed0d0607f85f906810da68bd859e81cf13f407341998bf2087c0cc4361878e0a2a10fc3c1053e16e42db87790b36087c12d8291051220ac93c8f9b23ae0d8210fc21f06d20bea10fc59b053e16e42db92a51f360a44144882b24f2087c1b0c361021e13d214fd0eb053e0e94234813103a7130c0e9429f88d2130c116c18b070a096c116829f042a43ac2578279139616e41d4429f845a0e141e0825b24ce0ec41488289055a0fe493c422d870a096c1cf822d07820ec41488289055a0a7c93c422d873e0e1412e825b0bf208b402983c128422c5c117904903161d541d8877913fe0a4414482ad091249e410083651032215c1cc8fa707b63cda1cfc18b070a096c10a90eb073e1ad41d4c3c11f350e7e388838583164ce44908633000e2794a3483c10e8e1d1418182fb01c20e14886810f0a150e1600c805302ea24521b5c9370009065e53f8e0a8317065c0c54341831a045a15cc6ef0e7d065e1cf82b901a20ab434780230f9200041a08197005a100c729828c85730dac000868f001a1f241c281171f7e0f043bf859b16be1d8448b871905710e7e1b5800d0002499443f8117070b0f041d5436ba8f217e407f8001001a1a3c932822b221a4c6488e8361878237aa068c68f004603421a9c3bf00f50c363db856d06190cc604c846284ab00ec0498074840b05444e341ed843246fa0e9cd811ded07065028973066106be12a8b5a834b042c0f583e7100e01cc31e41a381a229020c4c02d0e460c720add0a720de1f3437f83bd129902260448091091504a60268130822b09d48ac90d527b5035e0e7916c817b0004041408588fa0622041c0bd010a020ca458dd4810700ec12f80831b25021605e803b010a177c08a825f01ae380425241158986360477b80850b6e174405e803b298e019c8f08e01205a396c1398e951baa05dc43481eb032208141b04085810a02f401d80d785120efc08a4085817a130c6c08023010a0a1460e817702520ab43198e010332461c11785f702b611dc74a8e5b019a103c06b415b8d3609ca094c0bd1c020a1451b40d7a086489205ec4c3017a0974815828b13de02443238ea4817b41fc261902b0c5e11b422391e1133e369a058c15b17ea02f459e8c07016230042aa8ab303ce042c06b8bd90346303c0d280ad0b4a0a7436488cb178e24242488129176d069605e8b3d163e2f1c0588c011566301c0f3815b17ea3c2c492852917f9068e05e83f281af02f4a458b3c816302f459e80b129162f62058cab3017a2cf460381e70216)) (q (ReplayFast.packedGroup 6 0xf6413b8023090a418457183590082054c015801328f22c22020c073008103961ac83bf0349004e1ac843707b2008c136827922a2213442e93791372004c0b5925f04320a8c500814d01c905ae310867b05c22802009c35927d6189c0094153803601c46bb893f07b904fe0f48b02825f14a468040f187b20c6c00880f1090a2d1c011812f027e038c0f282c32676042c17a839102b251c443288050132060209fc3d915a626e409f810b152504fe0118b4707b21214008812f15c60c6c377945503c20e44a38885d027e040c6bb413f8caa0b243408b08825f09d41d3816b07ba0a02094c3c106b20bec17c874d139104561ec831b05862d1c2428101190e1bbc99d81e5056e0af416590eb07820d640718159072251c4430885d06262114426811d06220dc4413826d095e3cba080c34d086d03b61d38ddd168d038e64e82c3194d0386041826280430d640008c3d0262199c5208c3d02620084066c66700020e9c08a4021804230f409886670002008c06f84bb016a46fc10b8e37077e09ac0d58df68043037c0008c3d02624e84333848d004238dc0668179157e036c7898cb90541036e64e8ca9066e31c2066c26304d6013c1c08023045e394436c8477019a13a40be84e90b1e3cea066c5d51d0d008661e897f0261004e0108013143a423409085cd09ed032e00084c11f4e000a05fc00101f9023e3ae8268810b05c400b40518e1e02b2023c10f008101163068611015900ce7aa800b80123e1a001c047000612bc13b841b008a002c09785131ede01447458417060a3a547bb8ef7000601141bf8e0b0066091c2ee8203102620f40428087105a396a043c10f03f902167bb86a11e42036c16940518006011c20d85131ede12bc13a82771dee01141bf8e0b001617dca859501083a3afc49c93390036111411d8f7505c63cdc74a8f21060e110a022c0470526000c00585f71dee08bc00080511c16021479b800704b63a547bb90431d7e46fc047804510263f2444e820d060a021c284841d095e006c13a87330a261ad47b782e31e4248ec2778340810f011c00580851e6e096c00191bf03790216001800b0666021402380bf21aa09dc13c84870ce2000c00580511c163bdc19980871d2a0a9c0478813113a17dc011850903123ddc0768f11019a032c07080e31e423dbc35184d70a5e1c82065c333010e011c05f90d50006002c74a85f7004619c413c818901963dda076c003001617dc0118047017e19c486a827903123ddc19980871d2a0044065ce5b105a08f47b740bf8006002c02383330196021e001800b008e0984028c7c12681011e001800b1dee011c1998c3d009200040418c3d1dee002c001804706660124000826124ce0c1474a8245054e382c047881910960cf41ed8f4907822c341d38195004607641cd833f0e1217dc18e8f751eee31943ad819a80930dfc89e86d0808f03b479b8e951dee002c003904300060dfc705808f10361f9c89e8ebf008a2bbc3038401126a295c215873310f602b44668b6b267200e682580c080171a5c77b86830072002c7b980491dee40ac023822f1c620a4c74a88c5102e20ec16380bb1c160964080404980163dcc01c8e31200a011c11782931dee3a5413588c5102e20ec1638003095e09dc117802308ee033400180511c620e0472d8099244900e601c81511ee63bdc34193eb008f000c77b837f0fca02c201ccef71ee63cdc129800300161a0c1498e950072396c1fe881710760b141ed8f49050a12ba01cce951dee3dcc79b825319ea002c4098829010e043c00180230772027a005cf730006008c005822f1eea174c74a803905120a44415804704d6098c100803b1bf6499c40982d9060a1d2c41e8f2105f60be468984ff1edd011e0058205000500e601c8c25205500e604a80391dee0f041d383bf161a06541cd860118c900e600580030b92011c933803907660a2201cc003007206ac148882b1bf60b641a4404780160d7c131403994060a14815400b80063bdc89e8241063d000e77b800b00063dcc34b86830162092474a40039dee00e4005899f209601241a2804902a2382c0a48e5b00623d5c0238733000e410c7bb83330c0e3dd4005803900463bdc8378ebf115e08ec2f88e95015a16449428299056e214c5d687590eae000a024c9b30c0e3dd400580391dee368479b804900be186c8258ff71d7e0c840a381311eee062c217887710f6243405f800504aa28da05fc239015a055c534870d13320d3c14c8b988093045c0058039221a014c00c800f13662da483783231e6e008c05f85b7009236f205fc117001600e488680530032003c4d98b6920de0c8c2fc8f3700460b6c23d83610093027c0c782ec8017037c01c8ef7187a04a404180390016025481a400b845e3dd474a85db1dee382c019820310263f24414881d03e201240008f57008e00e46d08e31017e0a1476e863b15f23afc0038f77027e1d543ab875b0eb2002c7b8829702a606746e081ef0d8e2d9a0f7c3f5101e17bc0cf88c70b4231920cec7550766370a0a9c50309f2147472d413f9eee3dd41428edd0c7608bc2ed8ef71c1600cc101881711d2204c41480010ca604fc15d83c1001504fe73a822d07662c3205fc22f1eea3a5470580491e920a2441580bf01db0d6479b40bf8bb63bdc01982031032215c01c83db000e) (q (ReplayFast.packedGroup 6 0x503c00980a701fa026c00681e71e260396186809501c903f6a0780fd198a008c1e68cc316ca3c4c00989b9014e476a080c9b903ce004c04a830c81fb196407e809b0202003466089b903ce331c63a86ef1f521bf478941019372079c32c80130fbe1a9c78940fd93722d940808c9d074e03f431a8f128203004c7d489b918ea331c37787bb0cb203645b2815902021cec66483330782041ca358078820f26e4053940f0666004c5b281790ad61e3c02f81b48203029c1108357106e0c2c48c40fda81e0ccc07d8023079a4fac130900f0bbe0a7a07dc02302de09ec83c40f1a81e0ccc00981a502fe09440bc40ed82160992070c10b081503660ef81e516c902fe7f48071087100860098ef6803b0134009c0132096007400981310cce008406c80bf01c21a5c076882b05120a4413c809d097646fc0a782a30e3603ec06b40ed8026008409880d9077e02fa071c527197d038600980210262007406c80bf077e04b206cc667231e29040688041202502fe06c801d02621ccc830801d0666004c01080bf1459036600e8333002604c4010869701b212344c79061017d007600981310042007480c826d04ea038407182411f5603b48d98c5281db004c00e811681c704c400980e10042007480c827504da413c629803b28e6001405f8faa81c3004c00e8021022e314c01d9478819740e45b2401d802604c433380230196068c00980cb004600740038a6c803b03840098021019614ac45487cd0262199c0119497003a2534a0c89d70b760dac3118279147208da00ec7cd217e14ac2948667210a08ac519801b127a254c311895d003a197c48a87d681c3038c0098021019614ac454852902622aa45e68be717c607942b480ed01c21b04a4b8b3323323c145f28d73177903b66b88b1f124d038633390cb0e6e0382071c01300422fb466482bd161103864ae80d88197004c01080cb0a4e22a409381310082199c07180e1077e19cc0d58ef281c704c4009802106fa0e9c9e184af05520e1c7b540e18026008405f8bcd015a2fb45f3829d1779032e009802102620104333852d0196503c08980e303f228e488c80e081c7004c01088f1122251cc070c0bf17da2f9c5998b0b03362ef205fc1fb057a02fc66140cb8a5a004c01081310082199c070846d11e204ec77981ab051609b413a82790546038c51680cb03f5038e4a18315030d03862968013004204c402080130262199c0108023022607644c18a2d21ae44640fd826d0197353415e80bf96ca32747828cc88083199c52090a7000e087a009cc3d01da33e40098131090a418464e80e301c231d4065831b0dde01043dd8aeb1986402405f81e716d6231c0788cc90e760b2436485690cf231a2078c3c101e20664099830281e30f0424e89c881db30f40098131090a418464e80e301c231d4065831b0dde2bac08985271986402465f81e716d604744658845017e082418b82cb02520be466483bf19720bd205fc0bf04c5038e61e8152819730f4242835b187a004c0768c9d15d60104065800d0216026c664900903ce1cec327822321ea3f92065cc3d002603b464e80e118ea2bac098804105ea077c0ac80cb01c643542948cbb197e02a432b8e6919921ed46f840e3987a1214070813101c6086410b80ed019609e413b82a31fd2365401193eb070228040a682e11385032e0098c3d15d60bd40ef80ed193a038c242813104ba189c50e84f71986402406585c7197243541eb8cc881db30f4830813081c730f4242925f187a12141ad80fc81c330f40988485042a4e841a180fc8187345c3f14041802630f4662401380460f645a384850026079416180ed01c6010408a8d0f0f721cec09f809502e20384428884d109e1fbc42e890b02fa03c41368cf1015201040f2802302d63e9c5bd83eb018503c667880a903ca0f2408381d71f4e195406182ab00be2872070c171027e004c16181151a1e1ee41ec80ed01c612145a3802301e205f467881010caa038408382c9118e505c68340e1927e0a940704107a352321c99d86f3025d04060118b4707b2121400982c3027e05c4078817d01da038c02081151a1e1cec08080950f72041c8d482ab267628747d3852b00be33e4683856907bd041e39d826d050a45441b98b7b0596041c17c417da37e19c40f68c6721aa085c71b933b04f20a1459c88b30605040605491450ce233c2078c3d9002603b407182c3022a343c39d8041168e05f41bb826d21aa33c40548b4707b212140b8801301da038c1618041022a343c39d817d06ee09b48d490d524220b2c0f287b907c621941e481c30202340429480f105f20efc6838fa716ea0bd20bec17100260b0c1ec80ed01c601040ac8b7b1a0e0efc2558dcc82e30f640a9c359090904fe1ec815305ea04fc00982c3022a343c07680e3008244440b5c15922a2214440292031a0d054e1ec80e5090904fe04c80128203004c16183d9090a2d1c08e8101190d04561ec84850e220f6400682f5002612145a38115025101061c983911a1e00345bd4013827e2c141ec8485168e0d648308ae3002600341df94f7021601ec58486c11606154c39d864f15b5004e5a383d9090a41845718359086e04fc58282f500260254941843516120f0409482e30daa00fc181401385160f642428359168e008c13b80130022054c59c4013968e) (ReplayFast.packedGroup 6 0x51cc04c8b7e80ff0f542ff8d1100fe0f6403c80131612079495488650fde037c24680010dea0312013c09700fe1ee406f848d0bfe0f6403c8013017e025406d9061023e004c01340db80fe025c06d80df091a17fc1ec8079002603941c980e281cb01fc3dc80df091a17fc1ec8079000208bc33a801307c23bc47a78e7b10ba174c42c88150fb218642f385e50592038e4828ca481b7037c24683d50bfe01fc1ec807900260efc51540bf81be12341ea85ff00fe0f6403c801328e628aa04bc07f01be12342ff83d900f2004c1cb916516ea21942508b0280ff0f54916807f16ca2bac6648013012e0e3c2268cc2812f000403f8c4127d501fe1ea83bf051251cc6af835901d253da039c6cb003d01c603f801e805702fc01180012432037c5df8c63015e530c04b807300e2024c2c5816d13f200ac4d284d8812f3fe42128097220a039204bc0af012e11c406f4097812649dc05788d9028a031a049c3bf0126525c0069473051223c46af80e881270efc08580e503d6112c071928905f2001c06d8ff71d8e025c5a1809307a2073479d40e58002098a071c14727020efc944800705f2036e3598fed05c503660038d5b05c63c5a05fc073015e000406f80230276053406c896511b211d480680be81b304ec00080af02fe1b7404984751f65032e9eb8a210a59031e01d866501be528a05bc0af0cca409c05b8001006e00eca5140b7800a409a057cafb0976000a049d0271c024eec03c809306a600eca638075018e012c6a94093a77601e401d809500be032ca63813b00ea23c4063814d0096024c24684bb177e32b44a3816901ae0da414a8645015a02bc1678f4d0d7240441ef80b7014e0f6c5cc40cb81be12ec23a813b0db90326001901d15f5031e01d94c7009902a655390f3156102960008117136e41bc3e692a0811f081c04788190b62057a044c099051901ee39d893a80f301bc1998021019601e403d83ff186202941ff8c3103ce04940118013229e48a446684bf1f86017c06480a107de022203dc079004201bc3728c4680f3008403c80cb014e402c03781250666004c0548cc303ce16a44668fc30192031c02f867300f502a6065806f00420794053900b00260364a6b80a910c9036625f805f117e3f0c466914f0002008c1e6921901f252a2065c0210002008c037833300262bac58180a524520e3c7f49219148502261e6808881531fbc064805f097d01ee5b2809915d50086037833300260494010848d015201ec9c087052786032c4bc81a111e2036419d80eb14dd036606d833300263424914839329aa525c0778d10819702a4037833300f64f0c0718021091a036c06583910026036419d8a6e81c7149c03dc0a900f60084246801301c6017c296811301ca0cec0668be7016e026459981eb089603ae006892681cb3424296833300de038c0dc8125034211b402f900b015201ec0f28021091a004c914914f217a0e3c4668cf31f86032406288bf0142312c04c848b16fa0c2439040e3815201bc09283330ce6032c805807b013214b4089908d01c611942b78f4281c701bc009927f01b62a2416b83a718c1036e5de833b1951032e599833b16f902a60378333019602a488281b9022d02a65758cc303ce0084246900b198e032c2d488cd1f862324445806f179a02a4332801301b62d944bc805f08da14b406480b70142029c04a848b18620c5439040db83ce02642b780c70142122c218845e81970084037848d179a402c66180a915d6079c199801327024f0c64e85a9119a3f0c06585271aae036c5b280990082031c0538c3081b750640f5897901d6017c86e898081974f0c64e938119861234009913d08e201045b28979079639e2020caeb22c2010466440a999762bac05481e7024a0ccc00985a9217a231c466805f047e40dc7e1867321a6031c6188095050e032ca3c8cc88043008405289d281b3004c07f8cfa819b004c53740a5814a01ec06684ab1a110336052833b03e5029603c8d8081130e3c4778a1f0436008c107407b95520cec5834079891a037a037d40f137201bc03c807b02f2123425a849f2676223400087c9203901ee03c806f00f600344a2407b814a05dc044807900de26e4011940f0666004c16883cd2676515493f80db21d603ec139807a814b0f0403c408980f201bca0785530112386c4a240898ade05e203ccf1300f205e203dca45189501e6037801300f225141cb8893137101e603789b902f201e425580f080f3503c19981eb02160f9c011807b00f20fba03dc1790142040203cc1211a7901be4dc8023281e0ccc07e8c3100de3c4c03c8cc50cce05e403d8b65021607ac07283e7014202a41f7897b21ae32ec090841b011211dc00a407b998a000434b848d22c2033464e407981fa30c483089b900de3c4c03c80d916ca07d406d40798cea01bc07e8c31198e31d437789b90046503c199809b021607ac07281e7096a0f9c05081bf015225ec65d81c7197d01be07e8c311372503c1998013020e3314037809b021607ac1e1807b034a154c2c180951f8e017c993406f81fa30c44dc806f091a12b48c78cc480df0b445b28cc318ea331c5048a0d1372322400987bd0ade2dac05b8535119606ec05180a51f4222c4a13806f01e6035403c88bd01c5041e00084e681cb26e4789940f03ce004c07240fd9372)))) (q (q (ReplayFast.packedGroup 6 0x18c294841b097a0072008c011004a0bac1448011004a0bac177806304ee09d4043844512723e6a012c025007e0a140038302807f004494f80631b82009401f830307822c9c86a806309763e9c6d28f750c9e02c201fc2550511009688880631b82001c18183c1164e4a24143802501620fec05280c31b0a2ac2012c0631b82001c18183c1164e4a24143802501420b0415f8a9101862b82012c0631b82001c18183c1164e0e3c944828700220b2c01f8a9b15ce2bd40f08024807f370403182bd16de328c0ef80258e760dcc42888cf1b82018c295802527620282008c011000e0bfa008c00700220bec1df803e8023018c041828b04ee004402b91bf02061d340e58a7d00b9015e145827728e60a1c008806300ae11bc15194ff028624544a7895d0a8e130c81540a595160b0c59840638f9a1a240318037204e188c068868f000a02941e980de814b018c01b90270d1e001c00280d10c461a243e687330e3e257405280db0599037e38f800712ba037c08b80db051609dc151897328e605d417f40638f9a000c8018fdb002603d46e0806305620af42478ac081eb07cc00140ed80be2cc455381e7179a12c408581eb20fa260ca688123024e2eb45e982af26da232c5e788b11f3a1004213810701620404001866517a24c9c24580f5006e1f345ea80ed022e11043a488da820f2a9c33a8d2914b62e62080cb3100be040419980e082032a9c5e684b10f6e017c2938bd3240e232c45881e70a5625e40568f9d084e273207fd2652219016e0008147029204dc0a1811701fe120c20a84b700b6259c1c040ff9c3e00040a38149022e17e4081810f0972131c48a40fda20a105405740f983ca2a62021c043038103ce78e8197049e0022050ca75170a3c92026c3bf06b20f041d9804d2672013407c80f301fa00dc24680f30142154c142838f012a0ccc25d801321aa030480b80ff074e0d1417e8453267a2b8207fc38f01fe02b207ec1390e66000c00982ad162e07cc1238231032e105481640f9809a0284932923d2672019493b404d850a013425780f301fa07cc050838f0782000c2a98fc5098612ec5178037014602b407d80c0809b028407980f901fa154c142838f009a130c25d8065006e435405180ad018203fe1d380fa81fb04e46a440f9802603ce09c80f301f203f49f7833315522ccc0ef83a707660f045de8bcd03ba2fb207ec0f31cfa03e417880a102720e3c07f80fd207e1bc418282f3071503fe2a9813924ca025463584051f8a130c0328037090228bc05680fb150903f677f8df30f4a3aaa07cce7d000e297c07980a105e2052c1018813113a3c0499c80650b1e162c27484f90a5e3be40bd878705ca3922079ce7d05e20bcc932813914be37cc11a829b102620f47558d491c963c0449994ff13d63b9a050c139050a49941c783a705ca0bcc17883b306ba028407984651a3e08c488682ad21aa40b49a18247061d03ce09c926501e603e40d78a4f221a0a4c86a82ad1dbe3e1481693431ff6091c70c40f982724994a5f80ad002607cc7b880f901f6030480c84af25ce0d14a7f40fb86662afc80b85a517ba2cc46ae8bba81f312f486a806681e7397c2328dcb048e3902050cdf31dfe3c047258efb08ca24bc6a48ee729fe0c14050402380460622078c02305d90176011805c81df008c12540eb804634f2016c02300590396011902e81c7008c3f040e18046076206fc0230cb5036e011865e818b008c32640bf8046125a05cc02308f5028e332848081431a8c47d932c81171be4292407f85220196032800714d50196535800d078206c41d58c41006e066408b4061a98607da020c1350115009e9a18aab296625d2010c041066601840138003012e412c5758cc316ca0bdc01090b700fe231c2958529117232f465f84e300ca33248b0855f193a1c4c6604041808202261a2809680830d2c0308cc316ca0bdc0208fc3119a01fc8058d8c80ff018429593c119790106057806116ca330c57580130132223c05080a71862000c009806115d62d9404c807f0cca330c01391bf2232010464e407f806e0d447134061868a025c01383d901461c2401087bf00c201fc009912316060b2c0f292a910ca21743f7884d16f202e40448cee817307940098665013223cc0dd84631a161f244a48559194a1cdc1c883748147025c030807f0006448c1658d0916f2004c6cd8ca50746342c032c0d11cd1018603f86fb160634243df8097004e0f6437d80210e0a1ba403f801303ca02bc954846710c221945f38a31146a33fc2968b79116224243f78099164a23cc0328061037e028c0898e510e2e06cc28880d524d621b204bc125017101fe009811f00fe0f64013800306660084068821280ff01fc0928097066602e60498672812f004c08f407f80fe004c1ec80270042047a03fc3d9002601fc04b897721e6366c4774097812e000c01b801300fe3aa401383d9017202fc85b82d711de48a205cc3330216038404985530172201a05fc3d900263e4419a8b56812f01fc009890480ff025c03f8002812f123404b802717da0f6400980bf066a02dc645852b1b3625e424d8d0b11de43ca05fc097006e12340098d0b017e08444948d0519fa0c546a740bf8026342c03f926c812f009c1ec80210026342c08f807f961212ac685402787aa009c584807f012a) (ReplayFast.packedGroup 6 0x6440f583590e3602bc23c848d068a02d444b801d021642542a9904b066621a4013800700ce0c02013c81f048237b2012c089004a1ccc3e6810b077e06b401b80c8804b00e4012802680730d641df92cf02ca05a401c402586b20efc012848d259e058c08581ad13ba02bc06381f3065e036475184571bbd009e1ac83bf259e05940b48027007302bc39083ec804f000c0858359077e4b3c0b48163035a277401281eb02ee03ac05780391f8a01dc06c852d0db22a04174838d004d00e60858bbf035a4b3c0b180eb013a05944ee81eb01ae16fc1b3815100b9009608581eb02ce06a402681a6804701f455f80f905ed0076011834500f6008c0248291051200942df9279003a090469c8225027a1cc4932401d80f6008c02480c300c2030404a828913d21a5c246833300720f3c055803f056e029c0f38bad26ce2b2402b8d390a4e1c6c00e82af02aa047412640578072012406180ab056e01ec0118061004a198c06085b50b8203143d88697091a486430284010026481c46588c7116222447ce82b5200d0096011807b0092030c03094c30072089c12080ab056e2eb4012806316361b1402b8bd5018201ec01180c3009227a4030803f0156077c04a8039014e0ccc6a39367010d018e03d80230092030c030809513d200fc01c80ab056e0a241368697091a0ccc06081e71cd64d9c0858ac906021b046688062804b00e402480c3044e090405582b700f6008c4f48061007e0a241368697091a530c16582e9011a17846f18a610aa22f5439c806b004a0584060837903ce0442035cd430e9e02e2030c29110560a2490c87d109020d2c331834728c60ba416e82df0bc201aa024c04900c201ec4158291223a412c03f800700f60a24148927900260c0475c82cb00ca181c050806100ae00fc04a860700460ccc06093ab1fe650045d640a1812a008c199803905620acc4298ad10f66082c7eb409580720044056840d05622bda03fc011055901a66f5906e80c3001c03d8011051220ac085830100c207ac033d473013a02fc0ed82ad24f20b7407180ae80c30ab45e14049802218ca011c06900720184159807b057602c46a2802313d200fc009804900ce0462034c03900c20acc15d80b100f60a4404a80131a8a004405680a700be4dfc060406780720184159807b057602c46a2802300ce27a401f80130022012408b89f5003e089c3af8a770a024b9a033c03900c20acc15d80b1004601ec4f4803900c20acc15d80b100f6351401f80130072018415982bb0162008c34b848d2432530c15b807b1a8a004405680a728660094148809501824584076937e8047004401c8061056601ec15d80b100ce09f40118289000e01a417d8303011a0dea011d49126f6287c2fc802280cf01ec144882b00220ab4141406180f6485c008806100f6019c003934d00d30ab408b906f221a4deca5e406180c201ec0349217154d01a6120807b10564c940d5910f021248d2030c03907b20ac405580668073004401c8acb014201ec06180611a8a2af419d807f13d22b34009861300d23d3c0708397151901fe00880391596028403d80c300c2351455e833b03162b3403f85f91e7e0c745bb407f9596351455e833b03162b34119806981262b1c9d58a8c80c300e45638039018601ec030807f159901861a2801100722b2c00987bd0142184c19980c315721bbc9a2890f119e19a454693bb157a128c9ab40398186412c050806113a2090401c81e7057a01ec008806906660a244158013055a114c258828314ca3722034c0690142018412082bd00f6004400982ad08da114c1448a1f050501a6050823300c3028403080690025018605082bd00f6030c030906f0696186c06880db168a03c46fe40db80f6018430d8e0301420af400880c320de0d2c068807f10a617e401c8395184e4f0c16b8821028230e48cc831d13220872068c061068a41ba030c0c3014201eca6180d10fa24eec8b88d45090201840e2812b0cc20064932945281a300e4008840d0f7a030c34b848d0142004c0349207119621e476540398072030e61e8066814330f45d18aa1014212c400940a181862cac050803f00ce2e645508ba303ce00440568013241a232c46988b1108a219c0448b9513321f3c9b38393043a0b5403140c3814200fc5cc8ba315420044056807b22c22dd45cb833313322a2416b93c30f420e241948ade8143019c03f807b80f602845d1807b01420ecc1e0803f1542036c78280d081430ecc06880db0186028415b83c110a5036e03d83b3077e015a068c3b300f60e9c01240c380f6028415d80b120960342050c01100f602b41d983bf074e0f0402b8aa7004a00fc3df8ab10142231c33440a1802202b442680a124261ba437782cb27ee2a8a03dc3b3077e0e9c1e0807b01860af45a28853184e034678280c0818701ec1e083bf00222a3455e8acd15960cec55e937910ca233c3348ac680f70f041d383bf00220ac41598853031a2b8457b87b300f6210c37680a1118e01f406082430b4901ee158801105662bdc1e08853074e2b841df818d071e149c564807b123e233c6fc80c0814b062c52040a18e760f3c426819f052e4542043c01d0a4e2b22031c5270039015e59588f9166100fe5ee8ba9056e2ada012c753177500764cd8aae8023018c4ce835d0022018c294841b14b6)) (q (ReplayFast.packedGroup 6 0x9fa011c4a30cca002400a801d06fe02941458781016a0a1c637826d04f239ac122827f1d31003e0a880b700f2007c01180af0cca001401e800f002a11b402f800900621f14251802b067616a4463884d006a00741ed80a5016a0a1c01c8a1b16822cbc34688fc807300545458ab700aa2a9201ac01f0062060c1c78c408057017c01583a7188100ae00a80ad0946008c004802b057a00d43e48061078209048628303051e08a201acb631a7643ca015c4a3153a00ac57480a514322ca2018c151016e02bc332801f000a00f40048015006a00c400e80a505160a1c136803706760af4590403796762ac460585eb178900d664c8035067624449e5403592222ec2018c01502a202dc64c8079003e008c002803d00be00c459084a7171a2c845928fc310c60f943d88a79002a244465b8159100615d45d08d3b0656099a018c02306761efc0f981cd01522cec70283e4805b00247164025993225a40ab80f718bd001600a80750096013c7df8f45000a1a5c0578bbf006a002447e806b051500160048005055a005403a804f1f7e3d1400e846d017e02bc004814d1955002600a8009007611b404f8009003f00340494009805a12a40188009005a007c348868f000e01341448301004a0d1409e814f0ec24a0c93283270082076c01c82750eca11d4067401f801200c4348868f006e001c00a8d5b055a00fc00f828924f2010c1808eb9070615642938a62808712a4016403f805a0134004812d005900c600f802d0012016c0018007002a04b4034823103e5007e026802c801300b4006806500121a5c00f813d029e12ec2c5843f00c5007e0048697003e00b4006804d20960ccc03280150512498401880531a9e06ba018d3ef25ce543412381cc803f00b4006801f026a01341a2835d2096019400a8e13007e00c434b403f9c1e0fdc0e6875f153e2dcc5ae8b9305722dfa018c02d026a372c708801f001a002470980430cea00fc2748030807f375c047846b1c2a035406982e901ce3c8a018c0650b1d0026016800d003e412c0328015001235245e580391be50026016833320960d741a2801f001a00c40048065002a00fc038824f00ae3ffc1cb804517ad01c6016904b003e0034018833306ba0d140048f8680af019400a824f1ae22f2c214803900ad00fe1998065002a3e1c1278b41002a093c6b88bcb166210a401c89051675002603280150012093c0568d711ffe2f2c214803900ae1d7401f8b3101022cb201fc1df007d015e0328015203500fe3d9875d072e2eb43778715121e233c1578bd6806300b40069265003e01341a2904b00ca00c4120802d001a007c8258065002a2f2c01c8e7c8063005437882252a1a43148ac88ee803f00b4026803f005a0034057804d1c0604d472a80311e9e0d74825833300ca005433a80ad03e6000c0298e8d0c12073400f84711ea23d347a38d370c722c3c7a986c304d1014e009805680730054830801c805b00b401b87cd0d3200b401c8623002a1e8c333815b022d00e6173802d802a00b401c801d1dd500e601c802d0cce045c02982ab050a3bac0098071185a005a038c007269d014e0e481d500a604144c1402d80fe045c00a80710d221a3c15685f9005a10443399265221a387c05784a521a901c603f8117209601e401c80150a4e387c88280af177e260c9f78a490916007403d911905560a140c9893d00ca00540e692e7179601c203fc6970072045c29380fc80fb4fbc0104039802a01f470f908d00fe045c07f801500fa387c08b913d211a01fc01c869727de12349328021044901fe00a809703d6225c08b407d80ca27ec86b80e9094a199c98c810b223900e60328015003a199c01c80e913f60aaa01cc015003a199c98c807d013a00e203ec015003a199c98c911d002a00744c184a521ad01ee01c809e80ef150c38d406ba4ea05cc963402b8ade2a72013c09b16d900561ac802b002900066fe8e87004e3cfc000806b017a01dc3478eeb003a3bcc01e803b000e39447158f41105a3ce422e84f91e7501ae05e800700023bac1bf801d23c24d3c12a858880033a1c79f80830002024c0358e2b000a3bac145801d04ea3efc2968d5b028e001c7288f41105a400479c93810546115447e8b351e6901ae035808280ef18cc0088eea804f37f477580270d2e000c9838012804f3a1c79e8f3f0cfe01dc25d8c211e7a09240a38e5122ba20543ec847108e611d479985e90c2e1c240138faf0986024c05280dd0b15009e12484c50276024c36e802680ef4e24261806b81261312033c45b04ae3eba031d05312c206dc0ed40618316020c2618e0a808b12ac022405d8032111202bc1f31cc101560f183b48093073c1ce404583be168a01fc9cf14cd00e608580e4804f02c4022810c804b0d641aa835d068a0034a7984c31b0206141df81d305123a2c0098cd70d3a257c3098045016100361df80250216009c0068039006e27dc0b4811a8073009c05787cd0e664072013c02503d6042c05794730322425404e80bf0e3602cc013803911764a5c58d403986b2009c00181f3004a51cc0c881eb068a02bc46b871b016a225c00e809d01c60194085904b066600e400382ad0602493c52681ff0612149c7ef80548073000c05788231bbe379401c847f01e500e66ef85531c0e032c1b685010eba2d2a013c02528e6) (q (ReplayFast.packedGroup 5 0x130c00140018002001c005800d20960024145826d000a00544df8e790066007400880ad09ce09d40138036800f002c006800905220e3c145826d0666001400a8675000e113c01790491cf2108400e8f97052609d40c5883926a200da005c005001600249c4400b8002003c0028009002a045c009800b0d1e39e400e84bb1936016486a829100ba25f48118277065a057427a40138012001446c8001022e004c007848d002a181c12b84bb19360084213802d0052441432e808b00a1004e002800900023742007c005002a003c24180ae801f000408b40058002008c08b801f002611c400a913d001e016c378910508fe008c00090d7231e4a5c00292c68027003c00a801f0cca000401185f9082a123400c802120de541c00b86230b7208ac00d8013000e0024148821f071e412c0128eea8033003c00f84150bf2008c0008665001200540c5801920de08aca83801b002e16e43118291071e02147108025803e11d400780070046002400a9473200200940aa89148033007c011800f082a11d400380010012006486b805d01220e0402382ff064a0d8a00cc00f003e17e401180010cca002400a910d0032005c2db92c0802f03bc4db400f803e199434a86970fa21f340078023091a005c00980210079005e00f84750f921f440118001022e00c43328015002e4fbc039801d223203c46a48bca801f007c01180010012005433a838f0062003c34b8475006a435c6a8879f0a7a1b6449e802b15fa28949f7950d0132245405d8e0d06de281a01ac023000200c401a8697002a007401c87cd00764fbc01ec06f1dd500ee246807c807323b400f403580463782018c01f08e21a5a007c0230002003c1c7801f0002002400a81f3000611c420c802b803e005405181f30199009e5e580fa8047007c0118009005611c423a828b258e01b40008009004e004c451402b80461a5a013c0090831008e004829107820024011801f0e660ab423a847105164b1c03b802700921c6a013c02300120a2c96380270f421ba4148838f0e66123400386070666005498983b305e211244b688a3142e33543a18a1126960fc2013c00900460a44348801f08ea19940e8855905160244868814f12b1008e00f80230f9a3f6a011c00d0012008c3e480270b1e1162013c05b003e0024011828b01221e5c15680070a4e39c466f898880473f6c00fc0091b45003e00480671c9d00168f0823d03f242342938fca8003017c0a88001209605440578665016e007c002803d002a11b40048079001e008c64c802715e6244465080a5051609bc6734023804600ac0048e7913420a2a015c009016a39e4451828b0c8e) (ReplayFast.packedGroup 0 0x11b02)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35020 : (runProg 6 (evenMask 217) (s35020,get4 s35020 0) p35020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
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
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h34 h38 h72 h76 h82 h86 h88 h90 h98 h100 h102 h108 h112 h118
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35020 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3452,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z886 u22 22) u26 26),Z4502,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1765,Z5304,Z1765,Z1765⟩,⟨(R u113 Z2635 113),Z6826,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3661,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1063,(R Z4720 u112 112),Z1063,Z1063⟩,⟨Z2019,(R Z5609 u100 100),Z2019,Z2019⟩,⟨Z2875,(R (R Z7211 u82 82) u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u76 Z486 76),Z3849,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R Z4863 u72 72) u100 100),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u108 Z2174 108),(R Z5776 u100 100),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3061 127),(R (R (R Z7530 u34 34) u88 88) u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z692,(R Z4176 u112 112),Z692,Z692⟩,⟨Z1490,(R Z5174 u112 112),Z1490,Z1490⟩,⟨Z2384,(R (R Z6412 u34 34) u98 98),Z2384,Z2384⟩,⟨(R Z3229 u118 118),(R (R Z7763 u34 34) u98 98),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3500,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z962,Z4544,Z962,Z962⟩,⟨Z1817,Z5440,Z1817,Z1817⟩,⟨Z2682,(R Z6881 u118 118),Z2682,Z2682⟩⟩,⟨⟨Z300,Z3701,Z300,Z300⟩,⟨Z1154,(R Z4769 u72 72),Z1154,Z1154⟩,⟨Z2040,(R Z5659 u112 112),Z2040,Z2040⟩,⟨(R u49 Z2920 49),(R Z7274 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3879,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1377,(R (R Z4899 u72 72) u112 112),Z1377,Z1377⟩,⟨Z2230,(R Z5848 u112 112),Z2230,Z2230⟩,⟨Z3106,(R (R Z7590 u34 34) u98 98),Z3106,Z3106⟩⟩,⟨⟨Z716,Z4232,Z716,Z716⟩,⟨(R u86 Z1528 86),Z5217,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R Z2475 u44 44),(R (R Z6541 u34 34) u98 98),(R Z2475 u44 44),(R Z2475 u44 44)⟩,(R u127 Z3253 127)⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3559,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨Z979,Z4624,Z979,Z979⟩,⟨Z1912,Z5463,Z1912,Z1912⟩,⟨(R u113 Z2739 113),(R (R (R Z7043 u34 34) u82 82) u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z372,Z3742,Z372,Z372⟩,⟨Z1201,(R Z4805 u72 72),Z1201,Z1201⟩,⟨(R (R (R Z2081 u72 72) u100 100) u112 112),(R Z5712 u100 100),(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112)⟩,⟨Z2965,(R (R Z7356 u34 34) u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z603 76),(R Z3992 u72 72),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u90 Z1421 90),Z5072,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2338,Z5903,Z2338,Z2338⟩,⟨(R u127 Z3151 127),(R (R Z7651 u34 34) u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4344,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5251,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2531 113),(R (R (R Z6564 u34 34) u98 98) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3272 63)⟩⟩,⟨⟨⟨Z147,Z3616,Z147,Z147⟩,⟨(R (R Z1017 u82 82) u88 88),Z4676,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u38 (R Z1947 u34 34) 38),(R Z5499 u112 112),(R u38 (R Z1947 u34 34) 38),(R u38 (R Z1947 u34 34) 38)⟩,⟨(R u127 Z2834 127),(R (R Z7134 u34 34) u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3794,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1271 90),(R Z4838 u72 72),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2131,(R Z5743 u112 112),Z2131,Z2131⟩,⟨Z3008,(R (R Z7450 u34 34) u98 98),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z634 15),(R Z4040 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u76 Z1439 76),Z5131,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u38 Z2356 38),(R Z6186 u82 82),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3198,(R (R Z7740 u34 34) u98 98),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z761 15),Z4448,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1628,(R Z5270 u100 100),Z1628,Z1628⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),(R Z6765 u88 88),(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3460,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z917,(R Z4513 u100 100),Z917,Z917⟩,⟨Z1774,(R Z5308 u112 112),Z1774,Z1774⟩,⟨Z2655,(R (R Z6840 u34 34) u98 98),Z2655,Z2655⟩⟩,⟨⟨(R u65 Z232 65),Z3671,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z4732,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2028,(R Z5615 u100 100),Z2028,Z2028⟩,⟨Z2883,(R Z7231 u82 82),Z2883,Z2883⟩⟩,⟨⟨(R u76 Z496 76),Z3860,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1344,(R (R Z4867 u72 72) u100 100),Z1344,Z1344⟩,⟨Z2189,(R (R Z5784 u100 100) u112 112),Z2189,Z2189⟩,⟨Z3071,(R Z7548 u88 88),Z3071,Z3071⟩⟩,⟨⟨Z702,Z4196,Z702,Z702⟩,⟨Z1496,(R Z5183 u112 112),Z1496,Z1496⟩,⟨(R Z2397 u112 112),(R (R Z6456 u34 34) u98 98),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3237 63),(R (R Z7767 u34 34) u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3517,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z966,(R Z4560 u100 100),Z966,Z966⟩,⟨Z1837,(R Z5444 u100 100),Z1837,Z1837⟩,⟨Z2691,(R (R (R Z6949 u34 34) u88 88) u98 98),Z2691,Z2691⟩⟩,⟨⟨(R u15 Z309 15),Z3707,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1177 u88 88),(R (R Z4774 u72 72) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u38 Z2044 38),(R Z5670 u100 100),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u49 Z2930 49),(R Z7308 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3883,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1388,(R Z4903 u72 72),Z1388,Z1388⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z5853 u112 112),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u108 Z3111 108),(R (R (R Z7595 u34 34) u98 98) u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z720,Z4244,Z720,Z720⟩,⟨(R u90 Z1532 90),Z5221,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2479 u44 44),(R (R Z6547 u34 34) u98 98),(R Z2479 u44 44),(R Z2479 u44 44)⟩,(R u127 Z3259 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3579,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z983,(R Z4636 u112 112),Z983,Z983⟩,⟨(R Z1922 u102 102),(R Z5470 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2750 u118 118),(R Z7082 u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z378,Z3759,Z378,Z378⟩,⟨(R Z1208 u22 22),(R Z4810 u72 72),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2086,(R Z5716 u100 100),Z2086,Z2086⟩,⟨Z2977,Z7363,Z2977,Z2977⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z4004 u72 72),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1425,Z5095,Z1425,Z1425⟩,⟨Z2342,(R (R Z5990 u34 34) u98 98),Z2342,Z2342⟩,⟨(R u127 Z3162 127),(R (R Z7690 u34 34) u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4356 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5256,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2535 113),Z6728,(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3292 127)⟩⟩,⟨⟨⟨Z160,Z3620,Z160,Z160⟩,⟨(R Z1021 u88 88),Z4684,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z1989,(R Z5505 u112 112),Z1989,Z1989⟩,⟨(R u127 Z2846 127),(R (R Z7174 u82 82) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3813,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1318 90),(R Z4847 u72 72),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2136,Z5750,Z2136,Z2136⟩,⟨Z3018,(R Z7494 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z648 79),(R Z4048 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1453,Z5141,Z1453,Z1453⟩,⟨Z2360,(R (R Z6254 u34 34) u98 98),Z2360,Z2360⟩,⟨Z3209,(R (R Z7745 u34 34) u98 98),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z768 15),Z4458,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1653 u88 88),(R Z5274 u100 100),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2597 49),Z6775,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z940,Z4522,Z940,Z940⟩,⟨Z1789,Z5312,Z1789,Z1789⟩,⟨Z2666,(R (R Z6845 u34 34) u98 98),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z239 65),Z3680,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z4757 u72 72),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨(R u38 Z2032 38),Z5636,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2902,(R (R (R Z7248 u34 34) u82 82) u98 98),Z2902,Z2902⟩⟩,⟨⟨(R u76 Z500 76),Z3864,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1363,(R Z4886 u72 72),Z1363,Z1363⟩,⟨(R Z2214 u44 44),(R Z5788 u100 100),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3092 u44 44),(R Z7561 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z706,Z4212,Z706,Z706⟩,⟨Z1503,Z5190,Z1503,Z1503⟩,⟨Z2401,(R (R Z6495 u34 34) u98 98),Z2401,Z2401⟩,⟨(R u63 Z3242 63),Z7778,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3525,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z971,(R (R Z4573 u100 100) u112 112),Z971,Z971⟩,⟨Z1871,(R Z5454 u100 100),Z1871,Z1871⟩,⟨(R Z2697 u100 100),(R (R Z6994 u34 34) u98 98),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u79 Z343 79),Z3719,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1187,(R (R Z4780 u72 72) u112 112),Z1187,Z1187⟩,⟨Z2048,Z5692,Z2048,Z2048⟩,⟨(R u113 Z2946 113),(R Z7317 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3906,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1393,Z5062,Z1393,Z1393⟩,⟨Z2312,(R Z5863 u112 112),Z2312,Z2312⟩,⟨Z3115,Z7636,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z726 15),Z4318,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1536,Z5240,Z1536,Z1536⟩,⟨(R u49 Z2518 49),(R (R Z6555 u34 34) u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3595,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z987,Z4648,Z987,Z987⟩,⟨(R u38 Z1932 38),(R Z5484 u112 112),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u38 Z2770 38),(R (R Z7108 u34 34) u98 98),(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u1 Z411 1),Z3763,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1256 u26 26),(R Z4827 u72 72),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2105,Z5731,Z2105,Z2105⟩,⟨(R u90 Z2995 90),(R (R (R Z7401 u34 34) u88 88) u98 98),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z4018 u72 72),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u76 Z1430 76),Z5100,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2347,Z6032,Z2347,Z2347⟩,⟨(R u127 Z3166 127),(R (R (R Z7695 u34 34) u98 98) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4366,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5261,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2541,(R (R Z6750 u82 82) u88 88),Z2541,Z2541⟩,(R u127 Z3299 127)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3647,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1046 u22 22),(R Z4696 u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2004,(R Z5588 u100 100),Z2004,Z2004⟩,⟨(R u127 Z2852 127),(R Z7181 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z459,Z3828,Z459,Z459⟩,⟨(R u90 Z1326 90),(R Z4853 u72 72),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2155,(R Z5765 u100 100),Z2155,Z2155⟩,⟨(R u63 Z3031 63),(R (R Z7520 u88 88) u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4140,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1468,Z5146,Z1468,Z1468⟩,⟨Z2364,Z6283,Z2364,Z2364⟩,⟨Z3216,(R (R Z7750 u34 34) u98 98),Z3216,Z3216⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4472,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1657 u88 88),Z5290,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2610 49),(R Z6795 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z950,Z4532,Z950,Z950⟩,⟨(R Z1812 u100 100),Z5436,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2670,Z6859,Z2670,Z2670⟩⟩,⟨⟨(R u38 Z262 38),Z3686,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1136,(R (R Z4764 u72 72) u112 112),Z1136,Z1136⟩,⟨Z2036,(R Z5648 u112 112),Z2036,Z2036⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R (R Z7253 u34 34) u82 82) u98 98),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z512,Z3874,Z512,Z512⟩,⟨Z1369,(R (R Z4894 u72 72) u112 112),Z1369,Z1369⟩,⟨(R u108 Z2223 108),(R Z5833 u112 112),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3099,(R (R Z7578 u34 34) u98 98),Z3099,Z3099⟩⟩,⟨⟨Z712,(R Z4216 u100 100),Z712,Z712⟩,⟨(R (R Z1522 u22 22) u26 26),Z5211,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6536 u34 34) u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),(R Z7830 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3546,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z975,(R Z4578 u100 100),Z975,Z975⟩,⟨(R u38 Z1880 38),Z5459,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u49 Z2706 49),(R (R (R Z6999 u34 34) u98 98) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z359,Z3733,Z359,Z359⟩,⟨Z1191,(R Z4800 u72 72),Z1191,Z1191⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z5707,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2955 113),Z7346,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z599 76),(R Z3978 u72 72),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1403,Z5068,Z1403,Z1403⟩,⟨Z2327,(R Z5870 u112 112),Z2327,Z2327⟩,⟨(R u63 Z3127 63),(R (R Z7646 u34 34) u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4326,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u86 Z1540 86),Z5246,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2527 113),(R (R Z6560 u34 34) u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3268 63)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3603,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1004,(R Z4660 u112 112),Z1004,Z1004⟩,⟨(R u38 Z1939 38),Z5491,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u63 Z2815 63),(R (R Z7129 u34 34) u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z424 1),Z3769,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1264 90),(R Z4833 u72 72),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2116,Z5736,Z2116,Z2116⟩,⟨Z3002,Z7437,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z621 15),(R Z4032 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 (R u76 Z1434 76) 90),Z5120,(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨Z2351,(R (R Z6131 u34 34) u98 98),Z2351,Z2351⟩,⟨Z3188,(R (R Z7735 u34 34) u98 98),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z754 79),Z4428,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1606,Z5265,Z1606,Z1606⟩,⟨(R u49 Z2546 49),(R Z6757 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3654,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1053 86),(R Z4710 u112 112),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2010,Z5601,Z2010,Z2010⟩,⟨Z2863,(R (R Z7203 u82 82) u88 88),Z2863,Z2863⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z3832,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z4858 u72 72),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u108 Z2163 108),(R Z5771 u100 100),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3050 127),(R (R (R Z7525 u34 34) u88 88) u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z677,Z4160,Z677,Z677⟩,⟨Z1473,(R (R Z5153 u100 100) u112 112),Z1473,Z1473⟩,⟨(R u38 Z2368 38),(R (R (R Z6363 u34 34) u88 88) u98 98),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R Z3225 u118 118),(R (R Z7755 u34 34) u98 98),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4492,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5297,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2624 113),(R Z6803 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3455,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z887 u22 22),Z4504,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1770,Z5305,Z1770,Z1770⟩,⟨(R u113 Z2636 113),(R (R Z6829 u34 34) u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3665,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1075,Z4722,Z1075,Z1075⟩,⟨Z2024,(R Z5610 u100 100),Z2024,Z2024⟩,⟨Z2878,(R (R Z7212 u82 82) u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z3854,(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R (R (R Z4864 u72 72) u100 100) u112 112),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R u108 Z2175 108),(R (R Z5779 u100 100) u112 112),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3062 127),(R Z7532 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z693,Z4180,Z693,Z693⟩,⟨Z1491,Z5176,Z1491,Z1491⟩,⟨Z2393,Z6439,Z2393,Z2393⟩,⟨(R u63 Z3233 63),(R (R (R Z7764 u34 34) u98 98) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3501,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z963,Z4546,Z963,Z963⟩,⟨Z1824,Z5441,Z1824,Z1824⟩,⟨Z2684,(R (R Z6891 u34 34) u98 98),Z2684,Z2684⟩⟩,⟨⟨(R u15 Z302 15),Z3703,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1167,(R Z4771 u72 72),Z1167,Z1167⟩,⟨(R u38 Z2041 38),Z5660,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u49 Z2921 49),(R Z7275 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3880,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1381,(R (R Z4900 u72 72) u112 112),Z1381,Z1381⟩,⟨Z2241,(R Z5849 u112 112),Z2241,Z2241⟩,⟨Z3108,(R (R Z7591 u34 34) u98 98),Z3108,Z3108⟩⟩,⟨⟨Z717,Z4236,Z717,Z717⟩,⟨Z1529,(R Z5218 u112 112),Z1529,Z1529⟩,⟨(R Z2476 u44 44),(R (R Z6543 u34 34) u98 98),(R Z2476 u44 44),(R Z2476 u44 44)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨Z88,Z3572,Z88,Z88⟩,⟨Z980,Z4628,Z980,Z980⟩,⟨(R Z1918 u102 102),(R Z5466 u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2743 113),(R Z7046 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z375,Z3749,Z375,Z375⟩,⟨Z1202,(R Z4806 u72 72),Z1202,Z1202⟩,⟨(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112),(R (R Z5713 u100 100) u112 112),(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112)⟩,⟨Z2966,(R (R Z7358 u34 34) u98 98),Z2966,Z2966⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R Z3998 u72 72),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R u90 Z1422 90),Z5089,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2339,Z5907,Z2339,Z2339⟩,⟨(R u127 Z3152 127),Z7675,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4348,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u90 Z1545 90),Z5252,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2532 113),(R (R Z6566 u34 34) u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u63 Z3273 63)⟩⟩,⟨⟨⟨Z148,Z3617,Z148,Z148⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4678 u112 112),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u38 Z1948 38),Z5501,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u127 Z2837 127),(R (R (R Z7135 u34 34) u98 98) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3799,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1287,(R (R Z4839 u72 72) u100 100),Z1287,Z1287⟩,⟨Z2133,(R Z5747 u112 112),Z2133,Z2133⟩,⟨(R u90 Z3009 90),(R (R (R Z7451 u34 34) u98 98) u118 118),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4042 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u76 Z1440 76),Z5136,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u38 Z2357 38),(R (R (R Z6194 u34 34) u82 82) u98 98),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3199,(R (R Z7741 u34 34) u98 98),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z762 15),Z4452,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1629,(R Z5271 u100 100),Z1629,Z1629⟩,⟨Z2594,Z6767,Z2594,Z2594⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3462,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z922,(R Z4514 u100 100),Z922,Z922⟩,⟨Z1786,(R Z5309 u112 112),Z1786,Z1786⟩,⟨Z2661,(R (R Z6841 u34 34) u98 98),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z233 65),Z3672,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z4751 u72 72),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2029,(R Z5616 u100 100),Z2029,Z2029⟩,⟨Z2884,(R Z7235 u82 82),Z2884,Z2884⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z3861,(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1349,(R (R Z4879 u72 72) u112 112),Z1349,Z1349⟩,⟨Z2204,(R (R Z5785 u100 100) u112 112),Z2204,Z2204⟩,⟨Z3073,(R Z7549 u88 88),Z3073,Z3073⟩⟩,⟨⟨Z703,Z4204,Z703,Z703⟩,⟨Z1497,Z5186,Z1497,Z1497⟩,⟨(R (R Z2398 u102 102) u112 112),Z6479,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3238 63),(R (R (R Z7768 u34 34) u98 98) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3519,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z967,(R Z4564 u100 100),Z967,Z967⟩,⟨(R (R Z1839 u34 34) u44 44),Z5447,(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨(R Z2694 u100 100),(R (R Z6972 u34 34) u98 98),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u15 Z320 15),Z3710,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1179 u88 88),(R Z4776 u72 72),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u38 Z2045 38),(R Z5671 u100 100),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u49 Z2932 49),(R (R (R Z7310 u34 34) u88 88) u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3884,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1389,Z5058,Z1389,Z1389⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z5857 u112 112),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3112,(R (R Z7596 u34 34) u98 98),Z3112,Z3112⟩⟩,⟨⟨Z721,Z4246,Z721,Z721⟩,⟨(R u90 Z1533 90),Z5235,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2509 49),(R (R Z6548 u34 34) u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3260 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3585,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z984,Z4638,Z984,Z984⟩,⟨Z1923,(R Z5471 u100 100),Z1923,Z1923⟩,⟨(R u38 Z2761 38),(R (R (R Z7085 u34 34) u88 88) u98 98),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨Z379,Z3760,Z379,Z379⟩,⟨Z1235,(R Z4811 u72 72),Z1235,Z1235⟩,⟨Z2087,Z5725,Z2087,Z2087⟩,⟨(R Z2987 u26 26),Z7380,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4006 u72 72),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u76 Z1426 76),Z5096,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2343,(R (R Z5991 u34 34) u98 98),Z2343,Z2343⟩,⟨(R u127 Z3163 127),(R (R Z7691 u34 34) u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4360,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5257,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2537 113),(R (R Z6738 u34 34) u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 Z3294 127)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3642,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4688,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z1999,Z5506,Z1999,Z1999⟩,⟨(R u127 Z2847 127),(R Z7176 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3823,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1320 90),(R (R Z4849 u72 72) u100 100),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2142,Z5751,Z2142,Z2142⟩,⟨(R u63 Z3019 63),(R (R (R Z7502 u34 34) u88 88) u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4124,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1455,Z5142,Z1455,Z1455⟩,⟨Z2361,(R (R Z6255 u34 34) u98 98),Z2361,Z2361⟩,⟨Z3210,(R (R (R Z7746 u34 34) u98 98) u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4460,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1654 u88 88),(R Z5275 u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2598 49),Z6776,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z941,Z4524,Z941,Z941⟩,⟨Z1791,Z5432,Z1791,Z1791⟩,⟨Z2667,(R (R (R Z6846 u34 34) u98 98) u118 118),Z2667,Z2667⟩⟩,⟨⟨Z244,Z3682,Z244,Z244⟩,⟨Z1129,(R (R Z4758 u72 72) u100 100),Z1129,Z1129⟩,⟨(R u38 Z2033 38),Z5637,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z2906 u118 118),(R (R (R Z7249 u34 34) u82 82) u98 98),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z3866,(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,⟨Z1364,(R Z4887 u72 72),Z1364,Z1364⟩,⟨(R u108 Z2217 108),(R Z5819 u112 112),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3093,(R (R Z7562 u88 88) u118 118),Z3093,Z3093⟩⟩,⟨⟨Z707,(R Z4213 u100 100),Z707,Z707⟩,⟨Z1504,Z5192,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6519,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3244 63),Z7797,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3536,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z972,(R (R Z4574 u100 100) u112 112),Z972,Z972⟩,⟨(R u38 Z1873 38),Z5456,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2698 u100 100),(R (R Z6995 u34 34) u98 98),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u79 Z344 79),Z3721,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1188,(R Z4781 u72 72),Z1188,Z1188⟩,⟨Z2049,(R Z5694 u112 112),Z2049,Z2049⟩,⟨(R u113 Z2947 113),(R (R Z7322 u34 34) u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 Z593 76),Z3922,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1394,(R Z5063 u100 100),Z1394,Z1394⟩,⟨Z2318,(R Z5864 u112 112),Z2318,Z2318⟩,⟨(R u108 Z3117 108),(R (R Z7643 u34 34) u98 98),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z727 15),Z4320,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5241,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u49 Z2524 49),(R (R Z6557 u34 34) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3265 63)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3596,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z988,Z4652,Z988,Z988⟩,⟨(R u38 Z1933 38),Z5486,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2775 u22 22),Z7115,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z414 1),Z3764,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1259 u26 26),(R (R Z4828 u72 72) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2107,Z5733,Z2107,Z2107⟩,⟨Z2997,(R Z7404 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u76 Z612 76),(R Z4020 u72 72),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u90 Z1431 90),Z5101,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2348,(R (R Z6062 u34 34) u98 98),Z2348,Z2348⟩,⟨Z3175,(R (R Z7696 u34 34) u98 98),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z750 79),Z4368,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5262,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2542 49),(R Z6752 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3317⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3649,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1048 u22 22),Z4700,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2006,Z5591,Z2006,Z2006⟩,⟨Z2855,(R Z7184 u82 82),Z2855,Z2855⟩⟩,⟨⟨Z466,Z3829,Z466,Z466⟩,⟨(R u90 Z1327 90),(R (R Z4855 u72 72) u112 112),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R (R Z2157 u34 34) u44 44),(R Z5766 u100 100),(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨(R u63 Z3037 63),(R (R (R Z7522 u34 34) u88 88) u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4144,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1469,Z5147,Z1469,Z1469⟩,⟨(R u38 Z2365 38),(R (R Z6310 u34 34) u98 98),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3219,(R (R Z7751 u34 34) u98 98),Z3219,Z3219⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4476 u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1659,(R Z5294 u112 112),Z1659,Z1659⟩,⟨(R u113 Z2621 113),(R (R (R Z6796 u34 34) u88 88) u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z951,Z4536,Z951,Z951⟩,⟨(R Z1813 u100 100),Z5437,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2671,Z6865,Z2671,Z2671⟩⟩,⟨⟨(R u86 Z281 86),Z3696,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1141,(R Z4765 u72 72),Z1141,Z1141⟩,⟨Z2037,(R Z5649 u112 112),Z2037,Z2037⟩,⟨(R Z2910 u88 88),(R (R (R Z7254 u34 34) u82 82) u98 98),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u15 Z524 15),Z3875,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1371,(R Z4896 u72 72),Z1371,Z1371⟩,⟨(R u108 Z2224 108),(R Z5834 u112 112),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3100 108),Z7581,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z713,Z4222,Z713,Z713⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5212 u100 100),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6538 u34 34) u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),(R Z7851 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3547,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z976,(R Z4580 u100 100),Z976,Z976⟩,⟨Z1891,(R Z5460 u112 112),Z1891,Z1891⟩,⟨(R u49 Z2707 49),(R (R Z7000 u34 34) u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z365,Z3735,Z365,Z365⟩,⟨Z1192,(R Z4801 u72 72),Z1192,Z1192⟩,⟨(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112),(R Z5709 u100 100),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2956 113),Z7349,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z3980 u72 72),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1412,(R Z5069 u112 112),Z1412,Z1412⟩,⟨Z2329,(R Z5871 u112 112),Z2329,Z2329⟩,⟨(R u63 Z3128 63),(R (R Z7648 u34 34) u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4328,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u86 Z1541 86),Z5247,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2528 113),(R (R (R Z6561 u34 34) u98 98) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u63 Z3269 63)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1005,Z4664,Z1005,Z1005⟩,⟨(R u38 Z1940 38),Z5492,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u63 Z2821 63),(R (R Z7130 u34 34) u98 98),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3773,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1265 90),(R (R Z4834 u72 72) u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2121,Z5737,Z2121,Z2121⟩,⟨Z3003,(R (R Z7445 u34 34) u98 98),Z3003,Z3003⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4034 u72 72) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1435 90),Z5125,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2352,Z6140,Z2352,Z2352⟩,⟨Z3194,(R (R Z7737 u34 34) u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z757 79),(R Z4432 u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1617,Z5266,Z1617,Z1617⟩,⟨(R u49 Z2548 49),(R Z6760 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3656,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u86 Z1057 86),(R Z4712 u112 112),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2013,Z5602,Z2013,Z2013⟩,⟨Z2866,(R (R Z7204 u82 82) u88 88),Z2866,Z2866⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3842,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R (R Z4860 u72 72) u100 100),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R u108 Z2165 108),(R Z5772 u100 100),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3051 127),(R (R (R Z7527 u34 34) u88 88) u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z683,Z4164,Z683,Z683⟩,⟨Z1478,(R Z5154 u100 100),Z1478,Z1478⟩,⟨Z2371,(R (R (R Z6364 u34 34) u88 88) u98 98),Z2371,Z2371⟩,⟨Z3226,(R (R Z7756 u34 34) u98 98),Z3226,Z3226⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4496,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5299 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),(R (R Z6808 u34 34) u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3456,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z888 u26 26),Z4508,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1771,Z5306,Z1771,Z1771⟩,⟨Z2645,Z6836,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z226 65),Z3668,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u86 Z1110 86),Z4724,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2025,(R (R Z5613 u100 100) u112 112),Z2025,Z2025⟩,⟨Z2880,(R (R (R Z7217 u34 34) u82 82) u98 98),Z2880,Z2880⟩⟩,⟨⟨(R u76 Z489 76),Z3858,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1341,(R (R Z4865 u72 72) u100 100),Z1341,Z1341⟩,⟨(R u108 Z2178 108),(R Z5782 u100 100),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3063 127),(R Z7542 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z694,Z4184,Z694,Z694⟩,⟨Z1494,Z5177,Z1494,Z1494⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z6454 u34 34) u98 98),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3234 63),(R (R Z7765 u34 34) u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3503,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z964,Z4548,Z964,Z964⟩,⟨Z1825,Z5442,Z1825,Z1825⟩,⟨Z2686,(R (R (R Z6907 u34 34) u82 82) u98 98),Z2686,Z2686⟩⟩,⟨⟨(R u15 Z305 15),Z3704,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1168,(R Z4772 u72 72),Z1168,Z1168⟩,⟨(R u38 Z2042 38),(R (R Z5668 u100 100) u112 112),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u49 Z2927 49),(R Z7287 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3881,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1382,(R Z4901 u72 72),Z1382,Z1382⟩,⟨(R u108 Z2271 108),Z5850,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3109 108),(R (R Z7593 u34 34) u98 98),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z718,(R Z4238 u112 112),Z718,Z718⟩,⟨Z1530,Z5219,Z1530,Z1530⟩,⟨(R Z2477 u44 44),(R (R Z6544 u34 34) u98 98),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u127 Z3256 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z981,Z4632,Z981,Z981⟩,⟨(R Z1919 u102 102),(R Z5467 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2744 113),(R (R Z7058 u34 34) u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z376,Z3756,Z376,Z376⟩,⟨(R Z1204 u22 22),(R Z4807 u72 72),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2083,(R Z5714 u100 100),Z2083,Z2083⟩,⟨Z2968,(R (R Z7359 u34 34) u98 98),Z2968,Z2968⟩⟩,⟨⟨(R u76 Z605 76),(R Z4000 u72 72),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5091,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2340,Z5911,Z2340,Z2340⟩,⟨(R u127 Z3153 127),(R (R Z7688 u34 34) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4352,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u86 Z1546 86),(R Z5254 u112 112),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2533 113),(R (R Z6567 u34 34) u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u63 Z3274 63)⟩⟩,⟨⟨⟨Z153,Z3618,Z153,Z153⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4680 u112 112),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u38 (R Z1950 u34 34) 38),(R Z5503 u112 112),(R u38 (R Z1950 u34 34) 38),(R u38 (R Z1950 u34 34) 38)⟩,⟨(R u127 Z2840 127),(R (R Z7136 u34 34) u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3800,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1315 90),(R (R Z4845 u72 72) u112 112),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2134,(R Z5748 u112 112),Z2134,Z2134⟩,⟨(R u90 Z3010 90),Z7485,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4044 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1447,(R Z5138 u100 100),Z1447,Z1447⟩,⟨Z2358,(R (R (R Z6195 u34 34) u82 82) u98 98),Z2358,Z2358⟩,⟨Z3200,(R (R Z7742 u34 34) u98 98),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z766 15),(R Z4454 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1630,(R Z5272 u100 100),Z1630,Z1630⟩,⟨(R u49 Z2595 49),Z6768,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3463,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z938,(R Z4515 u100 100),Z938,Z938⟩,⟨Z1787,Z5310,Z1787,Z1787⟩,⟨Z2664,(R (R Z6842 u34 34) u98 98),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z237 65),Z3675,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z4753 u72 72),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2030,(R Z5634 u112 112),Z2030,Z2030⟩,⟨Z2885,(R (R (R Z7238 u34 34) u82 82) u98 98),Z2885,Z2885⟩⟩,⟨⟨(R u76 Z498 76),Z3862,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1355,(R Z4882 u72 72),Z1355,Z1355⟩,⟨(R Z2210 u44 44),(R Z5786 u100 100),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3075,(R Z7551 u88 88),Z3075,Z3075⟩⟩,⟨⟨Z704,Z4208,Z704,Z704⟩,⟨Z1499,(R Z5188 u112 112),Z1499,Z1499⟩,⟨(R Z2399 u102 102),Z6483,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3239 63),Z7769,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z35,Z3521,Z35,Z35⟩,⟨Z969,(R Z4568 u100 100),Z969,Z969⟩,⟨(R Z1843 u44 44),Z5448,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2695,(R (R Z6992 u34 34) u98 98),Z2695,Z2695⟩⟩,⟨⟨(R u79 Z340 79),Z3716,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1180 u88 88),(R Z4777 u72 72),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u38 Z2046 38),(R Z5689 u112 112),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2940 113),(R Z7313 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3885,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1390,Z5060,Z1390,Z1390⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),(R Z5858 u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R u108 Z3113 108),(R (R Z7633 u34 34) u98 98),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z722,Z4248,Z722,Z722⟩,⟨(R u86 Z1534 86),Z5236,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2511 49),(R (R Z6553 u34 34) u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3261 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z985,Z4640,Z985,Z985⟩,⟨(R u38 Z1927 38),(R Z5472 u100 100),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u38 Z2765 38),(R Z7088 u88 88),(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨Z406,Z3761,Z406,Z406⟩,⟨Z1248,(R Z4812 u72 72),Z1248,Z1248⟩,⟨Z2089,(R Z5728 u112 112),Z2089,Z2089⟩,⟨(R Z2990 u26 26),Z7392,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z4008 u72 72),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨(R u76 Z1428 76),(R Z5098 u112 112),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2344,(R (R Z5992 u34 34) u98 98),Z2344,Z2344⟩,⟨(R u127 Z3164 127),(R (R Z7693 u34 34) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4362,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5258 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2538 113),Z6741,(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u127 Z3295 127)⟩⟩,⟨⟨⟨Z164,Z3644,Z164,Z164⟩,⟨Z1023,Z4692,Z1023,Z1023⟩,⟨Z2001,Z5507,Z2001,Z2001⟩,⟨(R u127 Z2849 127),(R Z7177 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3826,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1321 90),(R Z4851 u72 72),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2143,Z5752,Z2143,Z2143⟩,⟨(R u63 Z3024 63),(R Z7509 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4130,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1464,(R Z5144 u112 112),Z1464,Z1464⟩,⟨(R u38 Z2362 38),(R (R Z6256 u34 34) u98 98),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3213,(R (R Z7747 u34 34) u98 98),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z787 79),Z4464,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1655,(R Z5276 u100 100),Z1655,Z1655⟩,⟨(R u49 Z2606 49),(R Z6777 u118 118),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z948,Z4528,Z948,Z948⟩,⟨Z1808,(R Z5433 u100 100),Z1808,Z1808⟩,⟨Z2668,(R (R Z6847 u34 34) u98 98),Z2668,Z2668⟩⟩,⟨⟨Z247,Z3683,Z247,Z247⟩,⟨Z1130,(R Z4760 u72 72),Z1130,Z1130⟩,⟨(R u38 Z2034 38),(R Z5639 u112 112),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R (R Z7250 u34 34) u82 82) u98 98),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u90 Z502 90),Z3868,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1366,(R Z4888 u72 72),Z1366,Z1366⟩,⟨(R u108 Z2218 108),(R Z5824 u112 112),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3094 u44 44),(R (R Z7566 u88 88) u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z708,(R Z4214 u100 100),Z708,Z708⟩,⟨Z1510,Z5209,Z1510,Z1510⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6534 u34 34) u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),Z7799,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3538,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z973,(R (R Z4575 u100 100) u112 112),Z973,Z973⟩,⟨(R u38 Z1875 38),Z5457,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R Z2699 u100 100),(R (R Z6997 u34 34) u98 98),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u79 Z346 79),Z3722,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1189,(R Z4782 u72 72),Z1189,Z1189⟩,⟨Z2050,(R Z5698 u112 112),Z2050,Z2050⟩,⟨(R u113 Z2952 113),(R (R Z7333 u34 34) u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z594 76),(R Z3934 u100 100),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1399,Z5065,Z1399,Z1399⟩,⟨Z2319,(R Z5865 u112 112),Z2319,Z2319⟩,⟨Z3119,(R (R Z7644 u34 34) u98 98),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z728 15),Z4322,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u90 Z1538 90),(R Z5243 u112 112),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2525 113),(R (R Z6558 u34 34) u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3266 63)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3601,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z989,Z4656,Z989,Z989⟩,⟨(R u38 Z1934 38),Z5488,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2806,(R (R Z7118 u34 34) u98 98),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z415 1),Z3765,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1260 u26 26),(R Z4830 u72 72),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2108,(R Z5734 u112 112),Z2108,Z2108⟩,⟨(R u90 Z2998 90),(R (R Z7413 u34 34) u98 98),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z618,(R Z4024 u72 72),Z618,Z618⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5116,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2349,(R (R Z6063 u34 34) u98 98),Z2349,Z2349⟩,⟨Z3177,(R (R Z7733 u34 34) u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z751 79),Z4424,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5263,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2543 49),(R Z6753 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3318⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3651,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u86 Z1051 86),Z4704,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2007,(R Z5598 u100 100),Z2007,Z2007⟩,⟨Z2859,(R Z7185 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3830,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u90 Z1330 90),(R Z4856 u72 72),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R (R Z2158 u34 34) u44 44),(R Z5769 u100 100),(R (R Z2158 u34 34) u44 44),(R (R Z2158 u34 34) u44 44)⟩,⟨(R u127 Z3045 127),(R (R (R Z7523 u34 34) u88 88) u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z669,Z4148,Z669,Z669⟩,⟨Z1470,(R Z5150 u100 100),Z1470,Z1470⟩,⟨(R u38 Z2366 38),(R (R Z6311 u34 34) u98 98),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3222,(R (R (R Z7752 u34 34) u98 98) u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4484,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5295,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2622 113),(R Z6799 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z952,(R Z4538 u112 112),Z952,Z952⟩,⟨(R Z1814 u100 100),Z5438,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2678,Z6866,Z2678,Z2678⟩⟩,⟨⟨(R u86 Z290 86),Z3697,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1142,(R Z4766 u72 72),Z1142,Z1142⟩,⟨Z2038,(R Z5653 u100 100),Z2038,Z2038⟩,⟨(R (R Z2911 u88 88) u118 118),(R (R (R (R Z7255 u34 34) u82 82) u98 98) u118 118),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z531 15),Z3876,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1375,(R Z4897 u72 72),Z1375,Z1375⟩,⟨(R u108 Z2225 108),(R Z5843 u112 112),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3101,(R (R Z7588 u34 34) u98 98),Z3101,Z3101⟩⟩,⟨⟨Z714,Z4224,Z714,Z714⟩,⟨(R (R Z1526 u22 22) u26 26),Z5215,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6539 u34 34) u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3251 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3553,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z977,(R Z4584 u100 100),Z977,Z977⟩,⟨Z1897,Z5461,Z1897,Z1897⟩,⟨(R u49 Z2719 49),Z7018,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z369,Z3738,Z369,Z369⟩,⟨Z1199,(R Z4802 u72 72),Z1199,Z1199⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R Z5710 u100 100),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u113 Z2958 113),Z7350,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z3982 u72 72),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R (R Z1415 u12 12) u26 26),Z5070,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2330,Z5872,Z2330,Z2330⟩,⟨(R u63 Z3137 63),(R (R Z7649 u34 34) u98 98),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4332 u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1542,(R Z5248 u100 100),Z1542,Z1542⟩,⟨(R u113 Z2529 113),(R (R (R Z6562 u34 34) u98 98) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u63 Z3270 63)⟩⟩,⟨⟨⟨Z139,Z3614,Z139,Z139⟩,⟨Z1006,Z4668,Z1006,Z1006⟩,⟨(R u38 Z1944 38),Z5493,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z2823 63),(R (R Z7131 u34 34) u98 98),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3774,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1267 90),(R Z4836 u72 72),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2122,(R Z5739 u112 112),Z2122,Z2122⟩,⟨(R u90 Z3004 90),(R (R Z7446 u34 34) u98 98),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4036 u72 72) u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5126,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u38 Z2353 38),Z6144,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3195,(R (R Z7738 u34 34) u98 98),Z3195,Z3195⟩⟩,⟨⟨Z758,Z4440,Z758,Z758⟩,⟨Z1623,Z5267,Z1623,Z1623⟩,⟨(R u49 Z2550 49),(R Z6761 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3658,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u86 Z1058 86),(R Z4716 u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2015,(R Z5604 u112 112),Z2015,Z2015⟩,⟨Z2871,(R (R (R (R Z7205 u34 34) u82 82) u88 88) u98 98),Z2871,Z2871⟩⟩,⟨⟨(R Z484 u26 26),Z3847,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1337 90),(R (R Z4861 u72 72) u100 100),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2168,(R Z5773 u100 100),Z2168,Z2168⟩,⟨(R u127 Z3056 127),(R (R (R Z7528 u34 34) u88 88) u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z688,Z4168,Z688,Z688⟩,⟨Z1481,(R Z5155 u100 100),Z1481,Z1481⟩,⟨Z2380,(R (R Z6410 u34 34) u98 98),Z2380,Z2380⟩,⟨(R Z3227 u118 118),(R (R (R Z7757 u34 34) u98 98) u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4498 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5300,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),(R (R Z6819 u34 34) u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3458,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4512,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1773,(R Z5307 u112 112),Z1773,Z1773⟩,⟨Z2647,(R (R Z6839 u34 34) u98 98),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z227 65),Z3670,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4728,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2027,(R Z5614 u100 100),Z2027,Z2027⟩,⟨Z2882,(R (R (R Z7228 u34 34) u82 82) u98 98),Z2882,Z2882⟩⟩,⟨⟨(R u90 Z491 90),Z3859,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1343,(R (R Z4866 u72 72) u100 100),Z1343,Z1343⟩,⟨(R Z2187 u98 98),(R (R Z5783 u100 100) u112 112),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3068,(R Z7546 u88 88),Z3068,Z3068⟩⟩,⟨⟨Z695,Z4188,Z695,Z695⟩,⟨Z1495,(R Z5179 u112 112),Z1495,Z1495⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z6455 u34 34) u98 98),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3235 63),(R (R (R Z7766 u34 34) u98 98) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z965,Z4552,Z965,Z965⟩,⟨Z1828,Z5443,Z1828,Z1828⟩,⟨Z2688,(R Z6947 u88 88),Z2688,Z2688⟩⟩,⟨⟨(R u15 Z308 15),Z3706,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1176 u88 88),(R Z4773 u72 72),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u38 Z2043 38),(R Z5669 u100 100),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u49 Z2929 49),(R (R Z7290 u82 82) u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3882,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1387,(R Z4902 u72 72),Z1387,Z1387⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5852,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3110,(R (R Z7594 u34 34) u98 98),Z3110,Z3110⟩⟩,⟨⟨Z719,(R Z4240 u112 112),Z719,Z719⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5220,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2478,(R (R Z6546 u34 34) u98 98),Z2478,Z2478⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3578,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z982,(R Z4634 u112 112),Z982,Z982⟩,⟨(R Z1920 u102 102),(R (R Z5469 u100 100) u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2745 113),(R (R Z7072 u34 34) u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z377,Z3758,Z377,Z377⟩,⟨(R Z1205 u22 22),(R (R Z4809 u72 72) u112 112),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2084,(R Z5715 u100 100),Z2084,Z2084⟩,⟨Z2971,(R (R Z7361 u34 34) u98 98),Z2971,Z2971⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z4002 u72 72),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u90 Z1424 90),(R Z5092 u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2341,(R (R Z5915 u34 34) u98 98),Z2341,Z2341⟩,⟨(R u127 Z3154 127),(R (R Z7689 u34 34) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4354 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1553,Z5255,Z1553,Z1553⟩,⟨(R u113 Z2534 113),(R (R Z6721 u34 34) u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3291 127)⟩⟩,⟨⟨⟨Z154,Z3619,Z154,Z154⟩,⟨(R Z1020 u82 82),Z4682,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z1977,(R Z5504 u112 112),Z1977,Z1977⟩,⟨(R u127 Z2841 127),Z7138,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3810,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1317 90),(R Z4846 u72 72),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2135,(R Z5749 u112 112),Z2135,Z2135⟩,⟨Z3012,(R (R (R Z7491 u34 34) u88 88) u98 98),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z647 79),(R Z4046 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1452,Z5140,Z1452,Z1452⟩,⟨(R u38 Z2359 38),(R (R (R Z6196 u34 34) u82 82) u98 98),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3201,(R (R Z7744 u34 34) u98 98),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z767 15),(R Z4456 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1631,(R (R Z5273 u100 100) u112 112),Z1631,Z1631⟩,⟨(R u49 Z2596 49),(R (R Z6769 u34 34) u98 98),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z939,(R Z4516 u100 100),Z939,Z939⟩,⟨Z1788,Z5311,Z1788,Z1788⟩,⟨Z2665,(R (R Z6844 u34 34) u98 98),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z238 65),Z3679,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R Z4755 u72 72),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨(R u38 Z2031 38),Z5635,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2891,(R Z7245 u82 82),Z2891,Z2891⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z3863,(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1356,(R (R Z4885 u72 72) u112 112),Z1356,Z1356⟩,⟨(R Z2212 u44 44),(R Z5787 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3086,(R (R Z7555 u88 88) u118 118),Z3086,Z3086⟩⟩,⟨⟨Z705,Z4210,Z705,Z705⟩,⟨Z1500,(R Z5189 u112 112),Z1500,Z1500⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R Z6494 u34 34) u98 98),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u63 Z3241 63),Z7776,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3524,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z970,(R Z4572 u100 100),Z970,Z970⟩,⟨(R (R Z1844 u34 34) u44 44),Z5451,(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,⟨(R Z2696 u100 100),(R (R Z6993 u34 34) u98 98),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u79 Z341 79),Z3718,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1181,(R Z4778 u72 72),Z1181,Z1181⟩,⟨Z2047,Z5691,Z2047,Z2047⟩,⟨(R u113 Z2943 113),(R Z7316 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3886,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1392,Z5061,Z1392,Z1392⟩,⟨Z2295,(R Z5859 u112 112),Z2295,Z2295⟩,⟨(R u108 Z3114 108),Z7634,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z723,Z4252,Z723,Z723⟩,⟨(R u86 Z1535 86),(R Z5237 u100 100),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2515 49),(R (R Z6554 u34 34) u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3263 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z986,Z4644,Z986,Z986⟩,⟨(R u38 Z1928 38),Z5481,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u38 Z2767 38),(R (R Z7097 u34 34) u98 98),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u1 Z408 1),Z3762,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1254,(R Z4826 u72 72),Z1254,Z1254⟩,⟨Z2104,Z5730,Z2104,Z2104⟩,⟨Z2992,(R Z7395 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z4012 u72 72) u100 100),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1429,Z5099,Z1429,Z1429⟩,⟨Z2345,Z5994,Z2345,Z2345⟩,⟨(R u127 Z3165 127),(R (R Z7694 u34 34) u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4364,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5260,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),(R Z6748 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u127 Z3297 127)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3645,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1045 u22 22),(R Z4694 u112 112),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2002,Z5508,Z2002,Z2002⟩,⟨(R u127 Z2850 127),(R (R (R Z7178 u34 34) u82 82) u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z455,Z3827,Z455,Z455⟩,⟨(R u90 Z1324 90),(R Z4852 u72 72),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2146,(R (R Z5764 u100 100) u112 112),Z2146,Z2146⟩,⟨(R u63 Z3025 63),(R Z7519 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4132,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1465,Z5145,Z1465,Z1465⟩,⟨(R u38 Z2363 38),Z6279,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3215,(R (R Z7748 u34 34) u98 98),Z3215,Z3215⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4468,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1656 u88 88),(R Z5288 u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2608 49),(R Z6794 u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z949,Z4530,Z949,Z949⟩,⟨Z1809,Z5435,Z1809,Z1809⟩,⟨Z2669,Z6849,Z2669,Z2669⟩⟩,⟨⟨(R u38 Z256 38),Z3684,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1133,(R Z4761 u72 72),Z1133,Z1133⟩,⟨Z2035,(R Z5643 u112 112),Z2035,Z2035⟩,⟨(R (R Z2908 u88 88) u118 118),(R (R (R Z7251 u34 34) u82 82) u98 98),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u90 Z504 90),Z3873,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1367,(R (R Z4890 u72 72) u112 112),Z1367,Z1367⟩,⟨(R u108 Z2219 108),(R Z5832 u112 112),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3096 u44 44),(R (R Z7568 u34 34) u98 98),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z711,(R Z4215 u100 100),Z711,Z711⟩,⟨Z1516,Z5210,Z1516,Z1516⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6535 u34 34) u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),Z7827,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3543,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z974,(R (R Z4576 u100 100) u112 112),Z974,Z974⟩,⟨(R u38 Z1879 38),Z5458,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2700,(R (R Z6998 u34 34) u98 98),Z2700,Z2700⟩⟩,⟨⟨(R Z349 u72 72),Z3724,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1190,(R Z4783 u72 72),Z1190,Z1190⟩,⟨Z2055,(R Z5703 u112 112),Z2055,Z2055⟩,⟨(R u113 Z2953 113),Z7340,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z3946,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1401,Z5066,Z1401,Z1401⟩,⟨Z2326,(R Z5869 u112 112),Z2326,Z2326⟩,⟨Z3124,(R (R Z7645 u34 34) u98 98),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z730 15),Z4324,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u90 Z1539 90),Z5244,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2526 113),(R (R Z6559 u34 34) u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3267 63)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3602,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z990,(R Z4658 u112 112),Z990,Z990⟩,⟨(R u38 Z1938 38),(R Z5490 u112 112),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u63 Z2814 63),(R (R Z7128 u34 34) u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z421 1),Z3767,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u90 Z1262 90),(R Z4831 u72 72),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2109,Z5735,Z2109,Z2109⟩,⟨(R u90 Z3001 90),(R (R Z7424 u34 34) u98 98),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4028 u72 72),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u90 Z1433 90),(R Z5117 u100 100),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u38 Z2350 38),(R (R Z6130 u34 34) u98 98),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3182,(R (R Z7734 u34 34) u98 98),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z752 79),Z4426,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5264 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2545 49),(R (R (R Z6754 u34 34) u82 82) u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3319⟩⟩,⟨⟨⟨Z194,Z3652,Z194,Z194⟩,⟨(R u86 Z1052 86),Z4708,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2009,Z5600,Z2009,Z2009⟩,⟨Z2860,(R (R Z7186 u82 82) u118 118),Z2860,Z2860⟩⟩,⟨⟨(R Z481 u12 12),Z3831,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u90 Z1333 90),(R Z4857 u72 72),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R (R Z2162 u34 34) u44 44),(R (R Z5770 u100 100) u112 112),(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨(R u127 Z3049 127),(R (R (R Z7524 u34 34) u88 88) u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z671,(R Z4152 u100 100),Z671,Z671⟩,⟨Z1471,(R Z5152 u100 100),Z1471,Z1471⟩,⟨Z2367,(R (R (R Z6362 u34 34) u88 88) u98 98),Z2367,Z2367⟩,⟨(R Z3224 u118 118),(R (R Z7753 u34 34) u98 98),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4488,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5296,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2623 113),(R Z6802 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z960,(R Z4540 u112 112),Z960,Z960⟩,⟨(R Z1815 u100 100),(R Z5439 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2680,Z6878,Z2680,Z2680⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3699,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1153,(R Z4767 u72 72),Z1153,Z1153⟩,⟨Z2039,Z5656,Z2039,Z2039⟩,⟨Z2912,(R (R (R Z7256 u34 34) u82 82) u98 98),Z2912,Z2912⟩⟩,⟨⟨(R Z536 u12 12),Z3878,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1376,(R (R Z4898 u72 72) u112 112),Z1376,Z1376⟩,⟨Z2229,(R Z5847 u112 112),Z2229,Z2229⟩,⟨(R u108 Z3105 108),(R (R Z7589 u34 34) u98 98),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z715,Z4228,Z715,Z715⟩,⟨(R u90 Z1527 90),Z5216,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6540 u34 34) u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3252 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3555,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z978,(R Z4588 u100 100),Z978,Z978⟩,⟨Z1911,Z5462,Z1911,Z1911⟩,⟨(R u113 Z2738 113),(R Z7025 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z370,Z3739,Z370,Z370⟩,⟨Z1200,(R (R Z4803 u72 72) u100 100),Z1200,Z1200⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R Z5711 u100 100),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨Z2961,(R (R Z7355 u34 34) u98 98),Z2961,Z2961⟩⟩,⟨⟨(R u76 Z602 76),(R Z3984 u72 72),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R (R Z1418 u12 12) u26 26),Z5071,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2331,Z5895,Z2331,Z2331⟩,⟨(R u63 Z3140 63),(R (R (R Z7650 u34 34) u98 98) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4340,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5250,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2530 113),(R (R (R Z6563 u34 34) u98 98) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3271 63)⟩⟩,⟨⟨⟨Z141,Z3615,Z141,Z141⟩,⟨Z1016,Z4672,Z1016,Z1016⟩,⟨(R u38 (R Z1946 u34 34) 38),Z5497,(R u38 (R Z1946 u34 34) 38),(R u38 (R Z1946 u34 34) 38)⟩,⟨(R u63 Z2826 63),(R (R Z7133 u34 34) u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3793,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1268 90),(R Z4837 u72 72),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2130,Z5741,Z2130,Z2130⟩,⟨(R u90 Z3006 90),(R (R Z7449 u34 34) u98 98),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4038 u72 72),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u76 Z1437 76),(R Z5128 u100 100),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2355,(R Z6164 u118 118),Z2355,Z2355⟩,⟨Z3197,(R (R (R Z7739 u34 34) u98 98) u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z760 15),Z4444,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1624,(R Z5269 u100 100),Z1624,Z1624⟩,⟨(R u113 Z2569 113),(R (R Z6762 u82 82) u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3660,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u86 Z1059 86),(R Z4718 u112 112),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2016,Z5606,Z2016,Z2016⟩,⟨Z2872,(R (R Z7208 u82 82) u88 88),Z2872,Z2872⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z3848,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z4862 u72 72) u100 100),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2172,(R (R Z5775 u100 100) u112 112),Z2172,Z2172⟩,⟨(R u127 Z3057 127),(R (R (R (R Z7529 u34 34) u88 88) u98 98) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z690,Z4172,Z690,Z690⟩,⟨Z1482,(R Z5156 u100 100),Z1482,Z1482⟩,⟨Z2381,(R (R Z6411 u34 34) u98 98),Z2381,Z2381⟩,⟨(R Z3228 u118 118),(R (R Z7758 u34 34) u98 98),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z4500 u112 112),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5303 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),Z6822,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3451⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35020 ok35020)

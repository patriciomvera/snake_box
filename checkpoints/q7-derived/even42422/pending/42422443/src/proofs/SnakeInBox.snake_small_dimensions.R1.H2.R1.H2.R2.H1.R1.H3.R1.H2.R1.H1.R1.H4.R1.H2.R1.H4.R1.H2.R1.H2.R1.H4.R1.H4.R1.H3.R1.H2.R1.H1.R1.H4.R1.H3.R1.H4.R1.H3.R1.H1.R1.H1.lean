import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s36991 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 7305793440084505690132) (lf 57349)) (node (lf 10805813393) (lf 963849490866044944) (lf 8117513256112264724548) (lf 10805813393)) (node (lf 1630405) (lf 1008901980485746734) (lf 1630405) (lf 1630405)) (node (lf 7449960527) (lf 1098987173548294214) (lf 7449960527) (lf 7449960527))) (node (node (lf 9740061023700435124228) (lf 819744752043212816) (lf 7305739405685070168100) (lf 9740061023700435124228)) (node (lf 101716168335497) (lf 1116971880478834704) (lf 101716168335497) (lf 101716168335497)) (node (lf 102158438020456222141603906) (lf 1117024662808625230) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9150697582724241866934) (lf 738665111048454152) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 82209907429036952849055752) (lf 864783491727163427) (lf 1098969576328790054) (lf 82209907429036952849055752)) (node (lf 8929061901273685835922) (lf 1117010363385823256) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398294557) (lf 105012756086796) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105591) (lf 7453151215494289850380) (lf 2105591) (lf 2105591))) (node (node (lf 85232590957988797898440714) (lf 927848738507571264) (lf 828760195219259442) (lf 85232590957988797898440714)) (node (lf 136352328261800) (lf 1080959579355201576) (lf 136352328261800) (lf 136352328261800)) (node (lf 7047258149) (lf 882796792805621798) (lf 7047258149) (lf 7047258149)) (node (lf 3309861) (lf 9002956940865608237068) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597575) (lf 3473761) (lf 909808495837659156) (lf 1597575)) (node (lf 1351717) (lf 9150287701274697891856) (lf 9003002008747719229510) (lf 1351717)) (node (lf 1053962173398212802) (lf 9150512902146787754038) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 140753663541480) (lf 7248535632) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5033385995) (lf 1116982327450206224) (lf 909817290051633188) (lf 5033385995)) (node (lf 10994736881380318601250) (lf 963856087935844376) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 64327135158341) (lf 1080987070233313366) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303956283577) (lf 828737101985349640) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10403094675) (lf 819750800632234030) (lf 9003001993354556440618) (lf 10403094675)) (node (lf 65424633258007) (lf 1080956280014962716) (lf 65424633258007) (lf 65424633258007)) (node (lf 139103053766813) (lf 105012756578316) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034753) (lf 9002749775282748817420) (lf 8658034753) (lf 8658034753))) (node (node (lf 10478164982626875768844) (lf 963883583041880142) (lf 97863783284786) (lf 10478164982626875768844)) (node (lf 16980074653) (lf 7600923341861002149928) (lf 16980074653) (lf 16980074653)) (node (lf 7047274535) (lf 12818448432) (lf 7047274535) (lf 7047274535)) (node (lf 3211569) (lf 7748371182666264117268) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 6567788577942053109796) (lf 4630683653)) (node (lf 127005875314855) (lf 783705505637187600) (lf 1098989367538319434) (lf 127005875314855)) (node (lf 7315529797) (lf 1135039059975962682) (lf 7315529797) (lf 7315529797)) (node (lf 2007157) (lf 5460866824533992112136) (lf 2007157) (lf 2007157))) (node (node (lf 9731940491) (lf 117658683621400) (lf 1098968476817391652) (lf 9731940491)) (node (lf 61026184060971) (lf 95663149137944) (lf 61026184060971) (lf 61026184060971)) (node (lf 14430036119) (lf 105015709261880) (lf 14430036119) (lf 14430036119)) (node (lf 16980599019) (lf 828737103596027912) (lf 16980599019) (lf 16980599019))) (node (node (lf 85771907383428) (lf 131954482987054) (lf 1098979471933243440) (lf 85771907383428)) (node (lf 9076653869361651925142) (lf 7896071240443822080028) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843297) (lf 81370236452884) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 6789203536828359393292) (lf 3285391) (lf 3285391))) (node (node (lf 270363) (lf 136352529055828) (lf 9002893914660080746552) (lf 270363)) (node (lf 11806492703664705568800) (lf 8265105207707556298792) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196222757368004648) (lf 990889780932476978) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3506491) (lf 7231889370199221420052) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4765048839) (lf 3506557) (lf 90165322580004) (lf 4765048839)) (node (lf 31338833174537) (lf 1080966174814453776) (lf 9003056064037875679324) (lf 31338833174537)) (node (lf 131405532717255) (lf 9150593972437638709312) (lf 131405532717255) (lf 131405532717255)) (node (lf 138555110105316) (lf 666607514862911496) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 11745222791) (lf 878307490923020316) (lf 8560118003799113007142) (lf 11745222791)) (node (lf 11215908654132681310224) (lf 105558753935384) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 138003542139083) (lf 909832137216704520) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719069) (lf 990866690986868744) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429905047) (lf 1116999922186387510) (lf 115454224498736) (lf 14429905047)) (node (lf 3825541145) (lf 8265105201110486532124) (lf 3825541145) (lf 3825541145)) (node (lf 1876163) (lf 882795693293994020) (lf 1876163) (lf 1876163)) (node (lf 3473689) (lf 882782500026875916) (lf 3473689) (lf 3473689))) (node (node (lf 1564827) (lf 1117015863829921888) (lf 1098979471933669432) (lf 1564827)) (node (lf 6778691653) (lf 7084387489496965791790) (lf 6778691653) (lf 6778691653)) (node (lf 136905372803241) (lf 909834883244310596) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211591) (lf 7231925398996240449556) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548869) (lf 3424599) (lf 8117450179329202356244) (lf 548869)) (node (lf 15100813457) (lf 1134986279256260624) (lf 8560280149878373056580) (lf 15100813457)) (node (lf 1630345) (lf 1080981569990737966) (lf 1630345) (lf 1630345)) (node (lf 16175194319) (lf 945866978798223434) (lf 16175194319) (lf 16175194319))) (node (node (lf 92918464454791) (lf 864780748316999696) (lf 828752498637864996) (lf 92918464454791)) (node (lf 128105521160357) (lf 9298122862643030704144) (lf 128105521160357) (lf 128105521160357)) (node (lf 102158438020456222074355730) (lf 131955757334612) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872528070710259515448) (lf 9002749773083725561864) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 720655664502898824) (lf 927848736896958504) (lf 1098969576329019430) (lf 720655664502898824)) (node (lf 3422855189) (lf 131956428505112) (lf 3422855189) (lf 3422855189)) (node (lf 6510321749) (lf 882810539720867852) (lf 6510321749) (lf 6510321749)) (node (lf 2056431) (lf 8559955859918876213260) (lf 2056431) (lf 2056431))) (node (node (lf 12550627475) (lf 981890282822516800) (lf 9002893911361545863218) (lf 12550627475)) (node (lf 11585104751532957909034) (lf 819747496795750440) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7852564549) (lf 860285396771553322) (lf 7852564549) (lf 7852564549)) (node (lf 3227943) (lf 1044912086612508684) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 3162467) (lf 1044916484390387732) (lf 1335443)) (node (lf 1026913085091496068) (lf 7084306408210998558736) (lf 990902974870585418) (lf 1026913085091496068)) (node (lf 8634058124478159274122) (lf 1080981570527608886) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679219) (lf 115455969452114) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476770955) (lf 107213658325016) (lf 9002920925262728740900) (lf 11476770955)) (node (lf 11745452171) (lf 1134992876326060056) (lf 11745452171) (lf 11745452171)) (node (lf 51132995510293) (lf 1135039061855010902) (lf 51132995510293) (lf 51132995510293)) (node (lf 17249018089) (lf 1044909887320358920) (lf 17249018089) (lf 17249018089))) (node (node (lf 14161207443) (lf 864786796906020910) (lf 882803388063301680) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 6862972507520915324956) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1135030266232520860) (lf 1098955282677751820) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050849) (lf 8560036924712169029644) (lf 17249050849) (lf 17249050849))) (node (node (lf 121506572230797) (lf 131955221356622) (lf 990889781804892210) (lf 121506572230797)) (node (lf 2072733) (lf 1080969474959999016) (lf 2072733) (lf 2072733)) (node (lf 15638257863) (lf 127556167467056) (lf 15638257863) (lf 15638257863)) (node (lf 3391797) (lf 9002749779680795328532) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074084997) (lf 3375481) (lf 8117315080136474017828) (lf 11074084997)) (node (lf 8486322024707362447522) (lf 9150368766067990708240) (lf 1044956066809086032) (lf 8486322024707362447522)) (node (lf 7315529741) (lf 9150512907644345892928) (lf 7315529741) (lf 7315529741)) (node (lf 8389599349) (lf 6567671468958578475016) (lf 8389599349) (lf 8389599349))) (node (node (lf 10537279629) (lf 123158389325848) (lf 882796790993518630) (lf 10537279629)) (node (lf 96218744414351) (lf 1135002771930857496) (lf 96218744414351) (lf 96218744414351)) (node (lf 1843415) (lf 666607518017028104) (lf 1843415) (lf 1843415)) (node (lf 16846250203) (lf 9002839845076273135624) (lf 16846250203) (lf 16846250203))) (node (node (lf 85771907383428) (lf 1135014320159031342) (lf 945863679390810160) (lf 85771907383428)) (node (lf 4362543159) (lf 9150449837458353291292) (lf 4362543159) (lf 4362543159)) (node (lf 106390194929471084095471648) (lf 1044916484390510612) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3178761) (lf 9002812825677532119052) (lf 3178761) (lf 3178761))) (node (node (lf 221207) (lf 1008923977362178134) (lf 909828287046959160) (lf 221207)) (node (lf 17248559289) (lf 8265123222106065813544) (lf 17248559289) (lf 17248559289)) (node (lf 16175145191) (lf 882810542673657912) (lf 16175145191) (lf 16175145191)) (node (lf 3408193) (lf 801722100888240148) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355786375) (lf 3408255) (lf 90167201628196) (lf 13355786375)) (node (lf 26940786647049) (lf 864770298930003984) (lf 26940786647049) (lf 26940786647049)) (node (lf 1071978770998051014) (lf 963883575726997582) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986896951) (lf 7305577260705321746440) (lf 7986896951) (lf 7986896951))) (node (node (lf 1187857) (lf 981891931620196380) (lf 882796791798988838) (lf 1187857)) (node (lf 1466419) (lf 1116998268757737496) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 990896930509520904) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606975708) (lf 9002956938666584981512) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 84626873552489231146975240) (lf 927848738104918074) (lf 134148203872304) (lf 84626873552489231146975240)) (node (lf 66524816023593) (lf 1080983767806066716) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892547) (lf 105014366961700) (lf 1892547) (lf 1892547)) (node (lf 3391773) (lf 909804095912099852) (lf 3391773) (lf 3391773))) (node (node (lf 8191210140627507527822) (lf 136355549307000) (lf 9002902928456405270596) (lf 8191210140627507527822)) (node (lf 125357547602052) (lf 9297996778346138517550) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925227) (lf 990899676537126980) (lf 1925227) (lf 1925227)) (node (lf 3342663) (lf 8117369114535909539860) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 891794095449096212) (lf 1106053)) (node (lf 303139) (lf 6862891436130552741904) (lf 9003056050843736145988) (lf 303139)) (node (lf 15637979273) (lf 1135039059170656302) (lf 15637979273) (lf 15637979273)) (node (lf 16040911055) (lf 111063493083210) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731907717) (lf 89619862028304) (lf 7748515306650433257508) (lf 9731907717)) (node (lf 1044936279962468516) (lf 9298167898639304491024) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 133605361344659) (lf 131956428505172) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905775554793) (lf 7231871349203642138632) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 87970662154376) (lf 981891932425502760) (lf 7453313361573549899818) (lf 87970662154376)) (node (lf 7852204069) (lf 1135043453861691416) (lf 7852204069) (lf 7852204069)) (node (lf 6510321693) (lf 909804096918732812) (lf 6510321693) (lf 6510321693)) (node (lf 1958111) (lf 6567779557548658819084) (lf 1958111) (lf 1958111))) (node (node (lf 14698373275) (lf 131954281570368) (lf 891810590002561074) (lf 14698373275)) (node (lf 12550824091) (lf 9297978760649094119464) (lf 12550824091) (lf 12550824091)) (node (lf 15638241477) (lf 909832139498405930) (lf 15638241477) (lf 15638241477)) (node (lf 3195179) (lf 6272631656766815633428) (lf 3195179) (lf 3195179)))) (node (node (node (lf 872488965) (lf 3178857) (lf 8560235087493820203028) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 8264898028930557345808) (lf 8117513259410799607882) (lf 88858040197222780681601030)) (node (lf 5436432397) (lf 1117024661198012470) (lf 5436432397) (lf 5436432397)) (node (lf 16443662547) (lf 120953527591004) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476885643) (lf 107214597963800) (lf 90167201890340) (lf 11476885643)) (node (lf 8633913991695749628042) (lf 864783491727163416) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12544308438262509764628) (lf 9298167939321234718810) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9445854497302812360888) (lf 7231925392399170682888) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7748434236364146507923) (lf 95663149137955) (lf 1098976173398310960) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 8264925057125391384604) (lf 101717107859607) (lf 101717107859607)) (node (lf 794719) (lf 81370236190740) (lf 794719) (lf 794719)) (node (lf 17249018049) (lf 828739301008605196) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805813389) (lf 117658683621460) (lf 1098976173398786098) (lf 10805813389)) (node (lf 516151) (lf 1080977171541508136) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 860288695843356722) (lf 16577781959) (lf 16577781959)) (node (lf 3408183) (lf 7231871355800711905300) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221601413) (lf 3506553) (lf 6567806592340562624548) (lf 13221601413)) (node (lf 1384489) (lf 8264961079325340647440) (lf 1099005860212703312) (lf 1384489)) (node (lf 7315628045) (lf 1116998268757901376) (lf 7315628045) (lf 7315628045)) (node (lf 112434676557187077582389332) (lf 7453115184498247565320) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5301739535) (lf 136352529055768) (lf 91266713255974) (lf 5301739535)) (node (lf 1071961176664260774) (lf 1008906378532012056) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16644833494) (lf 105012487651336) (lf 16644833494) (lf 16644833494)) (node (lf 2072701) (lf 8117450172732132589576) (lf 2072701) (lf 2072701))) (node (node (lf 5838675991) (lf 927848737836482614) (lf 1098986069003108400) (lf 5838675991)) (node (lf 35737953558569) (lf 1080977170736201756) (lf 35737953558569) (lf 35737953558569)) (node (lf 1153045214564941984) (lf 1098959680724262932) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326217) (lf 8117396131735627300876) (lf 3326217) (lf 3326217))) (node (node (lf 778263) (lf 1008926174237950042) (lf 101162318168120) (lf 778263)) (node (lf 581699) (lf 9150593959243499175976) (lf 581699) (lf 581699)) (node (lf 15638257833) (lf 105015709139000) (lf 15638257833) (lf 15638257833)) (node (lf 3522881) (lf 909808493555744788) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355901063) (lf 3539327) (lf 7305712384087305895972) (lf 13355901063)) (node (lf 57727112224777) (lf 9150449830861283524624) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092016033906830) (lf 8265105228598277226574) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130791) (lf 666607518889443336) (lf 16712130791) (lf 16712130791))) (node (node (lf 44531361882121) (lf 131954482839580) (lf 9002893904764476096550) (lf 44531361882121)) (node (lf 102816619585683) (lf 1117005965339246616) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956382669815962) (lf 1098983321566609416) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056863) (lf 1044909887589253128) (lf 1056863) (lf 1056863))) (node (node (lf 10330428900450345598984) (lf 1008908582051905594) (lf 120953527566384) (lf 10330428900450345598984)) (node (lf 136902151184567) (lf 1117024659453181980) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925283) (lf 1044940127917113380) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 909804097791148044) (lf 3359007) (lf 3359007))) (node (node (lf 4362346525) (lf 1135043458626453624) (lf 8560199085085080240196) (lf 4362346525)) (node (lf 12027664488512300269574) (lf 8265006131814288850990) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943819) (lf 107759388057668) (lf 16040943819) (lf 16040943819)) (node (lf 3490127) (lf 7231952420594004721684) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 909808493958610964) (lf 1597573)) (node (lf 1351843) (lf 7895909104260166680592) (lf 990900775847329862) (lf 1351843)) (node (lf 6107553867) (lf 8265006136212335362102) (lf 6107553867) (lf 6107553867)) (node (lf 140753663541480) (lf 120952655151184) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1138699) (lf 1008895936393117712) (lf 9002893903664964468772) (lf 1138699)) (node (lf 1044936279962452104) (lf 756690501989793816) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1089990970752647314) (lf 138554572243028) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905775456441) (lf 747672312182259720) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5570207763) (lf 131954482937896) (lf 882798992701292586) (lf 5570207763)) (node (lf 1387172460663029796) (lf 7084306414808068325404) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 68725718556701) (lf 990868890211549196) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067577) (lf 738667310071709708) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127537679366701088780) (lf 1135012670153392192) (lf 9002920932959310135346) (lf 85837127537679366701088780)) (node (lf 1581243) (lf 8264979106917989695528) (lf 1581243) (lf 1581243)) (node (lf 15369543845) (lf 105015708942384) (lf 15369543845) (lf 15369543845)) (node (lf 3359023) (lf 7231862348601457147924) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409392645) (lf 3178861) (lf 1044916484659019796) (lf 1409392645)) (node (lf 100617059377319) (lf 6715398548333900709904) (lf 990902975944425546) (lf 100617059377319)) (node (lf 7315628107) (lf 8043744288718243676218) (lf 7315628107) (lf 7315628107)) (node (lf 16846315731) (lf 1099005865245966440) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140957195) (lf 113262784528408) (lf 990882085223497764) (lf 1140957195)) (node (lf 1351821) (lf 1116985074618007576) (lf 1351821) (lf 1351821)) (node (lf 14430134471) (lf 1135043461646352504) (lf 14430134471) (lf 14430134471)) (node (lf 8389615707) (lf 801715507710803976) (lf 8389615707) (lf 8389615707))) (node (node (lf 1677893637) (lf 981880387217866798) (lf 101160438923312) (lf 1677893637)) (node (lf 135801968418983) (lf 1080963976596471836) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843423) (lf 882786897200971796) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 990868890009862156) (lf 3162371) (lf 3162371))) (node (node (lf 121506572181645) (lf 123158389325908) (lf 7748515317645549535288) (lf 121506572181645)) (node (lf 1564855) (lf 1008898681950863400) (lf 1564855) (lf 1564855)) (node (lf 1908841) (lf 909832140035276850) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 9002758786880050085908) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7231862348606289805445) (lf 3375485) (lf 828752495148138532) (lf 7231862348606289805445)) (node (lf 57727112241189) (lf 7084387473004291375120) (lf 1044950569519480914) (lf 57727112241189)) (node (lf 61028197556295) (lf 8265123235300205346880) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135043461982863588) (lf 630578721870413832) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11745239183) (lf 783715955829489692) (lf 801731998506172454) (lf 11745239183)) (node (lf 35737416622121) (lf 102260219002904) (lf 35737416622121) (lf 35737416622121)) (node (lf 104576584825608357357895706) (lf 882810539452432392) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025499227553884) (lf 9002902895471056437256) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12282159251) (lf 1008906383028650038) (lf 111056043720752) (lf 12282159251)) (node (lf 66524279136281) (lf 131951865004060) (lf 66524279136281) (lf 66524279136281)) (node (lf 106994141370981130044981282) (lf 90166329212964) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490065) (lf 882782498147827724) (lf 3490065) (lf 3490065))) (node (node (lf 1319055) (lf 1117012567442522202) (lf 8560280143281303289912) (lf 1319055)) (node (lf 1630403) (lf 9298275998224501112872) (lf 1630403) (lf 1630403)) (node (lf 16712016101) (lf 1098983324787834936) (lf 16712016101) (lf 16712016101)) (node (lf 3260741) (lf 1044916484390125588) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13745036271623) (lf 734172510832263184) (lf 8560090981101837107236) (lf 13745036271623)) (node (lf 57728185999369) (lf 9150512881256066826256) (lf 57728185999369) (lf 57728185999369)) (node (lf 6510223377) (lf 8265123242996786741326) (lf 6510223377) (lf 6510223377)) (node (lf 16577880247) (lf 6567779555349635563528) (lf 16577880247) (lf 16577880247))) (node (node (lf 82209907356971112272592904) (lf 878297596123529256) (lf 909818391442309158) (lf 82209907356971112272592904)) (node (lf 837769598262853778) (lf 136347495596056) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 68725987057755) (lf 860277698176778252) (lf 68725987057755) (lf 68725987057755)) (node (lf 974959) (lf 666609713886167052) (lf 974959) (lf 974959))) (node (node (lf 3959660571) (lf 131954483085370) (lf 134148204101680) (lf 3959660571)) (node (lf 1116998273120780456) (lf 7084333443002902364200) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1876069) (lf 1098983323445657636) (lf 1876069) (lf 1876069)) (node (lf 3522847) (lf 1044912086343876620) (lf 3522847) (lf 3522847))) (node (node (lf 6509830169) (lf 819734300642705424) (lf 990899676335702084) (lf 6509830169)) (node (lf 15503843527) (lf 927837186387722286) (lf 15503843527) (lf 15503843527)) (node (lf 15772246187) (lf 108864469598278) (lf 15772246187) (lf 15772246187)) (node (lf 3293521) (lf 8117396136133673811988) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 90117) (lf 3424597) (lf 7453367392674450538516) (lf 90117)) (node (lf 12953329821) (lf 1008885487810838544) (lf 8560235113882099269700) (lf 12953329821)) (node (lf 15637995717) (lf 131953072963630) (lf 15637995717) (lf 15637995717)) (node (lf 7449731119) (lf 1098987168514957382) (lf 7449731119) (lf 7449731119))) (node (node (lf 9740061028098481635332) (lf 878301992559493136) (lf 828752496758816804) (lf 9740061028098481635332)) (node (lf 128105521160359) (lf 1134986279256752144) (lf 128105521160359) (lf 128105521160359)) (node (lf 102157552558725185994768402) (lf 1135039061318139982) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2039929) (lf 8117306057544056471560) (lf 2039929) (lf 2039929))) (node (node (lf 79724190736521) (lf 864783498371137576) (lf 9002956955159259398182) (lf 79724190736521)) (node (lf 3825623077) (lf 1135024762163740696) (lf 3825623077) (lf 3825623077)) (node (lf 8389369947) (lf 860285394758287372) (lf 8389369947) (lf 8389369947)) (node (lf 2105583) (lf 666609716033650700) (lf 2105583) (lf 2105583))) (node (node (lf 10537361555) (lf 107215269298240) (lf 882803388868755506) (lf 10537361555)) (node (lf 1531963) (lf 9150368779262130241576) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 105014501179430) (lf 7852630117) (lf 7852630117)) (node (lf 3326245) (lf 8560280119092047478796) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1204363) (lf 3490145) (lf 9002920916466635718676) (lf 1204363)) (node (lf 10773348921001831055364) (lf 9297861653864642740240) (lf 1044943972449714246) (lf 10773348921001831055364)) (node (lf 981897982089117834) (lf 1008906378532257846) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17181843688) (lf 14966161488) (lf 17181843688) (lf 17181843688))) (node (node (lf 5033517067) (lf 1116999919636250640) (lf 8117477209723059650596) (lf 5033517067)) (node (lf 10994736874783047434250) (lf 1008892084880637976) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 46734814781461) (lf 9150593984532266614870) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114409) (lf 882780298319101960) (lf 16712114409) (lf 16712114409))) (node (node (lf 12013707411) (lf 878301994572759086) (lf 1044928579286925354) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 9150341751067296202780) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 139103322218653) (lf 76973062479884) (lf 139103322218653) (lf 139103322218653)) (node (lf 8657838145) (lf 747674507178983436) (lf 8657838145) (lf 8657838145))) (node (node (lf 86322065875085) (lf 1008919577168183374) (lf 1098976173398556722) (lf 86322065875085)) (node (lf 1581213) (lf 864783493069537320) (lf 1581213) (lf 1581213)) (node (lf 6912794663) (lf 115455096930352) (lf 6912794663) (lf 6912794663)) (node (lf 3244337) (lf 8117306064141126238228) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630814725) (lf 3277173) (lf 6789149506826970382372) (lf 4630814725)) (node (lf 100617059360903) (lf 7895990169053459496976) (lf 1044950569250865232) (lf 100617059360903)) (node (lf 5436383245) (lf 8043708263219759530048) (lf 5436383245) (lf 5436383245)) (node (lf 68727597867123) (lf 6051162634893771505672) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537246859) (lf 117660831105048) (lf 765703199339659302) (lf 10537246859)) (node (lf 91277957943850287122169870) (lf 1008901980485435416) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804116164807) (lf 107764958093380) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599003) (lf 8117396129536604045320) (lf 16980599003) (lf 16980599003))) (node (node (lf 85771907383428) (lf 1116988376039227438) (lf 891820483057057840) (lf 85771907383428)) (node (lf 9076653869361651826838) (lf 8043645193033766928412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12987084341976450695248) (lf 945860935041040404) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3293443) (lf 801717704855011340) (lf 3293443) (lf 3293443))) (node (node (lf 270359) (lf 138551552344148) (lf 891813886658396216) (lf 270359)) (node (lf 11806492703664705503264) (lf 1080981569588084776) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1621361843598311464) (lf 1044940128856637490) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3522875) (lf 765693305882492948) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9597689991) (lf 3539325) (lf 945846087204601892) (lf 9597689991)) (node (lf 57728185999399) (lf 9150422809263519252496) (lf 1098999263142969436) (lf 57728185999399)) (node (lf 113813078204559) (lf 1117024661869101120) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023543) (lf 6567707497755597504520) (lf 2023543) (lf 2023543))) (node (node (lf 13892706439) (lf 927848736091652124) (lf 828753598149492774) (lf 13892706439)) (node (lf 1369129474381430824) (lf 981890277923356696) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 121510733373595) (lf 105012487913480) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249050869) (lf 1044909887320621064) (lf 17249050869) (lf 17249050869))) (node (node (lf 963870385950048390) (lf 1135014320695902262) (lf 120952453726256) (lf 963870385950048390)) (node (lf 8120639529) (lf 1080981568782778396) (lf 8120639529) (lf 8120639529)) (node (lf 1876131) (lf 891817740586237988) (lf 1876131) (lf 1876131)) (node (lf 3490073) (lf 9002893890470824935436) (lf 3490073) (lf 3490073))) (node (node (lf 1237135) (lf 1117015865977405536) (lf 891820483728162884) (lf 1237135)) (node (lf 5704818693) (lf 837765193840148526) (lf 5704818693) (lf 5704818693)) (node (lf 16175145129) (lf 107764957970500) (lf 16175145129) (lf 16175145129)) (node (lf 3227975) (lf 7305712375291212873748) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 90119) (lf 3490135) (lf 8560172037099036901396) (lf 90119)) (node (lf 15101075617) (lf 6198808649475800924176) (lf 990899677409542212) (lf 15101075617)) (node (lf 15637995657) (lf 1080987067548958766) (lf 15637995657) (lf 15637995657)) (node (lf 16175194287) (lf 990902975072010314) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731907719) (lf 878307490117713936) (lf 9002839860469435924516) (lf 9731907719)) (node (lf 128104447385737) (lf 8265123208911926280208) (lf 128104447385737) (lf 128104447385737)) (node (lf 133605361377491) (lf 1117010363385823316) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872496543863466164280) (lf 747672308155727880) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 79724123619464) (lf 92369916166184) (lf 801734195516145706) (lf 79724123619464)) (node (lf 7852154917) (lf 1117015860944044056) (lf 7852154917) (lf 7852154917)) (node (lf 68725987057749) (lf 882782499154460684) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056383) (lf 666609717912698892) (lf 2056383) (lf 2056383))) (node (node (lf 14698111123) (lf 981891934036115520) (lf 7453376416366379712562) (lf 14698111123)) (node (lf 11585104751532957909018) (lf 8264961092519480180776) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7852564517) (lf 860288695306485802) (lf 7852564517) (lf 7852564517)) (node (lf 3309863) (lf 9003056020057410568204) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3195235) (lf 81371108868116) (lf 1597587)) (node (lf 1368103) (lf 7600815242275805528080) (lf 1044946171204337738) (lf 1368103)) (node (lf 5436432453) (lf 8265123229802647207990) (lf 5436432453) (lf 5436432453)) (node (lf 7718199347) (lf 1098993770618060882) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624254603) (lf 95668450738200) (lf 945846087204864036) (lf 13624254603)) (node (lf 15772016811) (lf 783718697226534936) (lf 15772016811) (lf 15772016811)) (node (lf 64327672045589) (lf 9298276023513268551766) (lf 64327672045589) (lf 64327672045589)) (node (lf 141303956185273) (lf 74774038839304) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013756563) (lf 878307492130979886) (lf 97861903990832) (lf 12013756563)) (node (lf 101717107957927) (lf 7084333436405832597532) (lf 101717107957927) (lf 101717107957927)) (node (lf 138553297944732) (lf 860277698713649172) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050817) (lf 747674511205515276) (lf 17249050817) (lf 17249050817))) (node (node (lf 88521223348365) (lf 1117005968225271886) (lf 9003001997752602951730) (lf 88521223348365)) (node (lf 138551351525532) (lf 9150449844055423057960) (lf 138551351525532) (lf 138551351525532)) (node (lf 15638257831) (lf 12818677808) (lf 15638257831) (lf 15638257831)) (node (lf 3424565) (lf 747678905225494548) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221568645) (lf 3408249) (lf 8560036937906308562980) (lf 13221568645)) (node (lf 8486285992611741450374) (lf 9297942718657935556624) (lf 120953527566416) (lf 8486285992611741450374)) (node (lf 7315628101) (lf 981890277923520576) (lf 7315628101) (lf 7315628101)) (node (lf 66528306045013) (lf 6789032397843495747592) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10537246853) (lf 16107462680) (lf 91264834207782) (lf 10537246853)) (node (lf 131403384971431) (lf 864791188308672536) (lf 131403384971431) (lf 131403384971431)) (node (lf 16711950551) (lf 860277697908342792) (lf 16711950551) (lf 16711950551)) (node (lf 16846250171) (lf 7453367386077380771848) (lf 16846250171) (lf 16846250171))) (node (node (lf 10470203524) (lf 878304194132918326) (lf 990899676335603760) (lf 10470203524)) (node (lf 3825655849) (lf 9298023790048298139676) (lf 3825655849) (lf 3825655849)) (node (lf 12987084341976450596896) (lf 105013293449236) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3211529) (lf 7231952416195958210572) (lf 3211529) (lf 3211529))) (node (node (lf 221199) (lf 131955758227542) (lf 945857082321141816) (lf 221199)) (node (lf 1153027620231119008) (lf 9150566937645734903848) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 132506789404841) (lf 882806688410271800) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440961) (lf 828743699055116308) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208351879) (lf 3441023) (lf 1098968476816900132) (lf 11208351879)) (node (lf 57727649128485) (lf 7896071233846752313360) (lf 57727649128485) (lf 57727649128485)) (node (lf 999912930287337614) (lf 1008919572671791182) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986798647) (lf 666607517010395144) (lf 7986798647) (lf 7986798647))) (node (node (lf 26939175854093) (lf 1008895937198424092) (lf 7748515307749944885286) (lf 26939175854093)) (node (lf 3959873587) (lf 963883575726948376) (lf 3959873587) (lf 3959873587)) (node (lf 8191345281055680184474) (lf 1044909887320743944) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056891) (lf 8560280116893024223240) (lf 1056891) (lf 1056891))) (node (node (lf 10330320810210796666888) (lf 107214866645050) (lf 990907372917112880) (lf 10330320810210796666888)) (node (lf 66524816023577) (lf 9298140883638609985564) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892515) (lf 90166329475108) (lf 1892515) (lf 1892515)) (node (lf 3440925) (lf 7748542315054057996300) (lf 3440925) (lf 3440925))) (node (node (lf 1318945) (lf 136355549569144) (lf 909834882237677636) (lf 1318945)) (node (lf 1630279) (lf 7600923345159537033262) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 1044942878508122180) (lf 7315742795) (lf 7315742795)) (node (lf 3359055) (lf 8560090972305744085012) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 7748524305053594992660) (lf 1138821)) (node (lf 319523) (lf 7084252365015470014480) (lf 1098986069003436100) (lf 319523)) (node (lf 1908873) (lf 9298276001523035996206) (lf 1908873) (lf 1908873)) (node (lf 16040911023) (lf 111057922941002) (lf 16040911023) (lf 16040911023))) (node (node (lf 11342520453) (lf 107212048072720) (lf 8117450188125295378468) (lf 11342520453)) (node (lf 1044928033423917192) (lf 1117024658647875600) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1089990970954113218) (lf 1117015860944044116) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130805) (lf 7453232278088559411208) (lf 16712130805) (lf 16712130805))) (node (node (lf 1204243) (lf 1008898686447255592) (lf 828755795293700138) (lf 1204243)) (node (lf 7852204053) (lf 6420223628153316507676) (lf 7852204053) (lf 7852204053)) (node (lf 68725987057693) (lf 76972189941772) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958079) (lf 6789140486433576091660) (lf 1958079) (lf 1958079))) (node (node (lf 8043618171440365453450) (lf 131954483134528) (lf 9002902918560800620594) (lf 8043618171440365453450)) (node (lf 16845856947) (lf 7084387486198430908456) (lf 16845856947) (lf 16845856947)) (node (lf 15638241445) (lf 105014769844266) (lf 15638241445) (lf 15638241445)) (node (lf 3244331) (lf 738671705970737172) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409359877) (lf 3211625) (lf 9002956945263654748180) (lf 1409359877)) (node (lf 88859811120685952419553314) (lf 1080956279209656336) (lf 945866979670638666) (lf 88859811120685952419553314)) (node (lf 6241738821) (lf 1135039059707527222) (lf 6241738821) (lf 6241738821)) (node (lf 16443662515) (lf 122610311331932) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624369291) (lf 107214866432024) (lf 1098968476817162276) (lf 13624369291)) (node (lf 1400997) (lf 92364614205464) (lf 1400997) (lf 1400997)) (node (lf 1761367) (lf 1117024663613931610) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 801715505831755784) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 95668451049518) (lf 882806686598234160) (lf 1220629)) (node (lf 135802102669479) (lf 1080959578549895196) (lf 135802102669479) (lf 135802102669479)) (node (lf 778331) (lf 860285395295158292) (lf 778331) (lf 778331)) (node (lf 17248952545) (lf 882782497342357516) (lf 17248952545) (lf 17248952545))) (node (node (lf 121506840682637) (lf 117660831105108) (lf 7305793459875714990136) (lf 121506840682637)) (node (lf 516143) (lf 9150512894450206359592) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 882810542271004722) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 747678907372978196) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074183301) (lf 3539321) (lf 8117333094534983532580) (lf 11074183301)) (node (lf 26940786663461) (lf 1080963975791165456) (lf 134148204101712) (lf 26940786663461)) (node (lf 1695823) (lf 8043744292016778559552) (lf 1695823) (lf 1695823)) (node (lf 139104933028083) (lf 630578719991365640) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301985295) (lf 138551552344088) (lf 1098969576328527910) (lf 5301985295)) (node (lf 1071961176664260750) (lf 131953609588760) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1794139) (lf 74773166424072) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 8560172030501967134728) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691175955) (lf 107214598209590) (lf 108857020432432) (lf 3691175955)) (node (lf 35737953558553) (lf 963856087936303132) (lf 35737953558553) (lf 35737953558553)) (node (lf 843877) (lf 860278799299035172) (lf 843877) (lf 843877)) (node (lf 3178765) (lf 8560117989505461846028) (lf 3178765) (lf 3178765))) (node (node (lf 86441664369572614215221262) (lf 1008926176385433690) (lf 1098979471933440056) (lf 86441664369572614215221262)) (node (lf 614467) (lf 9298167911833444024360) (lf 614467) (lf 614467)) (node (lf 136905372803301) (lf 945860937456959544) (lf 136905372803301) (lf 136905372803301)) (node (lf 3547567) (lf 81369229557780) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 123156241842243) (lf 7453286336677250744356) (lf 13356032135)) (node (lf 31339370061833) (lf 9298023783451228373008) (lf 31339370061833) (lf 31339370061833)) (node (lf 6510223439) (lf 1080981572138221646) (lf 6510223439) (lf 6510223439)) (node (lf 16712130775) (lf 9002677715489687502856) (lf 16712130775) (lf 16712130775))) (node (node (lf 44533509398541) (lf 1116999920441557020) (lf 891803991053746214) (lf 44533509398541)) (node (lf 133603213631667) (lf 117653516222488) (lf 133603213631667) (lf 133603213631667)) (node (lf 1810525) (lf 1098953083654496264) (lf 1810525) (lf 1810525)) (node (lf 1007735) (lf 9003056017858387312648) (lf 1007735) (lf 1007735))) (node (node (lf 10330428900450345582600) (lf 1008913531397734458) (lf 1098999263142838320) (lf 10330428900450345582600)) (node (lf 136901614297257) (lf 1135039057962696732) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990851) (lf 1044925280483532836) (lf 1990851) (lf 1990851)) (node (lf 3408159) (lf 9002920912068589207564) (lf 3408159) (lf 3408159))) (node (node (lf 6509830173) (lf 702640708586242064) (lf 909834884116725828) (lf 6509830173)) (node (lf 12027736546106338197510) (lf 1080969475362652206) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943787) (lf 1098986074036666436) (lf 16040943787) (lf 16040943787)) (node (lf 3178833) (lf 7305739396888977145876) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 7748542319452104507412) (lf 1138823)) (node (lf 1368227) (lf 8043483056850111528976) (lf 108858899562566) (lf 1368227)) (node (lf 5302214667) (lf 1080969475899523126) (lf 5302214667) (lf 5302214667)) (node (lf 140753663541480) (lf 122610311200848) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1812045835) (lf 1008913528579162128) (lf 891802891542118436) (lf 1812045835)) (node (lf 1400875) (lf 783712100156669976) (lf 1400875) (lf 1400875)) (node (lf 51132995625029) (lf 8265123247394833252438) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130745) (lf 9002758780282980319240) (lf 16712130745) (lf 16712130745))) (node (node (lf 5570256915) (lf 1116999921246863400) (lf 990885382684540970) (lf 5570256915)) (node (lf 1387172460663029780) (lf 756690504942682140) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 8389369885) (lf 1004423672578670604) (lf 8389369885) (lf 8389369885)) (node (lf 8658067553) (lf 8117306059743079727116) (lf 8658067553) (lf 8658067553))) (node (node (lf 10478164982626875818004) (lf 1135014321366990912) (lf 945853783786258482) (lf 10478164982626875818004)) (node (lf 16980123835) (lf 1080966176425066536) (lf 16980123835) (lf 16980123835)) (node (lf 1099005867796758692) (lf 107764957872176) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3457327) (lf 7305649324896429572116) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2483134469) (lf 3244397) (lf 9003056024455457079316) (lf 2483134469)) (node (lf 96218610196615) (lf 6862972500923845558288) (lf 9003002010946742485066) (lf 96218610196615)) (node (lf 6241738765) (lf 9150566947541339553850) (lf 6241738765) (lf 6241738765)) (node (lf 16846315699) (lf 1099005860212703327) (lf 16846315699) (lf 16846315699))) (node (node (lf 1946296333) (lf 5637431320) (lf 9003001990056021557284) (lf 1946296333)) (node (lf 11409850508) (lf 1134999473395925016) (lf 11409850508) (lf 11409850508)) (node (lf 16577650899) (lf 105012756471820) (lf 16577650899) (lf 16577650899)) (node (lf 8389615675) (lf 9002812823478508863496) (lf 8389615675) (lf 8389615675))) (node (node (lf 5704458261) (lf 1008901984982138926) (lf 990893079265738800) (lf 5704458261)) (node (lf 135801968320663) (lf 1080966175619760156) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827035) (lf 909832138022010900) (lf 1827035) (lf 1827035)) (node (lf 3187075) (lf 1044912086343614476) (lf 3187075) (lf 3187075))) (node (node (lf 14832345237) (lf 16106815523) (lf 8117450199120411656248) (lf 14832345237)) (node (lf 1564847) (lf 131952670310440) (lf 1564847) (lf 1564847)) (node (lf 1621361843598311524) (lf 97862910869554) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3391803) (lf 765693303735009300) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1105927) (lf 3391869) (lf 882795691481890852) (lf 1105927)) (node (lf 31339370061863) (lf 837748701165731856) (lf 9003056058540317540434) (lf 31339370061863)) (node (lf 43435743043599) (lf 1080983770221985856) (lf 43435743043599) (lf 43435743043599)) (node (lf 138555110105330) (lf 9002641686692668473352) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 13892722831) (lf 878297595318222876) (lf 9002812839971183280166) (lf 13892722831)) (node (lf 26941189333009) (lf 131953878056984) (lf 26941189333009) (lf 26941189333009)) (node (lf 121510733439179) (lf 882780300131205128) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245789) (lf 909801896888844296) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642899) (lf 1008913531129298998) (lf 990902974870536240) (lf 14429642899)) (node (lf 4362543145) (lf 1116978477548601372) (lf 4362543145) (lf 4362543145)) (node (lf 1892581) (lf 860285396368900132) (lf 1892581) (lf 1892581)) (node (lf 3375385) (lf 7748515293456293724172) (lf 3375385) (lf 3375385))) (node (node (lf 1564833) (lf 1135026965952036954) (lf 990893080339775544) (lf 1564833)) (node (lf 1663171) (lf 7084369475098456277038) (lf 1663171) (lf 1663171)) (node (lf 136904835899561) (lf 891820491177246788) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293509) (lf 81371108605972) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13745036271621) (lf 878287698908119056) (lf 801730900873592868) (lf 13745036271621)) (node (lf 101716168335525) (lf 963849490866536464) (lf 101716168335525) (lf 101716168335525)) (node (lf 1513262256791076880) (lf 1080987069696442446) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16577781975) (lf 6789140484234552836104) (lf 16577781975) (lf 16577781975))) (node (node (lf 82209907429028706310520840) (lf 878301994170105896) (lf 9002920926362240368678) (lf 82209907429028706310520840)) (node (lf 1089973376620322978) (lf 138546787287064) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53332555816989) (lf 738667311078342668) (lf 53332555816989) (lf 53332555816989)) (node (lf 974943) (lf 6567707499954620760076) (lf 974943) (lf 974943))) (node (node (lf 6107144219) (lf 1116999922454822970) (lf 7231952437086679138354) (lf 6107144219)) (node (lf 136352328261814) (lf 783718699776720936) (lf 136352328261814) (lf 136352328261814)) (node (lf 7315726437) (lf 1098968476817285156) (lf 7315726437) (lf 7315726437)) (node (lf 3178789) (lf 76973062357004) (lf 3178789) (lf 3178789))) (node (node (lf 4362346513) (lf 837748699420622864) (lf 1044942872669454404) (lf 4362346513)) (node (lf 14430036103) (lf 8265069182209072152622) (lf 14430036103) (lf 14430036103)) (node (lf 1126030764498567338) (lf 108858027147334) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3162451) (lf 8560117993903508357140) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 155653) (lf 3359063) (lf 882786896194338836) (lf 155653)) (node (lf 15100813469) (lf 131951059206160) (lf 945863681135755332) (lf 15100813469)) (node (lf 13356277897) (lf 1116988373153251374) (lf 13356277897) (lf 13356277897)) (node (lf 16175194347) (lf 111057050402890) (lf 16175194347) (lf 16175194347))) (node (node (lf 9740061028098951421958) (lf 837759150552727568) (lf 8117396144929766834212) (lf 9740061028098951421958)) (node (lf 128104447402121) (lf 1080981567977472016) (lf 128104447402121) (lf 128104447402121)) (node (lf 102158438002440724053245970) (lf 981902372551442516) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528306077753) (lf 8560027915313891016712) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88520417976457) (lf 864783491928686632) (lf 9003001991155533185062) (lf 88520417976457)) (node (lf 3825623061) (lf 1008926169741606936) (lf 3825623061) (lf 3825623061)) (node (lf 6241869853) (lf 801717705861644300) (lf 6241869853) (lf 6241869853)) (node (lf 2105535) (lf 7748299120674179547148) (lf 2105535) (lf 2105535))) (node (node (lf 10537361547) (lf 963875884313002048) (lf 8560172053591711318066) (lf 10537361547)) (node (lf 32439015923739) (lf 9297942731852075089960) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315693637) (lf 105014501408806) (lf 7315693637) (lf 7315693637)) (node (lf 3162407) (lf 990868891083964428) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3514795) (lf 945837291111841812) (lf 1335435)) (node (lf 11342749829) (lf 6715371526736136437776) (lf 1098987168515063878) (lf 11342749829)) (node (lf 1053955576127045770) (lf 131953609834550) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1990771) (lf 134148203995216) (lf 1990771) (lf 1990771))) (node (node (lf 9597722763) (lf 1134996725959720976) (lf 8560199067492894195748) (lf 9597722763)) (node (lf 10994736881380117200906) (lf 131951864545304) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327135158293) (lf 9298167937122211463254) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641238713) (lf 74772159791112) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14161191059) (lf 837765199141748782) (lf 1098971775352274986) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 9297915703657241051164) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138553499295962) (lf 122604942622732) (lf 138553499295962) (lf 138553499295962)) (node (lf 17249050873) (lf 7231871351402665394188) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537361557) (lf 1008919579315667022) (lf 9002956961756329164850) (lf 10537361557)) (node (lf 2072769) (lf 7896071247040891846696) (lf 2072769) (lf 2072769)) (node (lf 16040927463) (lf 120959097602096) (lf 16040927463) (lf 16040927463)) (node (lf 3309873) (lf 8560027921910960783380) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9463472261) (lf 3309941) (lf 7231871364596804927524) (lf 9463472261)) (node (lf 127005875364007) (lf 8264925050528321617936) (lf 115455969345616) (lf 127005875364007)) (node (lf 7315628113) (lf 8265069192104676802624) (lf 7315628113) (lf 7315628113)) (node (lf 66528306159701) (lf 6124949611188743929864) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 86321394720901) (lf 119859854393368) (lf 801731996492890150) (lf 86321394720901)) (node (lf 91277957943850287122137102) (lf 131953072652312) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 135804116164759) (lf 12818677855) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846315739) (lf 8560117987306438590472) (lf 16846315739) (lf 16846315739))) (node (node (lf 10470203538) (lf 1116999921649516590) (lf 909834881834975280) (lf 10470203538)) (node (lf 9076653868811560468630) (lf 8265006121918684200988) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12986944728738600452128) (lf 990896931314827284) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326211) (lf 8560090967907697573900) (lf 3326211) (lf 3326211))) (node (node (lf 270351) (lf 981902379597906006) (lf 891813888537444408) (lf 270351)) (node (lf 96718788228421268019740704) (lf 9150548923247225389096) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1621361843598295080) (lf 105015306715186) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3350935) (lf 765693307761541140) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3359103) (lf 990882084149395492) (lf 10134560903)) (node (lf 57727112241161) (lf 9297996761853464100880) (lf 1099005860212736104) (lf 57727112241161)) (node (lf 131405532717199) (lf 1135039060378615872) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121147479) (lf 6789068426640514777096) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892968591) (lf 107212853379100) (lf 9002839861568947552294) (lf 13892968591)) (node (lf 1369121227842846736) (lf 1008911876090232856) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 138003542139035) (lf 74773166686216) (lf 138003542139035) (lf 138003542139035)) (node (lf 17249050845) (lf 74774039101448) (lf 17249050845) (lf 17249050845))) (node (node (lf 31337759301653) (lf 864793393975787578) (lf 127550328799280) (lf 31337759301653)) (node (lf 8120639513) (lf 9150548916650155622428) (lf 8120639513) (lf 8120639513)) (node (lf 1925351) (lf 891802892548751396) (lf 1925351) (lf 1925351)) (node (lf 3244315) (lf 891789697402585100) (lf 3244315) (lf 3244315))) (node (node (lf 1564815) (lf 1135030262339436640) (lf 8117459212916736180292) (lf 1564815)) (node (lf 11953940565910645915652) (lf 1080966176827719726) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712016041) (lf 107758515519556) (lf 16712016041) (lf 16712016041)) (node (lf 3260743) (lf 801722102901522452) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155655) (lf 3359067) (lf 882786898073387028) (lf 155655)) (node (lf 1008911880453062800) (lf 6420169578360718196752) (lf 9003002007648207601732) (lf 1008911880453062800)) (node (lf 1908933) (lf 9150593962542034059310) (lf 1908933) (lf 1908933)) (node (lf 16040943823) (lf 1004423676739420234) (lf 16040943823) (lf 16040943823))) (node (node (lf 11342520455) (lf 927831143100301328) (lf 7453367401470543560740) (lf 11342520455)) (node (lf 128105521160329) (lf 1080987065535692816) (lf 128105521160329) (lf 128105521160329)) (node (lf 120410953375891) (lf 1008926169741606996) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872528070710259417144) (lf 6567788562548890320904) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 87970662170764) (lf 107213658685480) (lf 9002812842170206535722) (lf 87970662170764)) (node (lf 7852154901) (lf 136355548954648) (lf 7852154901) (lf 7852154901)) (node (lf 53332555767837) (lf 891817738975625228) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023663) (lf 9002677717688710758412) (lf 2023663) (lf 2023663))) (node (node (lf 12550627467) (lf 1008911880586788928) (lf 891810588123512882) (lf 12550627467)) (node (lf 11585104751532957843482) (lf 1080963977401778216) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6778560549) (lf 882810541734133802) (lf 6778560549) (lf 6778560549)) (node (lf 3326247) (lf 1098955282677858316) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7158066364012550996100) (lf 3309923) (lf 1098959680724140052) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 756683907872915472) (lf 111057922818122) (lf 30239724216359)) (node (lf 6241787979) (lf 1080987068085829686) (lf 6241787979) (lf 6241787979)) (node (lf 16577896691) (lf 1044956066809110620) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476787339) (lf 107214061027352) (lf 990882084149657636) (lf 11476787339)) (node (lf 12550758539) (lf 819747494782369816) (lf 12550758539) (lf 12550758539)) (node (lf 64327135043605) (lf 1080987070501748826) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249018041) (lf 1098953083654111240) (lf 17249018041) (lf 17249018041))) (node (node (lf 14161240211) (lf 927837191689322542) (lf 1044932977064558640) (lf 14161240211)) (node (lf 101717107957911) (lf 783712102706954268) (lf 101717107957911) (lf 101717107957911)) (node (lf 138553499295900) (lf 860278798225293332) (lf 138553499295900) (lf 138553499295900)) (node (lf 17249018097) (lf 765688907835981836) (lf 17249018097) (lf 17249018097))) (node (node (lf 10805813397) (lf 1117005970372755534) (lf 1044932977333436466) (lf 10805813397)) (node (lf 532543) (lf 9298023796645367906344) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 7248535600) (lf 16040911047) (lf 16040911047)) (node (lf 3506485) (lf 6567788569145960087572) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10000375941) (lf 3424633) (lf 9002758795676143108132) (lf 10000375941)) (node (lf 8486322021408760414342) (lf 7084369458605781860368) (lf 1098999263142838352) (lf 8486322021408760414342)) (node (lf 6241689613) (lf 1008911876090396736) (lf 6241689613) (lf 6241689613)) (node (lf 8121131093) (lf 7231754255613330292744) (lf 8121131093) (lf 8121131093))) (node (node (lf 702640716170477700) (lf 16107724824) (lf 990883183661023270) (lf 702640716170477700)) (node (lf 131403384938639) (lf 927841584031383576) (lf 131403384938639) (lf 131403384938639)) (node (lf 2040023) (lf 738665112055087112) (lf 2040023) (lf 2040023)) (node (lf 16846119099) (lf 882780299124572168) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237015) (lf 864791194952532022) (lf 1044942872669356080) (lf 1237015)) (node (lf 3825655833) (lf 7896134290838605381660) (lf 3825655833) (lf 3825655833)) (node (lf 17248821469) (lf 81371108990996) (lf 17248821469) (lf 17248821469)) (node (lf 3227913) (lf 7453313345080875483148) (lf 3227913) (lf 3227913))) (node (node (lf 778267) (lf 1117010368419266646) (lf 990893079265935416) (lf 778267)) (node (lf 1597507) (lf 9298140890235679752232) (lf 1597507) (lf 1597507)) (node (lf 16712016103) (lf 891817741928415288) (lf 16712016103) (lf 16712016103)) (node (lf 3473729) (lf 882786895388868628) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355835527) (lf 3473791) (lf 6789203550022498926628) (lf 13355835527)) (node (lf 31338833158153) (lf 8265006115321614434320) (lf 31338833158153) (lf 31338833158153)) (node (lf 1071978770998050958) (lf 131955220447310) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986667575) (lf 7748299118475156291592) (lf 7986667575) (lf 7986667575))) (node (node (lf 26939175854089) (lf 1008913529384468508) (lf 8560172046994641551398) (lf 26939175854089)) (node (lf 3691405331) (lf 1008919572671741976) (lf 3691405331) (lf 3691405331)) (node (lf 9224371956933029675162) (lf 105012488142856) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056887) (lf 990866692060708872) (lf 1056887) (lf 1056887))) (node (node (lf 10330428900450345598996) (lf 963877535123947578) (lf 1098993765584617520) (lf 10330428900450345598996)) (node (lf 66524279021593) (lf 1080987066340999196) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990891) (lf 945860936114782244) (lf 1990891) (lf 1990891)) (node (lf 3490077) (lf 8117477196528920117260) (lf 3490077) (lf 3490077))) (node (node (lf 2214830105) (lf 138554572562556) (lf 7748542345840383574084) (lf 2214830105)) (node (lf 56630687948871) (lf 864786791604420654) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742763) (lf 1044942872669577284) (lf 7315742763) (lf 7315742763)) (node (lf 3408207) (lf 801722104780570644) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 891794097328144404) (lf 1204357)) (node (lf 352291) (lf 7600761199080276983824) (lf 7748542346939895201862) (lf 352291)) (node (lf 127556637982856) (lf 7600923349557583544374) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040714415) (lf 122609103372362) (lf 16040714415) (lf 16040714415))) (node (node (lf 11342585993) (lf 963859940119330832) (lf 8560172045895129923620) (lf 11342585993)) (node (lf 8560118005452542083208) (lf 1135039057157390352) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 981902380672499858) (lf 1135030259721961556) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905775554745) (lf 8117315064743311228936) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1812111379) (lf 1008913530189774888) (lf 828755797172748330) (lf 1812111379)) (node (lf 7852040213) (lf 6715371533333206204444) (lf 7852040213) (lf 7852040213)) (node (lf 8389369941) (lf 122604942393356) (lf 8389369941) (lf 8389369941)) (node (lf 9445859000902036996286) (lf 7231862344203410636812) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1286173) (lf 1116998271643877440) (lf 909824986633027634) (lf 1286173)) (node (lf 16845856939) (lf 837761895305265192) (lf 16845856939) (lf 16845856939)) (node (lf 16443547845) (lf 1098983323848310826) (lf 16443547845) (lf 16443547845)) (node (lf 3309867) (lf 6567779561946705330196) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483101701) (lf 3309929) (lf 990873289130475540) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 9150341744470226436112) (lf 9002956974950468698186) (lf 88859811084653856798556166)) (node (lf 7315480645) (lf 1080969476167958586) (lf 7315480645) (lf 7315480645)) (node (lf 16577880275) (lf 127556167499880) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624500363) (lf 105564055535640) (lf 9002956954059747770404) (lf 13624500363)) (node (lf 11476967565) (lf 1008898681950502936) (lf 11476967565) (lf 11476967565)) (node (lf 12618104422856248672278) (lf 1117024664016584800) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615731) (lf 8117369107938839773192) (lf 8389615731) (lf 8389615731))) (node (node (lf 1946361877) (lf 107214061338670) (lf 891813885987192880) (lf 1946361877)) (node (lf 135802102669463) (lf 9150368772665060474908) (lf 135802102669463) (lf 135802102669463)) (node (lf 778327) (lf 828743701672427540) (lf 778327) (lf 778327)) (node (lf 17248952513) (lf 891789696731316236) (lf 17248952513) (lf 17248952513))) (node (node (lf 14832378013) (lf 119859854393428) (lf 7453367412465659838520) (lf 14832378013)) (node (lf 1581247) (lf 963862685006069800) (lf 1581247) (lf 1581247)) (node (lf 15503777959) (lf 882803389875388466) (lf 15503777959) (lf 15503777959)) (node (lf 3506487) (lf 7748380189865518874644) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 9002776810074652622884) (lf 13221666949)) (node (lf 31338833174565) (lf 9150404794865009737744) (lf 990907373990936658) (lf 31338833174565)) (node (lf 44535523139655) (lf 8265105220901695832128) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104933028069) (lf 8117197971152999383048) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731956875) (lf 756694358065217564) (lf 6789203551122010554406) (lf 9731956875)) (node (lf 1071961176664227982) (lf 1116992771199516696) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 104575551798932480008470554) (lf 860285394489851912) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852675792889672658419804) (lf 882780301003620360) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3691175943) (lf 963877534855512118) (lf 108858899480624) (lf 3691175943)) (node (lf 66524816023607) (lf 981870486714220572) (lf 66524816023607) (lf 66524816023607)) (node (lf 942181) (lf 860280998322323492) (lf 942181) (lf 942181)) (node (lf 3408145) (lf 828739304498331660) (lf 3408145) (lf 3408145))) (node (node (lf 1319067) (lf 131956026400858) (lf 8117513249515194957880) (lf 1319067)) (node (lf 680003) (lf 1117024660258488360) (lf 680003) (lf 680003)) (node (lf 16175145189) (lf 1044940129259290680) (lf 16175145189) (lf 16175145189)) (node (lf 3178821) (lf 945837291111579668) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7305658333200028598407) (lf 89619861536784) (lf 801730898994544676) (lf 7305658333200028598407)) (node (lf 57728186064937) (lf 927820693713305616) (lf 57728186064937) (lf 57728186064937)) (node (lf 5436465169) (lf 9150548944137946316878) (lf 5436465169) (lf 5436465169)) (node (lf 16712130743) (lf 6125057697579801018376) (lf 16712130743) (lf 16712130743))) (node (node (lf 44533509398537) (lf 1135014318951071772) (lf 891803992932794406) (lf 44533509398537)) (node (lf 133602945163411) (lf 123151745450008) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332555817045) (lf 860268902083624972) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007727) (lf 1098953083654602760) (lf 1007727) (lf 1007727))) (node (node (lf 1269787) (lf 131953878917178) (lf 127550597431344) (lf 1269787)) (node (lf 136902151184553) (lf 6715398561528040243240) (lf 136902151184553) (lf 136902151184553)) (node (lf 1990819) (lf 105014367191076) (lf 1990819) (lf 1990819)) (node (lf 3440927) (lf 945832893065330700) (lf 3440927) (lf 3440927))) (node (node (lf 2214797329) (lf 756683904919994384) (lf 9002920942854914785348) (lf 2214797329)) (node (lf 12027736550504384708614) (lf 9150449847353957941294) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250187) (lf 1098986069003329604) (lf 16846250187) (lf 16846250187)) (node (lf 3211601) (lf 828743700665794580) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 8117477200926966628372) (lf 1204359)) (node (lf 1400995) (lf 8264843985735028801552) (lf 1098987168514834502) (lf 1400995)) (node (lf 129207314800843) (lf 9150449851752004452406) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175186152) (lf 127556167467088) (lf 16175186152) (lf 16175186152))) (node (node (lf 2885787659) (lf 131952335257616) (lf 8117459195324550135844) (lf 2885787659)) (node (lf 32438747488267) (lf 864776894657298456) (lf 32438747488267) (lf 32438747488267)) (node (lf 64327672045651) (lf 1080983771698380886) (lf 64327672045651) (lf 64327672045651)) (node (lf 141303956283625) (lf 6567806576947399835656) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5570453523) (lf 1134999476013858856) (lf 93465736773674) (lf 5570453523)) (node (lf 1499191) (lf 7895963154052764991516) (lf 1499191) (lf 1499191)) (node (lf 139103322218715) (lf 1044940126306500620) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067521) (lf 8560027917512914272268) (lf 8658067521) (lf 8658067521))) (node (node (lf 10478164982626875817996) (lf 113260637093966) (lf 990889780731052082) (lf 10478164982626875817996)) (node (lf 1532061) (lf 9150422822457658785832) (lf 1532061) (lf 1532061)) (node (lf 1892455) (lf 107758515421232) (lf 1892455) (lf 1892455)) (node (lf 3506479) (lf 7453223277486374420500) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630618117) (lf 3342701) (lf 1098959680724369428) (lf 4630618117)) (node (lf 127005338443943) (lf 7084333429808762830864) (lf 1044946171472969802) (lf 127005338443943)) (node (lf 7315480589) (lf 1080987068354265146) (lf 7315480589) (lf 7315480589)) (node (lf 16309182643) (lf 134153237332076) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887580933094851559428) (lf 5637693464) (lf 1044925280752042020) (lf 9887580933094851559428)) (node (lf 1433647) (lf 837765192095219736) (lf 1433647) (lf 1433647)) (node (lf 14430134423) (lf 105013293342740) (lf 14430134423) (lf 14430134423)) (node (lf 8255135803) (lf 7231952413996934955016) (lf 8255135803) (lf 8255135803))) (node (node (lf 1946329093) (lf 1008913530592428078) (lf 1044936275599491120) (lf 1946329093)) (node (lf 7010591510958326464662) (lf 7600923335263932383260) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827031) (lf 909808494965243924) (lf 1827031) (lf 1827031)) (node (lf 3219847) (lf 76973062094860) (lf 3219847) (lf 3219847))) (node (node (lf 14832345229) (lf 16106815555) (lf 8560172056890246201400) (lf 14832345229)) (node (lf 1581121) (lf 1116985074618368040) (lf 1581121) (lf 1581121)) (node (lf 13282196222757368004648) (lf 945860937054306354) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3440955) (lf 6567806583544469602324) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 891802890870849572) (lf 2617319431)) (node (lf 26940786663433) (lf 7896044212248988041232) (lf 1098993765584830546) (lf 26940786663433)) (node (lf 100949364644900102929465358) (lf 9150566950839874437184) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136355885498596) (lf 6051198663690790535176) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 11745222795) (lf 878301993364799516) (lf 7231952430489609371686) (lf 11745222795)) (node (lf 35737416622097) (lf 1116994970222805016) (lf 35737416622097) (lf 35737416622097)) (node (lf 138003542139091) (lf 891817738707189768) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599029) (lf 909801898767892488) (lf 16980599029) (lf 16980599029))) (node (node (lf 12282159239) (lf 131953610481718) (lf 111057922768944) (lf 12282159239)) (node (lf 4362543129) (lf 1134992876326518812) (lf 4362543129) (lf 4362543129)) (node (lf 1925349) (lf 860288694903832612) (lf 1925349) (lf 1925349)) (node (lf 3408153) (lf 8117450174931155845132) (lf 3408153) (lf 3408153))) (node (node (lf 1269911) (lf 131956429054048) (lf 9003002001051137835064) (lf 1269911)) (node (lf 1728707) (lf 819750795330633774) (lf 1728707) (lf 1728707)) (node (lf 15638241449) (lf 891820484734795844) (lf 15638241449) (lf 15638241449)) (node (lf 3342661) (lf 1098959680723877908) (lf 3342661) (lf 3342661)))) (node (node (node (lf 22541666230281) (lf 756694357259911184) (lf 9002812838871671652388) (lf 22541666230281)) (node (lf 92919941079177) (lf 1008885487811330064) (lf 92919941079177) (lf 92919941079177)) (node (lf 1728595) (lf 9150593980134220103758) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 7231862342004387381256) (lf 16577781943) (lf 16577781943))) (node (node (lf 82209907429036952849072140) (lf 837761900606865448) (lf 1044926379995037734) (lf 82209907429036952849072140)) (node (lf 1089971177395601554) (lf 981902372551442456) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6241869909) (lf 860278797688422412) (lf 6241869909) (lf 6241869909)) (node (lf 115457138689183988937637950) (lf 7231790286609372577804) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107127819) (lf 1135014320964337722) (lf 828760193340211250) (lf 6107127819)) (node (lf 136351858475176) (lf 7895990182247599030312) (lf 136351858475176) (lf 136351858475176)) (node (lf 7852597349) (lf 860285396503117862) (lf 7852597349) (lf 7852597349)) (node (lf 3195173) (lf 1098955282677628940) (lf 3195173) (lf 3195173))) (node (node (lf 6509830161) (lf 864770297587499024) (lf 107759387934788) (lf 6509830161)) (node (lf 127008023109831) (lf 1080977171944161326) (lf 127008023109831) (lf 127008023109831)) (node (lf 1639378441399517284) (lf 1044943972181205062) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3195219) (lf 828743702544842772) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 286725) (lf 3408215) (lf 7748515297854340235284) (lf 286725)) (node (lf 12953329809) (lf 1116971880478343184) (lf 9002956971651933814852) (lf 12953329809)) (node (lf 1908935) (lf 1135002771931168814) (lf 1908935) (lf 1908935)) (node (lf 16175194343) (lf 122609103142986) (lf 16175194343) (lf 16175194343))) (node (node (lf 9740061028098951421956) (lf 864770297587589136) (lf 8560118002699601379364) (lf 9740061028098951421956)) (node (lf 101716168319113) (lf 9150548910053085855760) (lf 101716168319113) (lf 101716168319113)) (node (lf 102158438020455122562727954) (lf 1008923970718318676) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710259515496) (lf 738665112927502344) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 720655664502898824) (lf 878307491728326696) (lf 1044926380263669798) (lf 720655664502898824)) (node (lf 7852204083) (lf 131956025802776) (lf 7852204083) (lf 7852204083)) (node (lf 68725718605853) (lf 860288693293219852) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 8117234002149041668108) (lf 2056439) (lf 2056439))) (node (node (lf 14698127515) (lf 963877535526600768) (lf 882803390747803698) (lf 14698127515)) (node (lf 11584834533905444192282) (lf 7084369471799921393704) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7315693605) (lf 1098983323579875366) (lf 7315693605) (lf 7315693605)) (node (lf 3211559) (lf 9003001976861882023948) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3539297) (lf 990873288056635412) (lf 1597579)) (node (lf 15369314469) (lf 6862945479326081286160) (lf 945866977925791818) (lf 15369314469)) (node (lf 1053962173196812426) (lf 8265105215404137693238) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7852679251) (lf 1044950569250971730) (lf 7852679251) (lf 7852679251))) (node (node (lf 10403029131) (lf 107212852920344) (lf 909817291930681380) (lf 10403029131)) (node (lf 12550791339) (lf 1116978477548142616) (lf 12550791339) (lf 12550791339)) (node (lf 64327672045637) (lf 1117024663345496150) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712114361) (lf 990866690986606600) (lf 16712114361) (lf 16712114361))) (node (node (lf 12013723795) (lf 878304193596047406) (lf 828760191729549360) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 6715398554930970476572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123160135155868) (lf 1098983321835044876) (lf 123160135155868) (lf 123160135155868)) (node (lf 17249050865) (lf 747674509326467084) (lf 17249050865) (lf 17249050865))) (node (node (lf 10537361549) (lf 131955221094478) (lf 8560280139982768406578) (lf 10537361549)) (node (lf 16980123805) (lf 8265006128515753967656) (lf 16980123805) (lf 16980123805)) (node (lf 16577798375) (lf 120952655151152) (lf 16577798375) (lf 16577798375)) (node (lf 3375413) (lf 738671709997269012) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 747687703466000420) (lf 10000343173)) (node (lf 6715398561535624495238) (lf 1080959577744588816) (lf 1098993765584617552) (lf 6715398561535624495238)) (node (lf 6241787917) (lf 1080977173152120896) (lf 6241787917) (lf 6241787917)) (node (lf 68727597867093) (lf 630578717843881992) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731940485) (lf 123156241842200) (lf 828753594659766310) (lf 9731940485)) (node (lf 91277957943849737030778894) (lf 1116988373152940056) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9076798001593970114710) (lf 860264503768612872) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315707) (lf 828737105475076104) (lf 16846315707) (lf 16846315707))) (node (node (lf 10000416900) (lf 1135002774548742190) (lf 107757508788272) (lf 10000416900)) (node (lf 1515577) (lf 1080969474154692636) (lf 1515577) (lf 1515577)) (node (lf 12987084341976450695200) (lf 990873288258060308) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3350935) (lf 801717706734059532) (lf 3350935) (lf 3350935))) (node (node (lf 778273) (lf 1008923975214694486) (lf 909828285167910968) (lf 778273)) (node (lf 12953526433) (lf 9298122875837170237480) (lf 12953526433) (lf 12953526433)) (node (lf 136905372803303) (lf 1098983324385181746) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375425) (lf 9002776801278559600660) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208302727) (lf 3383707) (lf 1044925280483147812) (lf 11208302727)) (node (lf 31339370061861) (lf 7600923328666862616592) (lf 31339370061861) (lf 31339370061861)) (node (lf 131405532684431) (lf 9298276011418640646208) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121147447) (lf 7231790284410349322248) (lf 8121147447) (lf 8121147447))) (node (node (lf 7600842263877932630150) (lf 963877533110681628) (lf 7453367402570055188518) (lf 7600842263877932630150)) (node (lf 1369129474381381648) (lf 131954280759320) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 138003407855819) (lf 945860934235734024) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980549853) (lf 1098953083654373384) (lf 16980549853) (lf 16980549853))) (node (node (lf 31337759285257) (lf 878307492936286266) (lf 7248412720) (lf 31337759285257)) (node (lf 35737953443865) (lf 8265123215508996046876) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990887) (lf 909832139095752740) (lf 1990887) (lf 1990887)) (node (lf 3375389) (lf 8117459182130410602508) (lf 3375389) (lf 3375389))) (node (node (lf 1826959) (lf 1135030264486920288) (lf 891820485607211076) (lf 1826959)) (node (lf 15369543813) (lf 9150422825756193669166) (lf 15369543813) (lf 15369543813)) (node (lf 9150666052579048063144) (lf 945863680263340100) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3293511) (lf 7748434233061047418900) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 9002893894868871446548) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 6715317483540607893520) (lf 1044942872938086468) (lf 1335331)) (node (lf 1613961) (lf 1117024660661141550) (lf 1613961) (lf 1613961)) (node (lf 16040943791) (lf 1044946171204460618) (lf 16040943791) (lf 16040943791))) (node (node (lf 92918464454789) (lf 927848735286345744) (lf 882795692287361060) (lf 92918464454789)) (node (lf 828755251310133384) (lf 9150593946049359642640) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 133605092909203) (lf 1135026961187029076) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872528070710125199416) (lf 6789149491433807593480) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 87970662170760) (lf 963877533915988008) (lf 7231952432688632627242) (lf 87970662170760)) (node (lf 3825508373) (lf 138554572242968) (lf 3825508373) (lf 3825508373)) (node (lf 8389402717) (lf 909832137485139980) (lf 8389402717) (lf 8389402717)) (node (lf 2023615) (lf 738667307924226060) (lf 2023615) (lf 2023615))) (node (node (lf 14698111115) (lf 1008913531800387648) (lf 8117459203021131530290) (lf 14698111115)) (node (lf 12550824107) (lf 9150404808059149271080) (lf 12550824107) (lf 12550824107)) (node (lf 16443580645) (lf 882798991828877354) (lf 16443580645) (lf 16443580645)) (node (lf 3162411) (lf 6125057704176870785044) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1089541) (lf 3342691) (lf 8117513229723985657876) (lf 1089541)) (node (lf 56628540203047) (lf 7895963147455695224848) (lf 1098989367538090058) (lf 56628540203047)) (node (lf 7315529803) (lf 9150593966940080570422) (lf 7315529803) (lf 7315529803)) (node (lf 16846332147) (lf 120959097733212) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624270987) (lf 100066497314840) (lf 1044925280483409956) (lf 13624270987)) (node (lf 15772115115) (lf 837761893560287256) (lf 15772115115) (lf 15772115115)) (node (lf 12544308438262509879316) (lf 9150593986731289870426) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712016057) (lf 6789203534629336137736) (lf 16712016057) (lf 16712016057))) (node (node (lf 14161436819) (lf 927848737299611694) (lf 97863783039024) (lf 14161436819)) (node (lf 135802102669491) (lf 7895990175650529263644) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826911) (lf 105013292957716) (lf 1826911) (lf 1826911)) (node (lf 17249018081) (lf 801717702841729036) (lf 17249018081) (lf 17249018081))) (node (node (lf 121506840682645) (lf 1135020368882270286) (lf 9003056040948131495986) (lf 121506840682645)) (node (lf 516155) (lf 8265069178910537269288) (lf 516155) (lf 516155)) (node (lf 16040911015) (lf 134153237332016) (lf 16040911015) (lf 16040911015)) (node (lf 3359031) (lf 6789149498030877360148) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 765702099828031524) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 819734302656217104) (lf 127550597431376) (lf 8486322024707295297670)) (node (lf 7315431437) (lf 131954280923200) (lf 7315431437) (lf 7315431437)) (node (lf 8389566549) (lf 7305541231908302716936) (lf 8389566549) (lf 8389566549))) (node (node (lf 3154255887) (lf 136350381572120) (lf 1044926379994775590) (lf 3154255887)) (node (lf 855780147877691534) (lf 100061195714584) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 2040033) (lf 860280996443275272) (lf 2040033) (lf 2040033)) (node (lf 9298289549712696230074) (lf 7748515291257270468616) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3691192343) (lf 878307492667850806) (lf 107759387836464) (lf 3691192343)) (node (lf 8120639543) (lf 8265069172313467502620) (lf 8120639543) (lf 8120639543)) (node (lf 15101304993) (lf 1098983322371915796) (lf 15101304993) (lf 15101304993)) (node (lf 3293449) (lf 828739302619283468) (lf 3293449) (lf 3293449))) (node (node (lf 188431) (lf 1135024766928781398) (lf 1044936275599687736) (lf 188431)) (node (lf 565315) (lf 1080987067146305576) (lf 565315) (lf 565315)) (node (lf 136904835915945) (lf 909832140437930040) (lf 136904835915945) (lf 136904835915945)) (node (lf 3506497) (lf 891794094777827348) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208417415) (lf 3506559) (lf 7231925407792333471780) (lf 11208417415)) (node (lf 57728185999397) (lf 1080969473349386256) (lf 57728185999397) (lf 57728185999397)) (node (lf 1071978770998018190) (lf 8043744299713359953998) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712130803) (lf 8559955857719852957704) (lf 16712130803) (lf 16712130803))) (node (node (lf 26939175837705) (lf 131952335355932) (lf 882796793678037030) (lf 26939175837705)) (node (lf 63225878437907) (lf 131955220398104) (lf 63225878437907) (lf 63225878437907)) (node (lf 9224371956933029609626) (lf 74774039224328) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056879) (lf 9003001974662858768392) (lf 1056879) (lf 1056879))) (node (node (lf 10330428896601853558792) (lf 981891933633462330) (lf 1044956066809086000) (lf 10330428896601853558792)) (node (lf 106115288719529) (lf 9298167905236374257692) (lf 106115288719529) (lf 106115288719529)) (node (lf 1925315) (lf 990896932388569124) (lf 1925315) (lf 1925315)) (node (lf 3522845) (lf 8560199054298754662412) (lf 3522845) (lf 3522845))) (node (node (lf 2214830097) (lf 138554572824700) (lf 8117477227315245695044) (lf 2214830097)) (node (lf 12027736550504854511682) (lf 7896071250339426730030) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7181262891) (lf 107764958199876) (lf 7181262891) (lf 7181262891)) (node (lf 3457359) (lf 9002812830075578630164) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 9002902902068126203924) (lf 1335429)) (node (lf 417827) (lf 702640712344371216) (lf 945864778902536262) (lf 417827)) (node (lf 1663051) (lf 864791189650931766) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 115455096930384) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 756683911430455428) (lf 981874338628845584) (lf 882795694166409252) (lf 756683911430455428)) (node (lf 1044936279962468488) (lf 9298275985030361579536) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1089988771729391762) (lf 136355548954708) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130793) (lf 8560036922513145774088) (lf 16712130793) (lf 16712130793))) (node (node (lf 3422724115) (lf 131952670957608) (lf 882798990822244394) (lf 3422724115)) (node (lf 1387139474911428628) (lf 6862945485923151052828) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 6241820701) (lf 990896930777956364) (lf 6241820701) (lf 6241820701)) (node (lf 2105473) (lf 7305649320498383061004) (lf 2105473) (lf 2105473))) (node (node (lf 10477894764999764770828) (lf 1116999922857476160) (lf 8560199075189475590194) (lf 10477894764999764770828)) (node (lf 9224227823600260169882) (lf 8043618178033072422952) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443547813) (lf 105015306240048) (lf 16443547813) (lf 16443547813)) (node (lf 3326251) (lf 6789140490831622602772) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630585349) (lf 3342697) (lf 9003001981259928535060) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 9297915697060171284496) (lf 8560280153176907939914) (lf 88859811120682653817520134)) (node (lf 5033730061) (lf 131953878270010) (lf 5033730061) (lf 5033730061)) (node (lf 16577880243) (lf 127550597431391) (lf 16577880243) (lf 16577880243))) (node (node (lf 1155085) (lf 107215269134360) (lf 8560280132286187012132) (lf 1155085)) (node (lf 1400973) (lf 131952669949976) (lf 1400973) (lf 1400973)) (node (lf 12618104422856248573974) (lf 1135039062526099552) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615723) (lf 8560090965708674318344) (lf 8389615723) (lf 8389615723))) (node (node (lf 46731190542357) (lf 963865988708352046) (lf 909828284765110320) (lf 46731190542357)) (node (lf 100617327796375) (lf 9297942725255005323292) (lf 100617327796375) (lf 100617327796375)) (node (lf 778319) (lf 882810540257738772) (lf 778319) (lf 778319)) (node (lf 17248821441) (lf 76971183046668) (lf 17248821441) (lf 17248821441))) (node (node (lf 10537312397) (lf 123156241842260) (lf 882806687403638840) (lf 10537312397)) (node (lf 1564859) (lf 981877083783987240) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266164902) (lf 891817741525762098) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522871) (lf 747678909252026388) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 801730896981262372) (lf 13221798021)) (node (lf 22542605918217) (lf 9297978747454954586128) (lf 9003002015344788996178) (lf 22542605918217)) (node (lf 61028331806791) (lf 1080981571198697536) (lf 61028331806791) (lf 61028331806791)) (node (lf 1135043461982863588) (lf 8559919828922833928200) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9731956871) (lf 878294296783290396) (lf 7453286337776762372134) (lf 9731956871)) (node (lf 8781505959233624260750) (lf 864793387331960856) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 104576584825608357357961242) (lf 860288693024784392) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227619420) (lf 9002893888271801679880) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 5838921751) (lf 981891933365026870) (lf 1098987168514752560) (lf 5838921751)) (node (lf 31339772715033) (lf 1008892084881096732) (lf 31339772715033) (lf 31339772715033)) (node (lf 942183) (lf 105014366699556) (lf 942183) (lf 942183)) (node (lf 3457297) (lf 7453367388276404027404) (lf 3457297) (lf 3457297))) (node (node (lf 1319063) (lf 131956026663002) (lf 9002956965054864048184) (lf 1319063)) (node (lf 1614019) (lf 1135039058768003112) (lf 1614019) (lf 1614019)) (node (lf 132506789388457) (lf 105015709368376) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195205) (lf 990873288056373268) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 107212047581200) (lf 8117369123332002562084) (lf 1122313)) (node (lf 57727649128457) (lf 1080977169930895376) (lf 57727649128457) (lf 57727649128457)) (node (lf 53331750412305) (lf 9298122896727891165262) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880279) (lf 738665108900970504) (lf 16577880279) (lf 16577880279))) (node (node (lf 82208726765350394861289480) (lf 783718705078321192) (lf 909818389563260966) (lf 82208726765350394861289480)) (node (lf 133603213598867) (lf 16106815512) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510321755) (lf 666609717040283660) (lf 6510321755) (lf 6510321755)) (node (lf 1007711) (lf 6051198665889813790732) (lf 1007711) (lf 1007711))) (node (node (lf 1946378259) (lf 131953878130746) (lf 1099005860212703280) (lf 1946378259)) (node (lf 105565532897448) (lf 6862972514117985091624) (lf 105565532897448) (lf 105565532897448)) (node (lf 8929278100447367282850) (lf 90167202013220) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490079) (lf 990868890010124300) (lf 3490079) (lf 3490079))) (node (node (lf 4362346521) (lf 783705503086870544) (lf 945863679390908484) (lf 4362346521)) (node (lf 14430101703) (lf 9298023799943902789678) (lf 14430101703) (lf 14430101703)) (node (lf 16846250155) (lf 909835982755938374) (lf 16846250155) (lf 16846250155)) (node (lf 3244369) (lf 7748461254658811691028) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 8560199058696801173524) (lf 1335431)) (node (lf 1466531) (lf 1080949682139791376) (lf 990900776921169990) (lf 1466531)) (node (lf 120410416439435) (lf 8265069186607118663734) (lf 120410416439435) (lf 120410416439435)) (node (lf 17181843694) (lf 127550328922192) (lf 17181843694) (lf 17181843694))) (node (node (lf 5033271307) (lf 131954482741264) (lf 9002902910864219226148) (lf 5033271307)) (node (lf 58827831894059) (lf 85767544340504) (lf 58827831894059) (lf 58827831894059)) (node (lf 51132995624981) (lf 9150566962934502342742) (lf 51132995624981) (lf 51132995624981)) (node (lf 17249018101) (lf 801715503818473480) (lf 17249018101) (lf 17249018101))) (node (node (lf 10134659219) (lf 1135014319756378152) (lf 1098971775352045610) (lf 10134659219)) (node (lf 31339772796967) (lf 8264898035527627112476) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709890977949) (lf 1044912086343999500) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658034785) (lf 738667311950757900) (lf 8658034785) (lf 8658034785))) (node (node (lf 10478164980977407000588) (lf 113262784577614) (lf 1044932977064804402) (lf 10478164980977407000588)) (node (lf 2072763) (lf 9297996775047603634216) (lf 2072763) (lf 2072763)) (node (lf 7047274567) (lf 108864469516336) (lf 7047274567) (lf 7047274567)) (node (lf 3178801) (lf 738671708118220820) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 747687701318516772) (lf 2483200005)) (node (lf 100616656707719) (lf 7600842263873569800208) (lf 9003056054142271029322) (lf 100616656707719)) (node (lf 6241787973) (lf 1117024661466447930) (lf 6241787973) (lf 6241787973)) (node (lf 9224480056519836713138) (lf 134148204101727) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86321394720907) (lf 13086916632) (lf 9003056033251550101540) (lf 86321394720907)) (node (lf 26941189349415) (lf 864786790262095896) (lf 26941189349415) (lf 26941189349415)) (node (lf 16577650887) (lf 105015306608690) (lf 16577650887) (lf 16577650887)) (node (lf 16980599027) (lf 7453313342881852227592) (lf 16980599027) (lf 16980599027))) (node (node (lf 5704491029) (lf 131953073610798) (lf 101162317971504) (lf 5704491029)) (node (lf 9076653869361651925158) (lf 864776895999770652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827023) (lf 105013293219860) (lf 1827023) (lf 1827023)) (node (lf 3227907) (lf 1098955282677366796) (lf 3227907) (lf 3227907))) (node (node (lf 8117288054694580748428) (lf 16107724884) (lf 882806689282687032) (lf 8117288054694580748428)) (node (lf 11806208975238511067168) (lf 1134999473396285480) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1621353597059760168) (lf 990896933328093234) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3473723) (lf 6789167512429386874900) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4764803079) (lf 3441021) (lf 909817289648767012) (lf 4764803079)) (node (lf 57727649128487) (lf 8264979093723850162192) (lf 1044956067077619804) (lf 57727649128487)) (node (lf 100949364644900102929432590) (lf 1080987068756918336) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554908754148) (lf 6124985639985762959368) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 13892706443) (lf 878304192388087836) (lf 828753596270444582) (lf 13892706443)) (node (lf 35737416572945) (lf 927847081589604376) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510733439131) (lf 891787499385962504) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599005) (lf 945830694042075144) (lf 16980599005) (lf 16980599005))) (node (node (lf 14429642887) (lf 131954483052598) (lf 1098989367538040880) (lf 14429642887)) (node (lf 8120705081) (lf 8043744272225569259548) (lf 8120705081) (lf 8120705081)) (node (lf 1990885) (lf 882810541331480612) (lf 1990885) (lf 1990885)) (node (lf 3424537) (lf 8560172032700990390284) (lf 3424537) (lf 3424537))) (node (node (lf 1269903) (lf 131956429316192) (lf 1044936275868319800) (lf 1269903)) (node (lf 1613893) (lf 1080963977804431406) (lf 1613893) (lf 1613893)) (node (lf 16712081641) (lf 909834889686761540) (lf 16712081641) (lf 16712081641)) (node (lf 3162439) (lf 6789203541226405904404) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79790579942186610048679940) (lf 819734300642795536) (lf 7231952429390097743908) (lf 79790579942186610048679940)) (node (lf 128104447402149) (lf 131951059697680) (lf 128104447402149) (lf 128104447402149)) (node (lf 50033618231379) (lf 9298167932724164952142) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577650871) (lf 7305649318299359805448) (lf 16577650871) (lf 16577650871))) (node (node (lf 82209907429036952849072136) (lf 878304193193394216) (lf 91266713518118) (lf 82209907429036952849072136)) (node (lf 1089973376418857106) (lf 1008923970718318616) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725718605909) (lf 860280996711710732) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105595) (lf 7305577262904345001996) (lf 2105595) (lf 2105595))) (node (node (lf 6107389979) (lf 927847087293972544) (lf 8117396152626348228658) (lf 6107389979)) (node (lf 1116998273120780456) (lf 8264925063722461151272) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7047258181) (lf 860288695038050342) (lf 7047258181) (lf 7047258181)) (node (lf 3227941) (lf 8117513225325939146764) (lf 3227941) (lf 3227941))) (node (node (lf 6510092321) (lf 79170474541072) (lf 1098986069003206724) (lf 6510092321)) (node (lf 8486466157489704943750) (lf 963865983540953134) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 108858899685446) (lf 1957999) (lf 1957999)) (node (lf 3277139) (lf 9002839851673342902292) (lf 3277139) (lf 3277139)))))))
set_option maxRecDepth 524288 in
private def p36991 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ece087806b04954ec60b693af903e1d7e427875e85a7091c12685af05a5038616780e101b2025a3b9c77303a54eb602083e4a757163c2f393a98ace1962405c82510151ece42787b2a74f182c30d5103848e0924008855b045121163ed88449f6b3ed488153a58e2a0b340f453a380e616d41ff53a181c2037401643e5879e0f929cfc5690042092a9cec5310e46151a875c7230a1a04dc9c5930b2735125e1ee84969f6b4e747da84ad21d54e7625284a11f614dde2869376a5530eec06c92a8a73707c49ccc17903354e5e2529200a40712b42529202a72b1c7c29a84d708fe2034407886710ba206c4038547038612d29c9c71f0a1a4e2c0f99391904e066c3b7c7d30edd4dde0ff937689af05fc35e847f09ad152e298854aa71f181c30285768d0f14c438f85470d0e4e3640f884d909e21329c5c53103e614342a34907a71622a41b58906a7170db41b488b6a713313c62b847f18b54e1e2d585e6a70b10d42278f72a70740dc90684a324ad4e0638087070dd1125e31e8496a2073ee488184a321e14dfe8a88fdd094645b224bc12f092d4df648d88d100fa228a9bdc72725b24d942bb53799236265c1b388d0a6ef14c4391854725be0f0a9bac3db0bf215da9b9c04900ce025a9b8c5ed013a1564151882f0f2f1f143cb536f80ae0fa29b6c12509314dae00c8021012d4da600e8096a6cf019c12653658b6616bc38a536387ba049424b52d98e4e4b629b0c3dd092d4d7e2cf805f0b824d76041935b906a1d3e40c874ea6b347a48fa845523fd4d5e10d85ab04914d5606782c4a6a71c6432486d6a6a30804064810c85ab0eec16a534f8afe17029a6c2d1268f184c307857687971cdc1e55345a68a4d1c7ae84351f094d1e9a2934708663d829a5c57f07c94d2610c827b0682093a9a3c439268b3dc47b6844b1ead4d0e2238443086247ba9a0d3411d4203c4798534181e603d47254f2984ee0974794533f9d323aac12f8ef0a67b4324132914ca67710ec21b920a854b085405182a48fb720643ed53398b32015c11453378b2e196299ac6e70cb51b3e2b285670d9d4a1e2da9286a66704fc0cd533181b20432997c71d078149be06480c324de01ac016532d8f1e1dea995c593212d4ca698387250e294c9e10493028d571a6435587148223028c151410b8222076408553258432014c114532381b60422990d3210b16161c9095321a12e160c84c531f84d20974822531da0b6095c864531ba63647f42c49252a637160c2c291fe864f0ec4193474b8e961f5a98cc03700623d6296dc3ad25b54c5e1ec806d01ca0ffa98ac32b250d4c4e016928d05ea0d02988c0ab08451e664338798a61f3e4c12b8faaa61b14c42a4819926172074984c85d0ed14c1e36086bf0aed4c16103930381b2043a980d0612196095c75252ff8be2185a125c21b04954bf60558424a50f086c94352fba2ce10d48ac52f9876a1cc41b883caa5d74bdc8fe92eb23d54bde97b8437086a3dea97bd22d089e3da297ac5f5084a108401286c50aed4bce12b90b09db73b3477284351db54bc61da83caa5df081c08852ed82f61362975c43d086a3d62236c53f01ca11b2974c0ab084d4b9e7668ee5089e394a972d2e523fa11347bd52e5889611447ac52e39eee492c22791f8a5c3036408552df8f9e208e4128822a5bb081c08752db83fe0f1296cc6050e294b5e31e812f05f94b5606c92d3840e041a968c62d0aee19c432e52cf8b4601841fa52cd84ae4b2e11192c981024b1e3be874b90ae1d2a962c60b0c3d4b0e3ea883107ca19342e052c18e4e1ba295fc80510ce1d6a95ec27104454aee13582229077211c41d52b98cfe05841a052b78ae6157c1f452b58d221a7438a52b382a21994958c1710d1a4abe3b1882510a14ab6304861ea55707640eb82d50e1a0d0a954c60b05a94a9e1d8814f0cce0ca434687af10ce2122354c6c309d9052e0a58145802a051234bc6970d521c52951c3db25454a962d58283066201bc1264623a53a050230ec61d0e06188a951c5f9016a109294ec121023e07a2003c5a1000e17043c2d29d0f0911b630a846ca5430eec169526f834606ac06181e9023e086c066802d034606ac937527d843e49f23c6c53f08d91d1e3a3878c8fcf1e2c3efc8190fcd1cee39d87de800f001c00085a104694a7e3ef929d90aa20c294dc3d725351e3e42a878e8fff001c00185ed05451d063a087fe8013002400088338b3e0fca39ec73d1065155e2e085570ca11f8639e87e08f0f215c3c3529b8b2a0fa2167c3bb059d4a663c388570f214a5e42a87848f27211c3c952958b421702949c12502914a46410875790821d5a947c15b02be00b2946c15d02b200b2945c6c3030e13b2944c0cf05ba03fa943c07304994a163dc886710b10f0e1d683c28cc3048c17e40898112023c016465b8cc2157c32d4c1d983a0d7c1a4835b171d30769428c1d06962eaa942c34f06c62e1a941d28125060d941a78acaa5074a0460e834d15d14a061af834906ba2b5293fc44b1dc149f6091863305f949ee93d91c9089e46d293dc43d086e46fa93cc32b06f5088e1088222a4ef086c2b382f3049d49d64c9927392820b7444f527180d649be03781e8a4db01441f4526b809a0522934d26924d600c401a8ef6a4d749a472e803b1c8149a60198039007e390a933c1ff0781) (ReplayFast.packedGroup 6 0x614016546d8c624d8aa35c80f0fd951a62a593afa75e05caa33c5950cb9519633b8714a8c71064a30c60308b918de31b87148587180c161545f8b82517639e877c88775174226843b228951768a5843722b5516e3ab88210a89516606782dd01f9515e2eb861aa8ab206c2a254538a261c6c2a4545182f21aec1c6544f8e661542a26c7350c41512e42187c8a893152c9d78170a88f05e40ce9309103a1512a22c7830fb94a46948854aa8871af420c84d8811f023c063810aa8830f04a1fd3dd02e150f69468342a877034c22f54398d9a13c2a1bc5e30c4150d606380c1005950ce29684eea8630ae414392eea85f055c25b542b85ba033ca15542d809a0332a15c3c327ee03f217bc6c705ed50a606b810e85ef062417b8396a84f0364a12c2a72541508e04a9326a8431dac3af816ca83f20343b3541da6121dca431c76f10c5506e2f1932ea833178c30e541782fe1af41c6541582fe1362a09c2b10575504606c9350a81f0fe42bb540d80ce092a205c40b021d502e2d5824aa81305440b85407840a148c2a85405a7be05aaa01c18709dd500625291f68213077c08453ff8d7213629fec7c510c14fee1fb846aa7f304dc0cd53f3a7e6208e3e788230a954fde3ac87cea7eb036495053f38e460f0a9f8c04904514fbe985819ca7db03649eb53eb8e460f0c9f4d2df0a914f9e0bc819ca7b71c8c9ed53e588823cca9f1c19d261615229f0c04927494f7e984875ca7bb1d8c3e753db86ce1f4a9ecc0d9054e4f5e30592a0a7ab185495053d38c060b129e8c5ab26cd4f3e3a087d8a79b210c40e53cba52203fa9e4c26520cd4f1e1da83caa78b1f6c3ba47978f2e1dda9e1c053274b164c1144f31a27e44cc2278f30a72b20a440d537b8e8a206a9bcc20325e14dc6031806503d14d563a18774a69b1824237534b8036025a9a4c6b9108d4cee06880fea65f1824310531f8e36144c9df531d89423f32989c7c10e36144c41193bea61b182c16852f5871a1f0c41352ed825e18f417f52e5802200740a452e38dae160c36c52d984364dea937c04d24dd4b0e2c492c2a59b0eec9d252bb842a4dc2955d34904954a9e1dc93128aaf15f42ab42d384360b4a944c6652729499e1dd934c920f07cc9864871806a4b32437d31f2639151e38f854690db0d64953486ba5ca4b8a26bc53309ad21a621e933a90cf00dc9a5485d8d824b6242dc90726f10fa61ed83e890af0ecc9aa4855875a4cba088c5ef0221213e39a861e908f14cc976484183b64aaa419c3d1106520961ed92f49033160495d43c5875a0f12161c3b305850a8610a82a085470854151481583f64a222a4c5310a910fbe1e883ee87eb0f441fa432987620ca211bc213046d08ce1098232846b084c11a4231842608c2162c3b305890c961d8832486470ec41914389875e0e22163c3b3058d1f4e1d6926687830eb41e043bf875a0efa242c3d509090fc61e883f087e70f441f9448187aa1202244c3d50911120e1ea848289ab14cc26a44d98a66136222ec53708b91dc63e987708fa31f4c3e847c38fa61f0a3dbc7d30f6d074e41281d28edb20943b647f1904a1fc23e2c82510291d6641287588ec720943b1400f8f8a003a3c1c7c50f051d463e287508e8720643a147f990321fe23f7c8410fdd1e6e420879a9007213c40147ab909e1eaa404c84f1011210e42e885a901f2174407480190ba20023ddc85d0f751ea642e87a89053219c414474590ce1d12406c8671019201643388048fd7219c3f547b990ce1ee23d7c8670f5d20fe41f88428303211c0c047f7908e1fda3d1c8470f451fd642b87f48f43215c3d0477990aa1de239cc8550e711fee42a87fa8dfb21b437e486590e21bf2417c8690df920b643786fc905721ac37e482990ca1bf22acc82b0ab11de641485588eef20bc2ac4775905a15620e9c77703a51dc63bc81d28ecb1dd40e947458ee2074a0c0c7650301003e3a2800e8e871d0c007473f8e7e003a39cc739001d1da60f985310a92207442e876902f2066c42d86bb0dae206c43387b9061a0e2a9e0c05527750e1e1d7838687170ebc1c5438d875e0e3225ac535096912de29a84b688bf14dc22f448787aa121a9dfc5310a8d150e29885428a8b14c42a2539d83fe4e72354c53b0d514dce13e93728797082c1e5536784364d9a936c3d724d94dbe1eb936ea6eb08749ba536d87ba4db2995c59126554c562da9314a5b71c8c96d42a58bde0a92998c20726614c461ed9310a5d30f6c97452fd87b64bf2967c3d1259d4ade02892b6a517148494542d187760b4216bc3bb05ad08a610c822888e314fc23853bd87b649b2274c53b09d14eee1eb83e888530f6c214442387b6108a210c3db0841198610f866088d714fc23544698a7e11a2237c53f08dd0cfe1dc833e86870ee41a1434587720d12249c3dd09250e5e1db8396849b086c126424984360922127c21b049d0be610f82f885fb087c17e449587ba1252123c21b048d131e29e84c6867b0ee419e434187720d02180c21f06010bee10f82fa85ff087c17f42b1843a0ac21ffc3d907fd10961ed8424884f0f6c213449987ba1262278c53b09e113b629d84ec89d714ec27544ef8a7613ba2a8c5390aa14e8e1ec93a2a773165c992533984324ce296bc21f25ad4ae61dc92b8a54b086c95253b780aa4a6a9dac58f0cb1)) (q (ReplayFast.packedGroup 6 0x3374128822299bb55341dc83bb048e0924a8d805b0036159466e8ce1084a114c4194d67aa9a0ee41dd859d0b3e093c0338cdc9aab556caa683b90776357c6658d631aea546c033859f04a2093c2b385bf1062355421a8d669aab0f3c10b8e2b1aaa17b46b68778aab701dcaa684149adb18ac6b683b90776112c2278d6f19f2136c0558499084e00742b2824eaaaf088caaac59f2aa538ae1db83bb1b7b17e405a82b09b23554c1114cf18e7a16fa04fccfd2a9a0edc1dc83bb013e156c2bc855d0abe16642c885950492093c128805b0036007403382b1060233c46c88e011c72371c6bc8e3d1b2a0f442cf8217006a17b4111877b0e761de41fa862b09664d847154d91876e0ee418083bb056236446db8d5b1b8636246e283d10b3e084401a85ed04461dec39d877907ea189c6de4d91aaae36441858d709b230f443148217076e0eec158859f2ab21cec3bc95551066364c22985eb084a3642aacc8310b7d55562cf83d12aa9555e1858d62aaab1cec3bc88330bde17b422984251c2133c66788ccb06163352aa9d45d0b7d55462f68778aa9f09ec99252c7802a4eea6fcc6e70cad36e607780f11b41027e04f8cfc9a7f1d043f24d3b81de4b2a671d2c70445045e4fc835513f9027e6dc954d0e2607941dc83bb26de4eec0088013002a00bc02a804b00a2091c12782510aca159c2ce85d1013e11bc212409f876e0ee4180954f1a760f4c04f8d3f19c637e46b4805f076e0ee418082112aa21cec39c83f50232045c6dec4b326c236f2aa8c77b04460c242c08dc29b7355341db871303ca0ee41dd846f26de4eec0088013002a0154028824f0aca159c21283012a9e10c469dcd3b1ace0c246dc554f99ea340c1848cf894ef2a342398a76aa9b0ee41dd954b8b6a01cc127554980360332aa3c1b7019955162c893c0aa87167c1f7554189b64ba2a9fc4db0a49361e2ca926c9b0b18c432b4d83876e0ee4097863d060135fe2c8926c907720ec2fe4d5398c60d6460d4d2d82ce4d7a67ecd851a5a354c15c8cfd0892360a6bec63305f534b66968d7d060635fc1858d872a7b0ee41da953b8d4e0deaa9cc6312a6f163c32e5535837249aaa99c59f2a63017c1fa552f8b3e4d3a9b1c4b926c554b6315811d090954ae0928146aa531654a914d2d876e0ee417d94ab0c6634b418a8d86aa4f0edc1dc82fb05f2157ca92c0150451548e02593baaa431c141dc870f076a0ddc358551f809254762cb8228aa370ee41dd951980ce091aa8bc3af0d7620a2a8ac7af0f8d544e10e821b05a1123e24784c6aa2311fc20c84fd2461543e39685e10c3518de31d86368db31aec36c550d9fea474c18a9082a91b00b49d0948c833b02ec0f7819caa171ccca84c2090aa1541e95082d5055608f42bb546181a65182a07c41d281d5416380870d0c35540e3328151096d54060c886cd09d952a638d94a8a9ff035406b802ca7ef4fdc1e254fd82f21aec1c5549f8416527aa7dc4f7083211cc91454f98cda055c19454f7840e53a61ba94e8a9eb144c0ce54f382a2199425a54f1856e4cc2a77d1751de209a485e54ed84da419aa75c58d07c953a639892f09d8b3b14a74908704d244f2a74c27704e24162762cea11d8a09ac73d54e783e605ec27d93efa7de4efaa6ec35929b94bd60bc81f328a61aec97a54e586b2053c33383288d0f191c34354e382c2131aa70c1f902e1537e3328688a9bb053ca6c412da68a21a48f7844f247104a6096812903d12aa628785111551536e28785110a122d72a6cc71f289307e4a2454d783ee1c741ae83c094f3535c547847314f1535e23c847518f9535628f8550a99b533465a54d3996a2a4c23b8c80908b1854072846e8ca3211432854d1835a4a72a67c7bb0f9153362398c80a9972a4c23c8cb4a9930d2452a537b8c661972948c17b0a024cca3dac1570cda074c3da83268ecb07f494880fe81db14c40a8937b0a9503ae0bc83af03de03b40cb80eb01de1d943af816881db1dac3b3875f0e8a03b40b454c780ba08daa52c61529494cb69968222a98b0b3ca61c1e306890f2e1e583a318c50f2e1e58c62a98304d40f6819aa97f1d8c3da4b5b82762d6aa5ed421034152ee09a94b985d6525635d8179071652540cd43cb95262dc41e58399187d0f2e28d80bb03de0ed40bc86bb033a1dac3b3875f0f720e2c1758c31296e32d41e5834706de2c345ea813500fa05caa5bc479296b1c6c3b454b382b20cf2a58c7ef104152be175838aa95b142c0fc94a88f6f055c3db54ab82460be2a54d3bf279b4f3436b47b78a6a0ebc33682eb064e1edc43254a787ba0f6c27554a581ca0b52a51c64f027e40da9efd3df032d52860c581e8a93f1cdc2a8549d8dfe1c0c277949b83be1e32a4cc36f25e2522638087032911525e431819ca92b1db43e054938ebe1d92a48c05d0b424d52a47c8630dad1da62898768a91b0aa4950548b83be13baa43c23905a20b3c3869486a91308e416a948783c60d0a9eac0e527a91d0e3a18794a83b0544a0e5485840a513aa1fc71d287e0f129b8d371012d520e0ef810ea9031f2c1e253af83e604dc9d7938aa8ff4c240ce53eb83fe4faa97dd2fb228d51f62ae856d0cb951ee09b8198a8f3203c40e5477878651d60ce94738eda1f3aa22d44507c9501e3949406a8e31c9c962546f900a206c2a541858306) (q (ReplayFast.packedGroup 6 0x10d469053c58d4e4cd29afc44b1a95371e0f894769a6734cc18a8dc69a9f0c2c1848d4ea4fb352c1848dc49c730c7c6eb4df9823a37e26dfc309089636fa71ac3b7076a06f4700c6e7075537e631584869be71a9c32e4dd98d4e196a6bcc7210d120f146b7c7d110a5356e39083c49a57333c6af8d5b19f236546958cf91ade35e26cac1b7029535e61868d789adf0edc1da8d751b2a0eac3738d6e9b2b35d40de8d6f889635ba6b3c55d1c0133f63a580828e8f1d1c3ee4ce982ce2ab2667cccf19fa33a268ec7d907c933a66748d5e99fb36dc67e82b91a4d33f66b48cfd0626347267ecd6919fa347615c8cf499fb0edc1dc82f905f615b41dd802305621894a938d6719fa34746c1c2b91a11347625682b9079e027c1098d0719fe0a1c14485ed198e347443385a12789359e15c8d209a774a5c11a4cfd99fa16242c18dee99fb36542c28db71c79333e1748ccf0b1a162c6b34ccf99fa35a469d8ccf1b060c546db8e389b07360c18a86af1bb1360e6c183151bb1376e00a8023019937661db83b9061e37626c1c3b9076a0dea6a1c74f0105333e6c18d431b6e353c2508d2f0086027c1298cce9bb335f46ec4dd387720ed46e7c6af06fd36de1db83b91af936561748d669ad30edc1dc94aa9ac70afc1714d3b876e0ee4a558cfd1b060edc1dc8d3b1a86358c2508d7d1a9d358e02183e50fba1e0c40c8d2e9a7733f4021809f0b420edc1dc83bb062a0be417d80230c4a15b431982b11b2a34ec40c8dae9a770f3c04f82130ef61de42f68e3c99fb0ba41db83b92956359c18a8d3685df02049ad85be854b18c49b0409f99fa0ee41dd809f054a4d5c13f828505de36dc6b18d3b008600dc6654d3b87720eec2d5824f003a00449ab827f1a7635a40a44d3b87720eec2d5824f003a016c008935704a20a142c683031b2233546cb8149036e34ec6814d639b6e358c17783b907764d5c13f8d5f1be649f41818db29b6f0bbc6db830f060636446994dc98b1e37226e6c0e9019936de1dc83bb26ae09fc6db8d2a9b931a8c3188df89b6f0c146c88d5a9ac70bbc1dc83bb26ae0944142827f2a9a36dc6e485890622358c6658d2b006e059c256955b0e960f926dbc2ef07720eec9ab827f1b6e37261888d5e9b6f0ee41dd85ab049e006c02d801126ae0944142827f1b6e372425383111add37262c48dc9083603a4aa383111aae03bc67c4dc98622332a6dbc3b9077616ac127801d00220fd26b8c043199f5114111441b806e0f943a5808087eb06ec0a442ef87720eec9ab82831b920ee41dd9357050636641428cd704fe357402182510b56093c02d858d04461e043a7808101ea3742152c09f19fa55341dc83bb199e35c4ab38e35083655c4128827b1b92335c6e68d91079e167c02f8db1042e376c39d83f509660a942f485650ada1de4127862b003a374a152d54d1b9a335c02f873b07ea12cc10b8dc9006e0f3c1dc83bb26be373439d83f308a61e3c10b83b707760ac46db84251b161de46e780a3054a0bbc39c535f8132006c011824f0ace1ce408e8dd3a6c2374a6edc8312ad536de1db83bb056237346c583f30bde114c2128dce9b3f1f7c3ba4d0d8bde1e5c152441b84360ee41dd841b2205221e13c80370fba1f5c3a8873d01060d649a7441b9ae2376c20d88870572331a443c44f19d9106e6c8954d1ae21c4c0f2870503b6106c6cf8db70c360ae40838d0d01de21fe1db83b914c20bac529441b9b2209446b88e351bb655bcab381e503b60ee41da935f1b2e0ae40838d03083603bc43f8349110d4d7e6ed95671c6a0944ab782170572106eab683b9076a55cc02f859f006e0f3c1dc83bb2a5e4d7c41881670e7633d41f9814708a6044c011801d0e72093c20d8565084a343aab6c59f07720ed4ab6934f2ae71a0c941556d80be00dc1e78831106a1d3caad808102ce03bc05c8d2f0e72044c0a34ddb9c6a35c4aa68ddb19b2017c13c95712ada366c41a874f05723424715c0311c5555c610d83b90776440aab7c3b9077600441128246aadb55346ed859f04a2559c2df556b9b9a55a62cf85be9c6b38d46f5844f05723472ab3d5671bd6161471a55678af615fc6f74d7184fa546a667c09f199e35c42c0857f1abd35c66f5858d1ae1333e04f8ccf19f9559638987050c41558e0a894df2ac34abc0b6555f89b6124aaaec011028d556e02f80829c5703bc0404e018ada19626b4c1bb036e35bc2268cf89aab004400e8146999f333c6c88d551ad235c41858dc29ad335a4674cce91ae935a66c8954d07720eec18580431c0236da6aacd5f061636ca674c4411ad1333e6678d5519d1387602f816701053556aa683b9077635546b38d911ab6010c700ce01048e094411182512aa93806021806719aa09c4aab4d91876e0ee41dd8d6d85f60be42b3801d049d359e1db83b91be635f46d94d55876e0ee46db8d7d1c0133a61db83b91c7235f46e14ccf999e33866708dea99cf06f40664ce19c6a110470e4ccfaab635546678cd92a360a0466ec3031b91333e6678ced2a360a041818dd6999f10d46708e2b19ba17b4667951b05020c0c6c54cdd886a338466e862b19cd33860218d6719c2546c1288d9099cf0ee41dd8d6d04a2091c124951b00361594673842709b6112c6744d6d8086359c6c84cdd886a010c1e78d67042e15643bb87e10f06) (ReplayFast.packedGroup 6 0xc6ab4ac51328a64c2c0d05317a7464c5c167569384ea096c82556918e4241c252aca5506ca0d3c4fc4a5594aa0d34503568fad1e0d941a78ad2ad1f30c41a68b0cad1b2b9c1b28c62a8830d9455f4bb1976211cc5e7509f86da2b9a73ac27304b639d2838c1f728813e6e84f8f9b061a41c2b45d63b212e110c78f568988fe51bab43c5132c99311e62f8473188d5a160c88396ac8359048539097086642e2b41c07304955a0673a825f1d0959fe3538380acc701bcb31567d8f521ec23c2c5a12b621e142df567b9cc63a22a72c72103ee5392adec1f72b291cfe627965319210f2e0a8814f1851060632494de82731924ade4115879632e2050c6490e32034429b81f50d12214442487630fe2074ca8b882902da05c422e811501421ae409a813900f2060439f567987220bfaa51cb6d1922528c65b5677954a2c3ca518af6aceb1eac3b5567383f2199c0a7871f0a96207cb38c75f0f662134b0d816d061a1a22b37c7190c921a22b36cf1901de3a02b35c71f03f2152ab34d0b3060e41d2b33d04d1f1e59961869040ac5f1d1cb1747958e9e1e5211ad29904691f7e3c587df259d598e198824cacc31a9c2cd565f899e0deaa8ac05f08355396a7295150781593e104855d0ab64c9cb27565d806639f2acac3c12b2a1f2ab2dd3b10a9559662a5813b2761595e0e48196acab16842df565383fe592ab28c1e3020d593e08780db0c2d59369ce92dfa5be1f4ab25c72310461f4a9add35b0101592610392f0ac8f04d4a5ec1ed29794cfe13b933eac8b567c2a556438cce1a32b20d641212610e48465641886a112c851563fa71a152ab1ec0d9059d58ee22084491e2958e6847844f1e3158de9099241086e3e32aeac03700ba56c4aea808099e333c43eb56358abe156c1959547003a0c02937c21b24dd4b0e1e792c29a1b0f4c686548daa265232a83d3472a0d1ed629a87b4a8d307e4a3440ed83f203b2953c573254d58ce01d9572ab0715ecac156318b0a5552a7ac1f329e952b638d94aca85707eca1554a38a32528ab17c57f2759518e0699462a88705fca21545983f65162881c2192205151e2988546ac5b1c7c436562b8e6a4bc2b07c15d2c1d549e1329526a6bf010c9af448f8cee123aa6ac20529a9514e0f9945290cf0f3c4334111842a04423e9c7230fa558a606d934ca51714ec945562783aa077c08650f38b3e168487956259d8a099c13a8e84ac4702742f682a2ac43136c21343f580a60fd2b0fc047028d58762d285a70e29586e3338326ac33147ca425617815202949505615830e13b2b09c30f06263a22b08c1dd03ae06fa036c06d03d1583e11f8342ac1b3b14a76c27304f253b2b05c5a104695826b048309062a468ab04d02d06163f92b03d60706160c2480b56079fc60c548c94febac0e46bc18a8feaac0f0c2c184903aa7c30a2c9f056058c6e0bfab01c53f01b607a2461c1f702d9230646088c30aed58060f881fb03ee27caaffc1ff03ee2c2aafec5310a6a328a5adcb5b154d57eeafd813f026a2b82afdca9d02762cfaafcc2eb063557de81390ad062a4932afac60d0aed57ce05984e3084d57c638187090dd1528629d94a0abdf07cc0cd55ed83e24f9aaf5c35506a62c2aaf4c71f29bd4b1e9638494a8df1c7c0fc946f29e5579e3198658ab1356245ab55e5a9be201442454e78e3e539aaf1cc6d192211dc53f55e18372052a6f9c5971be5577e3ef87809c3b00cc70e52bd806a4af2aeec32b0cc1576e35384d0abb309ec99c55d785024d9aaead2970e91574e09195d1836e49aaae7c7510fd1573619582faab97160413585beab9306ec0a555c782460fd2aa8c2150af65542ae2c3a90295570e1ae95c182da56fe9ee83c0ab7b193464c55bb857e49f2adcc023028121c602e8870ab6f048c0a04819807620629b7c59926dd56d622a83f2ab5756ac3eb55b3808e4da40a355b18b4201741328234a57b160495e55af8b02088aad6c3d50942219aad5c73d0b7556a631995a782460bfaad2c28727e1568e29d853f26210fce03085a307e556860fc871f277e567e9c6868cab3b4ec49df559b837a149a963c55f258d566631982feab2f1b9c2945595909a1a32ac9c34506f5564602a81468587034c161558f8a7214ecac6c5250752149aa25d44b0dad562e15f8234ab132d7427c8b54ab0f143c344938d277d561610d82190521560e13b85be821307540845581865649dc17e557f80c208d2abec5ab2a8d55ee3dd838a9cc7398c185830d1cb9398e73183151cf13b6602580551db239cc02a804b080239a42068e6f0b3e015c72e858b005e398440c826b2aa555e636184e8aaef159c1264ed9881a012c02b8ed9062a3a1c2248e80aaeb1594125556f8bf2109a76cc04b00ae00bc77a8ef31d12100476c956f2ae715ecaab5571a8ba088aab7c26b1d59046e13b906a81370f5408d809b0e7155b629281870a5955ae292852d2acf061c278554d8b3e017c1f9554786560932a93c5a1298d538e2cf85c0a9570cac17e54778cfe538a9afc03b006a393293ec23505ca1e8c3c44e3584a6088a700c3b7076a06ec7004d3789b64db2699c31f1a0d33d66958ccf19ea34ac69b8ccf1a6536fe3908d4f878235166b786889a6735146a78d329a8b38d493e8dbf26be351269bcd2b199e36cc1848d3699eb340c1848cf4a88b)))) (q (q (ReplayFast.packedGroup 6 0x5e12baec5692eb95ebe38987090e221c0cbd757bb872e0eaabdcc5f108495c8eb918c64a66f18cc99b57b78e261c44bdac0a7014a07a2515c47908e628aabd9c12b07220be2bd8ca732a2e2962bd7d365049d5eb6632975f168d5eae2d285af052d5ea6587975f15495e9ea3c9442a9070754a4157a58be24bf2bd1c98f08e62602bd0c1f906ca561abcfc1ed026a5dd24c4c21d043e2624b428964af3b0dacbcdc5112c995e66390836b2ef15e5e2398544af2b1904345576383ae5d8abc9c36b2eed201e23f8806aac304d40f687190c925582bc8c0db012a043abbac6b90a0e05ecbba55878c921c7cac356078a26581ca7a578f90161f3ab3ac1370a2e52f29c4d4f308fa1aa49c44c2982a219941b297388f6f05e4326813f2bf259d40cb47a9879630a43d481f514c22a5454286bb0e321eda3d4c16d2ac21d7438c87a92bf23102614ca53186630a40fa87192ac55e3638c81ed026e5e2e3239560a7274ec40e49392af130cacb735393826e4e4ab38c14f0cce59c2bc3c8b706b2253aacfd7030cca567aa62c21d0436087ca62578583e20f02bc1c1fd08ee152abc0c50b2c991e9e0a795f905d6516c3d3577f8826042abbec5670ada185abbdc1f70e42215428a8d450f921bcc4219352ad3304d4b4c574f8a6e510c35e974ead3307b4b4c83c0aef3145c999c1f72b820f040e487cf0eda4ccabbbc13703ee146442a96998f961f3c3af876d2d315dd60cd886390c64d4abb9c14f01d55dc615f8fb8aac3053c3339560a7231c8c1ae9390aedf11cca31576d82f21d12bb5c341067e0574125559d8e365672baac71b026a5d52bb4c1e3021d5d9e0a89492aecb207c9df576383c604326a2c36b29ae19246a25761a57a577ca99571b8a325c6abafc71903e65d4abaec56f0c2d5d6e0bc9332ab3b07e409d850b2b3952fe09a82eb02da52fcb0d5759826e5582baac5132ea952b632786bb29595d5e10d821f067d5d560f693bf103e20743af93092d335a640b657538a261924ac34807a9e612bc4008806aea31aec42c86d6ae9f203c417574d8b4a179aba5c09505315d261b79648a72307e409a93b10a1a4e2c0e49390ae8f0d64b3955f58c2257d2ba2c3592e715d0e38c86470d115cde0b0973728ed5d061ae95c0ae7f082ca74573d8c9a5cee09f80bb1e1957060fb95c0ae7304ec3269560ae6f18f41a25735a93251daae0c1352b81526610f83dd0c7a15da420c36f293208e4420565983f2596283cd0792cf55cce1af964ca76307e409b93b1271551be0a8946f29be1294b2d5731843a086cb1e572f9f323e7421a8fa68d1f18c432e468b8d1e1bb4345572d8cca1a32b12d62504e63b12b93c71b2e4d5cae35d86470dad5ca609183f4ae4f143c2a157258c9a19245df57238a1e1c7c3248543103e207442688430d125c863799352ae3f07e428484ad2d2951aea21946b28c55c7627881dd098d5c6e36b886303355c663d98326ae2f1924b884e9784d6094c74b57158e365122b87c449085e11048fa92fd1ec543f6b8790fcae27175430e57118e32143c0fc9587a9521bccac350fda15e094c87e53b3a81a4ecab87c26b04be411a825c27704ba09a4825570d88e6299a9f4c72303ee143c9f494d6ae1704dc0cf570982765a52b83c4f32c995c162909402947f28fc2398a44aac3558434456cf8a225b3a5fdc47908ea2feab81c71f0a955c0638c9516a8b71ebca2d56ff903e200c25756fd83765b9ab7dc549103e206c3d9945b8f720c8c15f838881f3516c07c5695a7621512af7c13503ea5a5407795eeadf314340fa83650e3e5b3c07793aead9f04d41b2871f2d9e596ab7bc161068957be09a94530a26207c40e875f261205ac0e495ee9f4b09a47d256f5a4a209ac85956f38a2202ec7bb56f182ae12d2b77c13502762d62b76c077052551a60fc854b103a4c2409a965b28d207240778196add708e414856e986e21ac2b03d30b277d41e613b826920f13fae7f59079ac0e41e485f56e7ac1242cc7cf830d20e95b9602f95332b9e0202b3dce632cf55b8e0bc96e182a24f7ab6fcf790d0a3df2b6ec17927bd5b6e09a816ca0f30c3418a90789d6f3a141858eb6adb304d45ad56d78e36142c9df56d58eae03e2618c36b06a630c2b69d2bf02e1590e1aa9642ada34c240cf569f8e4607fcb4f56cf8392241ab66d09504d23b4ab63d6c704ee09ac74056cb829e586ab64c4ef09d2062c9b056c7a15e09a477156c589924e8a96fc72325bd5b0e0a793df826a4f7ab60d3dd1185581e7f58fa49f37581c7cd53df83da4f7c0b653e38a224f8ab5fc29305325af611c837aad77147427756b9ad5255a2b5bc05f26b74d6cab456b58cce0d6434656b39092537ab58c3f70c2d524ea49816cab7f07dc09a95bf02dd5abe09581e8a55f4abc0b8527ba4f63d547a584351e995ab615f8110a59300d495e805f25915aae0b892af0d115aa641896a7a52e55fa69dc161068520f61d3865a907734ec3bd483990761dfa3ffc839107a1e3c3c187ff044555fe2d1957ead4b3eb41858fb8ad4704acb3c56a18f421df4111569f8a224b7e96f8548a35b46b41849038acc31abcb304e638442398c73983091d7505ce0b98e6e83830c5474d419f833e07040d0569d807e088a0b9c3091d6d05be0b981c302dd5a6e09f9392ad3307240cd569785d2) (q (ReplayFast.packedGroup 6 0xea4bdb8c650e325cd460d57b785ba300cbbd8c10ae73601c0fa980b2e72564e5a381352b26315e2648c56af63376c935559382a2564ab9cc1f505ba1c845ef8667029e5ce460157358cce053cb9c8c4ea567178c2dc98072c8a4acc62b85dd0b4a1c34bd8960f02c24ae4b9a977d2f6e06c410657b78e261c44bdb80e72fad5ec6bd884792ce6306abd8c2dd17be11e4b3957958c2e5c1cbca86170bc6601c2dc97b109922a12bd8d80b14de1994ade57958c2e178cb2286170bc6602c53785e30b721f4cbca87cb152a2134324868aae6b18341fb9734af5b104c14757a9825e1262b9bc51d0dd15c1eb838a7106ca27f2b83c35d06be281ab3cd4732e91532633383552b29045ea64811706d60d6452654c9a99229c2277c5e309dd22b6534978d14251ede0ea85508f5322dc16e88ac89df185c38184ef0746601cc058407068e16e42ff870d073a0ea40de81b10f6e15443d496448f6f0dec0b0981528ed1ea63d492b318ad1ea638f8531150a199434695bd2f622122277c4ef06de0a0c1a380b70c2e17fc9c996792e0e13241cc83a50f522a945698af715b607bc3db47a9adde04e43d45707856e0e94b83814b0cb6607cc0e5707af522c22b3cc61709de0dbc1a383a530354e4e1de83a5022913be30b980730160d1c2dc939303ea13bc2648c572dde19940a895bd2b2705b43b188510d16193462744ef86f6185cc03980b080e177414183470b4a16e4384870d2c8a4acc62b973702c251dcac992ed025e5264b3c839f093217c427797072f594e4e9c99645099260445425393b0466064509939314d160962958550b0471c84537582185ba2f7ac0fc1392dde5dc47e3581d96662f7cab08c10b0375fec5025819af2a2a54b438a1eb02f1db40cf5815a5da564ac09c1352b820724bde581182a229bc50f87212b81603662b8a84ac8b60345464c5798120b7462b52b38e3e07e4959866501ea5912c07cae905ba2b1ac06cc5f05ba302ac05ca9318c60b746074ce399c6020ac04ca6f2f0a287ac03cae7140a0b7456258059bb6552406681632f6d600e00b80250199600697881d706855ffe1cc82f8aa930044aa457fd9bb60bfabfdca93143e2a54ab08a52aff332d465c851316e15fce5478a970a26288230bc0950c2d5c76384870d2e395fa6bc3835511615f8e4cb835312c15f5e0f497d52cf149f6030927cafab1c4c38881272d5d02c605897deaebb1c341a097af05215d2639083c0960f0f64583564f829e0c8aa18c65d0dd1185e30b810b2dc6185c38194310216506430b82b90216520c1bd80c92c9e5da40478293043649e411f814b09a25d24bae97c1286a4eec09884b908295d26386860d01b60fdc583846b098e50d424692e8adc70ae414c5431ae924b74a1880d72fad593ea41976902161c4c104964f0992043cb01926d01ae1054b16c5ad07fd30ee21b900c98734304403cfa7061a41ea30bd4190e261c2438887030e1a16e4b0e85dd080e042cbb49483016e032430b82832c922c1cbea83ab2c5a583c1a097cd25da17c426384f12d1a30ec4038ae7186a2d1cb718c56900f1c0cbca87212fd208242a884f3100e30e4552562d8456042c06492832f5e035c08782092fc6317c5738c632c5a306abf1d7f32f2a5f8c58457f3996a5e6c5b857f18c660bf2beac70d02165da430b821b050650642038b072faa583c1a082f128695f5608594832ed25ebc06b810f04121c2438682b7072e4b5cb70c4c709a12c1e1ed975d0f4b036c235461782160ae4203976900ea042c06480b72906177438187130e221c24b0e94190e1a0a3c1a397f12eba185c97f8571286a1e94ba48345025e0bc426384f107564decaf884f31876201c5838aa502f65f52403d6ef2cee2d645b48b630c9a201ab3bd4bd03924f7a61dcb7118765b827dcc71f0e42317a61cc1f12b2a199461c47a582161c0c38987110e125874a0c97f1080e4bfcbbe828f068e032405b840d0bba03a4128837b077a0e941cc865905f60b9c3cf87a50e761d3c3fc814b1f72150426496772dce59ec7cd813908f6017c9ac8037010159de58697f316e13ee60a584d10a5a5fdc25996771f3604e4b7792cf1f715fde65a96d9961a2dc4baa8cb896b75b645ad57f586163fb2acac7212b295fce64b83cb2ce901d606b8074afe30a3c0859769080e177438187130e221c24b0e870d0c1a036c23592dd00ea0f6c1bd97cd06895f660bc9606ad1b5f64b4657ef8b3e560abecc35f2fb15fb602f97eb806a4b2abf4cb0919425f1c5b64d5395a60d545734c319862354aadec7212b795f9e1b2975eafcb144427b8b68afc307fcbf057e398be539461657e183e607e454e55938506564abefc5f305615f7610080c9020d59460eb9650afb7035c0ae8074afb30d7458657c18ab65f02bebd7af05255b8665396e116194f7e0f693df032e05449848c570f921c84bc257d595ce2a9458387210a0a51d2b6cd6d9027e2be2be9c64d0c922beabe8d019205610d480257cfac1e4a9abe6c21f0aee0bd4a1a576983ae5da2be5c13529295f2657281ed16895f1e0a895c0af8b089c2cd57c3843a086415d57adaf5a317a0d0d78528e60682be0c55d0c2d30ee0bd8179187530e6a3a817b02f230e2bcad64d0fa613cc3e595f1109a5e52bdfc435238d5ef60f8978528e6065aa3ac1f128ea) (ReplayFast.packedGroup 6 0x28230bc39925d913be9769476846f018411b41159b7a0aea073c0e70752045430b80e70746601cc0587692c1e1c640fa84ee8f63054495794de8ed3185c07383a3300e0454c0596452c1e5a34b8b411581ce0ea430b80e70746602cc119807152a19241ce8a6f14c2535c35d87c910861b5c28a8a7e81cf185c38487030e1a0454073836f25e24f1c1cc83a503d607540eb834105d24bb43d8882f161a2c2438f94f501e62a9456d8769161d20be4178b7116e62cec5b686490d7652a427984f909da2da2417c82f026a22b461e8cb7292a5dd427984ed195922b61b2871f14a520be09a8c3f1a8a32e23d8c7b1161a27cc4fd8a091612192435d851329511ec641787b1152a5f9c546482f9442288c50e83652b0e13cc27c84ed14351ec65318a972fe65f2a073c0e70c2e1c0cc0598070f6220bc456814b189e2d1c62e813501764e247814c5d86ca59147dc93af01ea5be2529c47928d122b630b980730161ec41b2872105ba2cccadf80ef18b920be30b98070f62602c073960f0c9220bc5a3814b0cb65cec627482f85ba2cccbc98c028f7714649fc47b18c2e601cc0598232e0e29bc50f977914fd045607386170bfe22b41cc83a514a604543d88ad30762199c1a78aa515b62c3c17586bb0e3220ba3d8c7b1167230cc324814b0cb65cec61247b18bfe0ec41ac86672af62dcc59d871905d61aecb6587b10f661eec41581cd071555ee1ac94bf18825e3461b54bf826a053c1ac82eb02f203acb6586f72af61ec208ac3bd02293516bfc949494a7294c502482fa9fa1ef43dd87b3105e0744b0d4a5394aa5fea456c6173016601c40188ad1a8a0e7c0fa814f06b2294c5a3813502da1d6c3d796cb05d630d26a2c8ad0c2e601cc05880303ea56545298c64915b185cc038803301622b41cf94d9029e0d645298a13297e2962456c80330462a5433383591a8a22b2acac7190cce0d646a29561168d294e33383592b2a16e40a783592d22539403b822b2d2d200e4018a52a807147ca01569786f60a5ab3bc0450199068609a81a0ace3146c2828517191d12be27e974e81cf039c30e84aeacaf0a641988292ab3f59ec7f596e51f3552ee0a89646a7bf11d463d538986ca03d40fa8c5d168e04d40b7875b0eba201498493df0aa213240ea938930194f7e279851d033205ec62d532daefa5f0432e4d6f8c921c640fd835f10aa35bca6f4c57ae4259ba277c4ef18ae313a277c3652f6d12be2778617095e1c0c1d19645040a06f42a844efa9760e9430b9807095e4cb4a5d84ef06ca591405b8c5d168e04d41cf8c3502f213249ef4c5d86ca1c8462e4c579852315aac9d59f189d53660fb81ed142552eeac994bb0c2e12bca6c8b08ac972124b3754bb8c2e4cb41b2861701ce12bc9968ddb24d65524ac994bb16da32dc09a86492ac230b41b79738a9774f1c105836f057252eaac9c617095e4cb4ac99645016e601cb07871906ca31745a381350a361324b3b560f98ca0b74608559f85ba300aac9c4ef0c2e12bc54694d985724f1c1b7820b01ce5524a5dd7af052601142649804a72707b4a5d44ef8c2e4cb405b9707300e608c537960109dd4cb69c9980a996b07f4b8147a78a1e561a257c4af01ce1872257c4af01ce02dc30b87030f4e0e8c65a92f105720e641d281eb053201dc99694f506ca11e438f854b29b220840e796d4a65b564c9964cb58f4e32d41a3836f2b3e12bc0fe83a30e3e2a94ba983a5161d567e1d184af08f207f405b96732d9e2ce265ac7a70c2e12bc65a83a313e607cc1a3871f2ea60e945044cb586de0d1c1d181f90e3e287c52996710a225d923d3c4af0c2e601c0fc87a706ca32d423c964b075211e4b914cb586ca1c7c05b8cb48f4f185cc0384af0f4e5c1cacf47a78c2e601c0fc84af0e3e02dcb8387a6ab3f0ea4acf55c190861b52acfd717152932d662e8b4708f207e4b674c5d85ba604c5994803b042306a3d3ca6f09df602450f87cf026a57043b69656895f185c2578a07301e11e427783a5162113be1d18aa70e361da41cc8adc895f185c38487a7196a0e8cc0584790c0a182497e84af075213ba257c1f90e364fa42878bf51892152440f881b10061faca318c5d030e13c423e8c510276193c2574cb581ce187465a81f90a82039c381870d2d2e0d1c978968f05720e641d281d72c1e567cbae5697874a5b6265ac0e70c2e1874c054c67ada220723d3c0e70c3a185c54944ef98260b7463340e78bc61c0c27780e725e2075c0f583a507324f1c1d180b70e1a5cd45848cb506ca302c61e8b6d196e05e409a86490d76065c3d3876b185a1eacb4b8340ae6b13bc07383a507320e8c05b973529ea0d94bca54f5954a2b6c58781790a261aec43194f4af2b052cb7781392e73196c7ff57358e0613bc07392f103ae07ac1d28399278e0e8c3868b0d2fee5a3c1a0959f85d230fc65c8b712ff25f2aac9c71f06ca27cc50497d913f54cb638f8a1f2ea62a52959c12324d5039e30b85e33016039c7dfc365300d05a638f959e81cf185c27785e330165e5495992750bba16e4128870d2e6a5d5cb0781690196030c10297cf251a00b4afa834101ce5f520b4d80703ea602c2dc97b12b2607d405b82dd0e422cccbc281352f7a1f2c7fe81c902f20adc15c875f1f7e3e5c0b485ed0542161c01a932cae6b601c0fa980b2e72))) (q (ReplayFast.packedGroup 6 0x110c2159838b08f0f949e78e3eb0731574a99ce311a46384caa08e289c7f14cc29a8627090138ee2c98d769c07011497484630156138c0f48105019937d602683151a7135ee31385330a6a122408981192a6a34e2694c0ab005933ce6798e3f1be933ce206840f19e638ec20095331c061fa4c1c805f0ea24eec9b780511af634a4138983b81e260eac1cc599307235eaaa1c5370a6a550ac22d3cf0a6614d408c8482aa6714d4207840119e654cc701584380be0fc2c20c599278138fe2208e3eb07f11ec3fb877eb07b007411f82f89c6b163471a583b80620202965c035019a03a496558398fd260de3c192bc910f168402e87d5110e4a5ca635835a7e2156ca064111842a044296fc1ff25bd60ce28e949eaf23081cbc858318ca61954afa582f877219d438a550f8c16543aab7c0b52add60b6381846ea4e31ccc304855103b211ba837d271049d3f86837831506163f82837cf99061a41bac15c63705f560a61869056b04f182c4275821b042270c32689f0b043193c32489c0b03f40d480684332041607695180dd0849606e03e967ab03318e431a8714a53f4a7cab440dd81ba4a82171c81904d61dfc3d182e2b02b403c1849188ad435a8417158138b560932942c7190d76514494286d6b0231aeca28928526a5603e317862d0e2960263529334a99f165c32f438986920bac3e994cf0711601639692c4aff71c6c285864f0d764f342a153d381a64f4abfcc7332589215e301822d10ad5fde09b816d257e12d2337c6710cde15da9eec36727b95fce15b93ecafc707ecbf157e984121cdc97857e3a7ee03fa9eec07d05be53849ee92da918705443328721078a1f2c3af8809109a230ca7984a50d115f863989648afb317342ec9306afaf1c9437457cb87ee2112ac9cef7061a3c42248c025084d0ca61168328810f12442784085810e00040424b81970228cc16e8ba8a5d7564c53f50cfa5d6433c1378263207d50c62ae856d28615c96b9297caa8631b04a1857cfaa2600b49d0806705a95f2e5de864f17b14386129826721c10b5e10d82d6af9307ec1e157bd8c62124a92dd14722c612a47e95211a4b64842b81d703229645cc2568fd6a29312a48a452eba27a4bac82c57b7a29645ac2518fd6a8971c74a2594d6af53101c23757978e121bfc30d57658e121bfcbb2861aaf2b17242ea9306904707fc411578d8e125e1e37f861e8ba7174c2e39306aef30e0419f577587020d02161c2c328c21fc43ce57658b96175c983575d8e5a1882ba9c05f0af609dc9ad57058e3631925a1c50d09ea2d0a3cbc797179d4a2627a9288a17b163485e55bf837256faa6cc1f529b15aee36196baa877180ca1d56838d865c1269dc67f1a75123e2da968282b7056c24750cfa19e095483352eb84b2431a7a6c449085e3d327b8d2eb1eaf3dc42208449085e3d5ab9cd7392e775cec22084491e955cee7a7844f236d5ce68e891bf08863d52626c61507b63134bdc51b5885e46d2b9ac4130c395b6621f842d228947ce4e589d708fe26fa87ec5f108413dc67b88431088647ca7b8cf6108563dc2626c025268d312e87e96d8967f313459f84fb18953e867d0925aae47019caea57218a0a144464655e9894a3d6a92dd25b094640ea7d0c4a1095a3e8412c9030a6ff3e8485ad0b51f513e8625084ad1f414c76af4931d26fd5c5e4d4847313bd5c0eb818fdd094e3f32b81c4ab09524542b7cc2d918055b66830916504b2432a5fec2d917f95b5609b96d1883211fc80d4b9782f605e45cb4ea98b5e09223cbcc5f05b2302a088c5ef0f2e044274bce971d515b3ea3b84d0ad2b3aac1389068a5e743fc9798ee4ad0307e4b4a4e97a0963a5cb4047958f2a0202b65c6af08293fde7f88fff09423fda745c26d1d155ac62c59178ad2f3b6c21584411db942f62c2857f217958fe2158441214d57e62c085870b1a483a87cc42b21f157562d7824aa14342c421a90a0a6ab45e42568fdaa3af10d482f51b984ca5752774cee9095a128c8eb4ee9a38212948dc4ecf80c2084c05193549cdb3b3c7338e6d094239ca767cecf095a128c7744ecf9dae129476750b5894642d2adfc04d25253aa69e48ea92b7e39da9e4d5f9279240faafcc27104ae433aaf5cea904de39daaf4d37f094a12b48a455bf84e209647455091a1223e642529098a6ef242c489890326ee2352306c60d25d21e92566c3551599565623092feab0f18f4bd4557b807e399aa7ac585264152a621784412289511ea2394a8982b0d6460a54b19eaa10c48e454a9afc25f22617c12909292b46af58c2f06d62b429f1d46927c540be81784a1201151a6bf4836b2f0d4c7698e8fd49047208c96d42c58f320b12a2dc1ed28f54fce0ff872327e5511ebf081f703e22a8a62ec50318b94ff604a828ea7f3049431f4c2fabd630ba93ec5a324f94f8ebf188d0a75f16b4b5853898176511a9a2c7ab2bf14abe32d8e5a83931f1c3dc81c928b5294e32487118e3e58fcaf445f382f202c623c8a52815b1c4c38885f3056202c405681e89f73586c0e4c1c90715294e0fe8a529a8b191c28594a890d34d14096886908a211348f94c5d8e3a510c9fe86d8911f11cc4474b69a8c652c4bcb4a5381764f8a50dc17901765ef2456c2eb03a61f04a7e482f9e9e03bc76040e7a832039a3b4c4191ed102861b2866502a2) (q (ReplayFast.packedGroup 6 0x13421f8c2510826336c2f383f10d5e36041308dca87e3557412543ef9bba2a1c66f40018a6e14d41f783f10aa6000402f984719b517a654485370a6a37f471385e9081e37b42c484a1308e38fc0008cee8bd3389c5448dfd0a6e14d420a8ceb0bd2017c71f8cef9a7e0fc2544c4010812101c6758ded1c4e2a1e01b8589308d21b61178cf30a6614d42988c9b0ff2133c3268c9e8fef2a243238a86845f33cc11785330a6213242668c8d0fe7193465746778166109a325c6fb038e074437892b08c8b1c3423084c689830d1c23dc359257230aa117c4c907ce08bc2208e37045e110426d8e29045e33cc22184411a4611ec25fc1bd0a5911ee26d928b0b12611c20980370082052c664422f899208ba20fc0170052050a1f4c0132b7108be11783e9045e33cc03483e709b612fc2f4847b07b6107c26045e9a782103471384a51a9113061fb84cd07ce01a467985370a6614d46f68de71bba104c31384a519b634e402f83f10fd21f943a88741091204746da821f0982131c0f1928f08de0134ba68d0b04a260ea1f4c5370a6231ea117c4bf08f60f9c0348cf3099a17a427184e109b60f6c37885350a620fdca3b8845269a078c26386770cf64dd42bb8017041e087c4f08873118e24ec4ac83e9072e192c322886d1b1e37744b8822f259e0a7c6cf45e980d2109400983e925fa17a468544bf89b6132425f45e9889237c2260c5a70cee15da25fc4cd0a6e14c463583e719e6071c0e886f119260fdc57a947718465ad41ac885110921d8c3d7816d061a586a23dc5f50be211ec26d841d097e132429b853118d512fe25f844909e6132426683e719e614dc29781cd038e0744378853118fa191c63f928b169e2bb409b947b0ed61d7c426816d2d6a0dac60f8c45077219fc3958714897f0f9c6798e371c5210346f88589308e00dc2098cee88f711ec1f38e37081a37c467984c90a6614c46468527088612b469181b91a9911ee23d84c908821124206959b1a1511ee26485f10a6614c465686190e4e14921f3ccf30a5e16e41f384410bd21fcc3fb8cc3085e11246f08d0b01561fd46f3847b19f612fc26085f50be21c542a683f70a6e14bc2988c7b099a21746358a790c8e31fa260c4c10156330c29792fd25d2118c27181e903660334701804f19b635846e68d9c99f7378405587f51bce33ec97e92e908c214d42988d05190e32846fa86190c8e1c9c6524d058a6a153428f97b10c3234e42528c8899f714dc29a85310aca17c467d841d07fe31c428f954899f714cc29a85311936615c64e47f58972136cb10856d092511ee22080e90a6e14c46bd87fd0fea11ea3fbc4010bd11fce2f4840107ce11046f4844507cd17a61f384410bd261541f385e900d21f8e22284492776014468c45e999e60f9c22080690bd2377422487f28bd30f9c2178cf3088215f403485370a620f442cf95430fca1f8c39d87e10e821fdc418847b0b76112407485e90fe6379c6f08d0b0156614a2f4c57d0fe6378468584db2a82561cc1c85e91b6a191410b85588fe74f04936936f0fe5333602880ab01991fe6299853519091fce67b831519f5105e2238d2287cf0f9c034936f24da548c6bb8d051a4603c467743e79be2110c6f88cf30afa0f9c25098471c7e00dc3fe8cef0fc2550c2048dfe87cf0f9c2158e1287cf10fc20b8e291c6254cc26d856d26da612c6a6406980d216646798d7307ce1fcc6668d590b320f9c6d687f31b4e4af46d6842f07ce014429b85310ef61e0439d87f92a8611ec07496e5080237dab72c0ab19cd369e2228da6999b01a46798ccd1ae537d629b85350a6231c4afe8cd38c125d72666c59907ce1fcc2078cd28fe714dc298840f1bea333407a87f308f537d66e683151b2a33226e6c5370a6237326d6c5990a6e14c46bb8dad081e33bc6e6c0f5307e4af26b2c123028d341629a840f080233bc6ff803504e25b921f3c3e70b323414224844519f6346418a81bb19ed34166bb8d2330b636b21f3c59907ce35dc2248cfa8fe71fcc39d9543080235921f3cdcd07ce0c5467b830b0292048c6824dcdb0b611246d64d7380d216446b98d1f0b22112471b4d7380d2164471b8d73088a06f47164d7380d201442cc85911ae638dc2ae8cf30a6e14cc29a85311b9a0334074847b0fe61fec18a8d49088a10bc7168e0f2a82389c31384890226050a6e6c0ab085e383a034c55d19e614dc298806930a237c4224842f1a163784aa08de71af61ff43fa8dcd1bda164c6b08df508f53736679806930a237c42248d0b0aba10bc6f095411bce02ac6bd81bd0ffa1fd429b85310b72166c23d804f1b99616e29b8531103203ccc1f585981ea3672c29c1bd1c7e033425298529beb03a405581bd1bea0332c2bc54d0c3161562228de8b0a7013469c585180d237a4aefc4451be138eeaef954280d301a471d584f888238c271dc441087e38c2034c4431c7633cc2b185610aba15e4297984f30a21284c238e3f005e00dc02087fd0fc2550c220842b1a9a37fc6628cef1c2606e403480ab25fa00b408f8e02b0a313cc2ae8441085654cac27c4411a4561366ed8142b09712b4c1c584989b610ac7074e3b9c7633cac1cc5330a6a14c464284c9191938ee22085791c76010cc23983880d314dc29a805b00d20fc46ff5839887e60e2c23c4a1308d38ee71d8e36b073) (ReplayFast.packedGroup 6 0x118c00686c888c71324006853519121324006853508c629ecb148407265d118e00086090a6a00342648533190a53545a984c10a3a14bc05d84630c5e18c4316980f03c232ec2788d871789118e3048463099e195a260c4c9001a1fe42a881d5294e00340ed81d9000214bc29a89b1191218249388463301e503c3c6400d800214cc29a800d098623ac57f940715fa2d7cc198b4115420dac5b1860908c6130257ec00d098623ac0008641185a1c246138551293e075457e94a709da18c49b0802919852bf637d8533038e074437885350b625d6457e4c2d95fe000437388eb0aa20764615c46f08020fc22d8c5330a6a314c1b58afc89832bfc475800d000214cc29785351856314c4c389850a3a10c4260841d0aa218b42bb81d90b6211ba615c6fb09861bc40008641001a23ac34488530fa214bc0e38535078a309c2a8950903b2076c3c6846f07f2101c310980d301e4dd49ea4c2795fe23ac00685330a6a14749568c9c96cb0d5442f884d2e852d8622484431be12c0631786312c2923ae4758aff89862a26341865b000123ae00685330a6214d464d86c300021b9c47583f10fc716549de84178fc6105c71848ebad9218c443648c7875614b4a8044c3898614c4006853515fe003426195fd0a6614c429a8c9b0002231c5b0813b15123294945946d197a23aa544c6d10a6a130c298800d000257f409d88c716c214cc64d8b010cbe2a243048ca09603000429a85310b1e37d46504a898a5e18bc318980f2c2a06ec65e48c78a6a14c44638c55076a04dc0ca86410dee07340e386f1029623ac5818ca491d714d429889c7139214cc64d852f0d8660c4c178715184e1a541a68d34918f04dc0ca85350a62271c4e4853319361bdc29781cd038e1bc44638ca50d8660c40a5835d197a34d434a871489870034261800083430d740d048c78c822c0a261c5330a6a133c64f8b0129aa2d9428b8137098614742a88d4703aa51b435444c38a6a2d9458086410dee07340e386f1160632aa260c6c30a3a1c540ed8550801b003426084c90a6614c42668cae898314c437881d1038e14cc37d8001001a13241fb846700021bec29981c703a21bc42988b0515121a0c347947688cf19042ca858f082a01dc6438b0488c7163c30c400d899213042338c750976119c2608c7508c611a420e83db0cf619cc33f81e50a5e0004c0780db0a62130c32b85772516226446388eb083e600c00644c38002190437d81c703a21bc429885950b1e186420a94cb00ee30b46158b0888c71c1c261846298eb07940f1852f0e2a0fdc26384e708d1119e38684c103c6119c26380010c620f7423284c90c1214c43f98c74990f0d94b5544c1899a321c260800107ee11ac2378c8b0ac615d432e4c8b87b6000464586450c62136c661d5f5194716541f84c8b8d8600040ee84bd0dce13b2643c001099a196a4e8c5630aea195a1f8c9d107e130ae1ac96aa978b14bc4e88bc50e2a13841f84bc5998611046624b038a32523c3dd49d1887e577a260d3fb178a000432086fb0a66071c0e886f10a620f6c26484cd07ee2c0c4e88caf160a11bcac395f50b2a163c20a807709825aaa1fec61107fa11ba5e2c0010df614cc0e381d10de214c43188b03899213341fb8b05195e51dc544d74518551fce00085950fe6384c2158df08fe710bc2208de08fd3062c016446383be118c27847e584024c8a248c4910aed003609b80bb19ed000667985330a6a14c400687e50002326c26687f287cf11a4235870d00d3078c263400180020f9c67987e900d22a24234846b0e12077c27840698fd2000458184690fd20f7400680690a6218245e2848b18eb2774afa4bc58a6a14c46504b038fca0f9c6798407080237b425398491c592bce36184f0950f11a42358709291521b627484eb0e12526a3fbc19128711fa60068cf30fca14d4298853718e213343268c7c8fcb003400080690fca14dc299853118d626dc64689b907ee192cb8e848b2be91f9600686c98a6a14c4643400d899e132467985330a6a003464f864d0ff110c639487e4801b000400684310d92378421f8e0a8d9310ac2168de8886300041f3806908610036264800107ce01a4679800d0d921fa4218d26d081a347c2188e0e8fd300046f0842f1be10036679800d000214d43fb84010fd11fde234860919111fa61f38cf3080e2a24c248dec8fcb14743db96ba8d9310fc2508443085612b47058d111a7a56fc704464b88d21e3425c83fd03be0fbc27845e9ae3a11a21f7c6c50d9215da000c00107ce0fbc2f4843f088a10346f845e9881a00041f8d84f1bd10fbe0348e2d087e111c6f693bd1a3d08be29a85310a6e133c638408181b611ba000c22f07ce01a4679886d09b62a242f4800d000258a42ef85e3010214d453d8c8b176a0fbc579408189b617a42f185df15120034b1485350a6202043268ca2810313cc29a851d0a3e1fdc0408647178e2c0c1f7c07d06da192a040c1cd038e074429a8b6516022f1409b80bb033201f4a02400d8a6e14d42988c71099e14746348c750c8e31da000ccf300d20f9c43684db0bd210340008de7088238a2000ccf307ce21b426d8a89108a01a42f48413081a138411785330a5e14d431383ef00021fa43f287510e8238fc24484a1094a001400681131986336c69c985901020fc42e6961d0a9a))))) (q (q (q (ReplayFast.packedGroup 6 0xef494188548cd3058433f92b9068a08e41c0410198622c3207dc0fb038a040226cc3b1029e1dc2258cb0908e62bba1c5d3bf0962200440e432389ee106414e42c78cf22a2a14ec54928f213620e1c3712205003e0e18af5001e27fc23c829c853f1bcc1c5429d87462a7c1d2839915f652d456c41c382aa133c57c415587462a7c1d2839915f62b6432481790d761c641d18a9f001e27fc0f78aff017611ea007c00f15f20e9457d8aff15ee1cd4b248399068e192456c86bb26a6217c426868b02a716e430e413d861a41aa007cb0529ee2acc39882c70536081c1d18a9f117a22ec57f839925f24bc456c8acf068e05e435d82eb07161ef43dc87b310b22bdc9f68ac1053a08b414f832506461bb4334866b038605540a992e30eee525409e800e969b4f8415d4b418e6a5922163c3a515f62bfc163820707462a7c1cc92f915b2604457c42c7858e2c161d28afa858f0b1c57b4aff8746146c54f47bf8afe106a163c7352c920d1c56783a3153e0e6456c945107e20bac3de87bf15f21ecc3cd94f715660b1c57f8ac0858f08b41918325039e1be41634aff8c16036416a87350c424f449824afd8ab6159c32f4aed84aa095c7504aeb9d16431a26ec4dd09252a867748ff694f729ec7c68f6308823df2545c38106852a261eb8f70950f111c2228f6094f729ec221844f24a529ee909844923fd280e5018443089e493a501d20f089247ea4dbc70d2e460d0a461c1f71185176e2f0861c8b9f173c2ed85768e6f110439b49b184423f84c0a48eb8886113c858486d86d2427a429cb0d06ce318a41dc5650aba179a16bc21d05ad1fe61dd87330c161c523f9c35f0c920c6a3f4c3b902b25abc3f1c67506811e369c7861a85431f8c68482b91b36027c3fc87f319b2097402e87e3199e36cc6f787e91b1a17b43c68d5f0b0e00d4111877b0f1e4a5c15082eb04611fe63f18ccf1b66366c3f4878d076e1c4c38283b90776186c5f282eb17bd1fce3f98d9b0fd21e341db83bb0ff2214c146883b16ed214e6af87e3199e33746d9483b8fd21f8c6678db31b361e341dc83bb05d62dd23fcc7e31b051fce3f18d091b36027c12982b91abd1f8e3f48d9b013e02dc15d87e304ba097c66c93e11bd51f8e3f48d8d1bde366c3c696230f221e843f182e48fd30adc68483bb076e36f46ef843d1bdd1f8e0798de28f1b027c15f8d8c8e6f0f7c4358443087e3e1237dc1f703f6280a37bce1b0dee568c68d84491c651bde7068e33085e386a378c34d10051b2607797528c9704642528627090d19163228fef09423f9a322c4ad094646922f4c051019908d611a82a28b63160413892bd28ba538a297c83b0445130655b813516410fc61a782eb0cce1aecb2587af0f723ee2117c2eb29fa04fc9a287bc83a31404948941f09ad07360eb92f0838f392472d830b1c8500360f993ee800314dc000800d0a66074429a84c918dd000611781d10002071ca03865a838f14bc0e88001038e1ca4361855103aa13b41f886310b2a4eec00a84c926c1071e0e8800d0002190437b8537039a071c3788535098108be0e8800d099608ba297c1d1001a000432086f70a6e07340e386f10a6a147c28e84c1899231dc5a68c6916062baa20bc51d0d51074600685370a6214d463884cd0a6a14c429b800d18e2105c5a7852f00021bec0e381d10de231f463584c10c8218cc57685e92eb1063e0c787e88a43011469444c18a6a14c429b8c71099a197220bc5b10a6e14c4006853318f2105c2908c7f09e614bc29a8c710002190437d86f70de2133432b8c7d2bce2bb42b6862f0c62559c97e84c10daa217c42686890bd30d1c1ac92b9183d130622484c08b63003429b85330a6231e420b85210a5e14d463880012776004c26686570ada18bc31884252acd105e1f8852f24da0fc420b852f8fe600042ca855d001a4bf429780010b2a2d82297cd2309831104685447ba92e1b5a034c72d0e4e195a006c001001a1a7c03484678dc2196a1fec3fd09a101a61f8800d00d252743f1800080d30034034873708ce14bc26485b080d3003429784670a6614c429a8c9b068e1c0c38083f700d22c14ac3847a88cf14bc34184c1001a1c0c00086410df614cc0e381d10de214d429885e919360fdc2378b0501b61a24b558a8b08ce214c07a86570fa20f143958c588bd314bc0068729151114be006852f0a6614d42988c9b0e5e327a297c4c9001a000429985310d3e32ba260c00d0e061c0400086410c621304297872f0e6e0ff437d8533038e1bc429a8c53193e16c46a7452f8a621304299800d0e021c0c00086310a6a0ff464d44c1801a1bfc38180010c62130427681df1855130e39787290cb51306006800108c71b8434f865a883b02ec6e343fd87ee01a6034846e801b00041fe84c308c60034298841d0c12324220ec6330a5e14c4c0783b9013e32fc611831f278a33021fec4c108c6003429886450bd226dc36495f50c9610742bb867b18ea0ff2364c53108c60034000858f265e32422f4c3dd07b60f642f4464588c6003429985311919130e29984630a62130c0068c8c89871304261886d09722a1a261c4c10986077c2328c750e0e12ec27644c38982130c38483f708dd130e29780010982130c1fe841d07b6191465185768c8b118c0068531136d130e31884ed03ba0784322980e8983) (ReplayFast.packedGroup 6 0x53ec4f34d81886a48a26bdc0270032033468c4d778ae6158432f4d73929622cc4bd956112f9358623b89a89a9f2374a3b88e68e2f0f6c1ee95788df311e423a89a48d0f5214066445988b2263cbfc89928863222c23a843088b3222c69a898108ea15cc2b083d707b20f6c1ee81fd1a9e13cc38b898b0fee259c34386ef13361c6c35d8549103a210c37c84591ac2265c4c186570c8e1b5421a91e89ae302ec9f34d619326177c4a789928df3353c279888b1a6a260423a81fd0dde266c38d854910360f741ed871713161fdc4b389930a6e545c37c9805132d253e39693a68df30f641ee86670cca253ca3b89868ddf51c44c946879a9e13cc44581fd1a6a260423a80d10d0e1bbc22e87eb28a91a1e4458d35130211d46a784f301a207f46b087171316264c2a4881b103a1fac984845d0df21a1ca38899a8d0f0f741ed87f712ce13cc9f388e12ace260c37f93a70b72177c34389969ac30f5c1ed8d59816e3dc238bcd351302353c279888b03fa11d44c980d10e2e15246ac881a9abf0e8447047178e2e1c7c9d385df132d356669a898108321fac406845d28861bd44b38847073a23826a7cd351302222c23a802700320f6ca7d898b1a3e238406696f29a93128c92a4d479a3e262a3b4c13f0c9e5c6a218c88b004e00641ed940708622384066898b01761da269fc51f1a3d34f63ac80fa9a6b185469a4d3992ce1ae43fb898a9a6b0f641ed80e508e134a62ef84149a4718242344d1f830e529a68dc51509fa276a68cc3d707b621a2688c3d907ba053c0a88d0b92a651dc4d94d0986e219d41a081d725f1171e2ad85670b8e1e32682c639092533ee81a91a9061a498a67bd287294933ceb1d963899df4f3c2434ceba1324704187900e89cf1c542738cda99bf081c97c4cdd8e3e02c266dd819093133668ff8cc5a05a128c9234cc389ee14442848b54998350cc2944cbf889e10dc7084b638bee0e541584b6196c25a4c5b14cbd8a1e14245df49b19fc226c265dc35d069a2e1a657c14f06b25382655c90310fa0b7447b4ca58b1a35c2651ca9505be3192650c2df18bd327eb77813f154931f663e8ab6993b061410081e9021a02fc9464c9b9916425c21590a699171104217908c98e35294bdc8c70990f287c16e8b32990b19b40a896d3285d31c695182d085470a8c1a68c7098ff4964220924298fb281416f8ae698f357e485e90970af6425263bc6530caa15da63ac209021931c61a48ae698c72f5454982df18c531a653f8c69177531bea5292a298d30b7c6274c1b97522f5cb438b2085472b4c1ae8c1a80170afc2f6960b00160a8a62cd6ad222d314e143951e988b11247924a0394063e245018c451ef130b62208c2c8de31bc4c034c45940611047af4c2d885e47c2615c6750689309eb7c8c4e94d3309c16d82d914d1309e5f682df1481307e60f904504be425260fc26b04a643b25fdc47518891e462b6879097bf2f7c16d82d914dd2f7e52382df17e52ebe23a8bae978b036c06a8424947f2fec51f4b6396c2410c12f908696c309ac8704b5f81860fa25a9c60b01cd2b860078ae0969f123c94393d525724e8a582c47715dd2bfe0a896d32a052bee06c82d489f707cc27d854895bb19fcb7b4ad9a2620c247ee49b19362426254fc4db2b0d0abe15788cf8d960e5a3c8c2ab24cd1e1e950940c8327138c0c940b98172113c22491828b7b1e443d082e48467097c2d0857b0bae0afc3c887870e7a1e8411985bd06aa358a45dc42710aa55d2364c0310d9113862fa84e1084d2156ab793d508450f56126935700d64a8205cc3d5017211247f293c12a8a15e42cc919f20ea167c2078eb304e2554c95e43d5889210048c640b9889210f422883d5002a008c9dd855d017211f454f43d5919e2154224843d08a22b6405cc85526de00e422488bb080241d48cd918d04224af41ea811900be19ac3bd80b90e712b669b7936109722b648ce8801081a465a56cd36109662b744008ad920ed2b76839976123152b66bb0918e919f21549b7856d0abe4eec00988ce953f46748ca96212335233e224843d117641d48ca92bd084a10043bd8453231a22f639d954c917710348cf48558892103c75948138c62200626d84988f8313bc95c47778aba15b432f46f38026011402494128cd709c496445d7857e588a2e5d3b7054114f62b6849883cf079c58643898a7a51920f3d47110262ba42eb8a0705be2ae458687772bfe2c44585871b0b96078c0728af108ee0e242a488270fa2079c11c866a8713142c57c41e78de6234446782d105360aac1538add0d76079c1c48ad50686522433c867d1001172e37982d52542509414d85cb15b9175e2eb9411154d175e588881315d21ddc58585130de60364950829b0e36509c2eb8add28a21f043dc876d10b257b422486d890271bcc4278b0c9003515c2bb47ef8e66187a3bbd7f916191bce3058b0c853b145cbad41c588321af40bf9443053a204c0e287ef08b9175e14d82a725ea2b721c3c179070d172e585822b04721bcc56a41e78eee281ca528af108ee182c16882ab05aa079c1de88d1119e0d1c1bd92df0a1e2c4430583bb0e4e5d9430d87150b96175c33c85768eef5fe495493ed01b22c2c115823905362b543798ae9040e58acbf98281020d1bce17595ff0e464a041c483c10de61f2c3d983248cd7)) (q (ReplayFast.packedGroup 6 0x4dc6ee8dcb2da227626eec9eb11a223cc0f687ed2a160f6c1ee89f10a561fdc4bd81791bb936364f58459135a27042b9856107ae0f641ed8d8d13b2372c32b89f10c9e4d626eec9eb08b226b4bfc894501a60ecc29b89c1099223444e6941d0f7536364f58459135a27041eb83db07ba10646c691ec8fdb27ac22c89ad114611d4013801907b60f746f18ddd244e106421b89d90fda3dd26f1c9eb08b226b44518475004e0f5c00c83db23d610644ec8d3f11e6033405d8f589bbb27ac4e085730056158400c84a1094613244e6847f13b2372cb0c86571b67050c8164da789423df26c6c47f099227326bdc3db07ba54426b9c0bb1b4d357e07384689aa32d4c30d471183fe0d7c3884d4786d65a4269cc0d1019e238c69a88da96d31cacb244af3874a10c2377c3d907ba19943774a899f223ef41858fc692c31c643448961109527261ec83dd0cca199c4e449c587b62a224d9c3db07ba36ca4a8c3d907ba2544a3b89a08ddf199c377499b87b20f7433286671a9d265e1b5974893272714a3b8956931f570440e47bdae321ef24c5c2bb07320ac24c3d4c128e6535a4c1c7f70a51241e23c8906930310649a4496784d2094c746492b8d721c7436b48e18cea0cfa244c5350a66122207cc47903fa03e245bc3a3086122b669a9274911709fc126480f8b1a088a20dc58908351fb669f80cc846f168c11b46ef92c651dc4e7464596c2433a0b2c5730ac215bc2b483d907ba05340b284c71181116e27b946a886310c422d84fb87b20f6c3d2445b8c8a263c22d899b07b60f74bd184fb13161fdc945871712ce2384279898303e6151440e9309053913ee32297a31302263c22d899b02aa24ac27b841928c651ac3f687eb12ce203c40d8d5f108e1bac27d46458862116c4cd802b00320f641ed83dd1b96262c26489830f4a501c45b8143130e2604b6a88e08863264c21888ac89f30f6c1ee8af28863222c218898f132e07f427c84f302aa24ac3228b691315191622d899b132e07f427983db07ba1fdc945896727122382218c45b13361164218898089f3346422d899b004e00641d480cc88b726cc22d86450c9e260a22dc6ef131e116c47084f309f2351a4d9c6ef131e0f641ed899711161e94bd1499788ee264c456c45913011916377898f0e3619149e688ac92c3210c36b48b387b211a2456c6ef2e4e263a377c99308b623844c18d3f13161b442b9856107b60f7422c8981083213242678987132e195c23f8647246919161ed83dd0d7634e222dc3d908b61914377962913251bbe4c781f30e36146c0aa892b07b60f744c097a30a92206c40e87eb2612210ca31946113161fdc4b393e7087a1b62322c45b131e07cc38d851b032a1b4401383d700320f6c1ee888b019a11e443485490a5220743fb93091ae2259a22dc1950da2009c1eb801907b6264c3998f71019a542c30e861f004e00641ed83d71ee20334295870907b60f742788413290511661ec83db1a45055622c88ad0dde04444c988ad08b21bbc08888e12ff2263c9f6829b1336055497a93d912cd055645684590dde0444bfc8d352f45044610380210ad20444a7492f9049a53c4b1e4111803200ac0a0857307320bfc69a83d9022226b4479897b11a20ebc0bc81ed026a116c4b082eb069a053c0aa8fe288b734d44d685730ac2196400c83d907ba51dc42089cd045237740a88f9b02ab14dc2b985610cb20f6cc10902308b6524a088c019005605046bd98210ae6158432c839907b20f74088897d12d622cc38c813f06ca07b4ab18d7328ee25b2088c57300560e6417f811102aa3634469415582f207b409a8fef05d6254c4b186bb0e321da2088c179075e15cc015839905fe34d415e856100320f641ed83dd28ee21041148f9b02220d940f68135204635440aa89af139e116cbb34155826a07b41b281790d761c643b49563136504461eb89b107b23e6c2b985610ade0f342b483db07ba234c45c81551182146409f8645216a0fb49429033204618ac2c681109bc323d41f888dc9bbf0adc9fa4ddd86c20d9448d46ef874a1bba6e6c0950829372e28e8716915b504422cc459115a0e8c6bd4dc78eae20842a44dad866609326d3c3a711e535eec1388f09163080ca7448ad88b235ec6d384f31a6a15cc015801907b20f740ca81ef1b5a0e6445688b105fe05046e38dcb12a2252c29b80d1026a0ebc0bc86bb03361d9c3b6874510c205340a8935312aa258433984c69b9715cc01582ff03de34d42b083d907ba51dc4208d0926d619646e5807d26fa242447f890f06ca14dc06883af02f204d4bb34dcb8ac200641148195005605042b982ff2cf5371e2b985610032258c4208d0926d6247c1148659303522c64568da7029e07bc2798135069a508405d819e915b369c69a88ad01a222e2456c3991b4e13cc45688b110824dac459817911a61aec0f781950ae600ac2b0801905fe05041148d0911a2196438c86492cf611ec0778ad920d522b669a8dc7073222b40bc88b29b8f14dc45c48ad87320ec40f788d3116622b42b985610ade15a41ec83dd029a055c46084c70ce60fc44684db58e1a0b426d9c8c50fee22ca6d6c3a508b127264ad94771391369ec13889e9b3f05e4a604d9da1760c248d54d7b88b20e8c6bd4d9b93d61c7c4ef4d8f87e2256a6c6c3f11161360e1ed89af13b6) (q (ReplayFast.packedGroup 6 0x1076076811111ea0f6c1ee95670e1222ca1b6c7ed064507862a381f911a505961ed83dd0d661af4ab389da8223078435d80ed032a0444295819f0ae6158432b812d004e00641b68165138a0334a8589be82cb0784096871902f226e40f99607016e05921b6c71907ae0f6c1ee86472476495c90686d7086e128cc0b8860864713244e7411182221aec0f0c1950ae61584076865700560f5c00c83db13860524c10813f205a408c215900e833f146c28b89c282230c8c09683db07ba0db408887070e1a13c427484f303c2067cb13436d87b60f7437f854d09d1044619183db07ba0444a5384f10e120784279812d138a067e05b861f06da1c640cf876d10c21b5c32389be833f04b438c80ed2bda067c21897e930420d1c36b885f109a1a2409f84ae86db03b44f74111822207860138019032a03344e2411183c20c8c29d836d09ca1c54279819501da04b420e89c5016e2c1c0aa8111284607c4af6885b2cf11076b9a948286db07542a88323832a03b41ec83dd0a5a37a4a53870703ba5b820b2c0ed032a14b468c40ed81da059438b84f3025a0c8c05b83a508621c840f895ed26121f241af83c086470c8c0b2962709f103b619181650e2e13cc27c81df07ba4a2c6e583af025a23b4472836d01da235c04a948286db0f641ed847308d6238a076c71f0a86207c413884d0e3e266c0ba88a703f203b41b681cf0d12596c32084a51bb90c8e0b2871709e613e40ba83dd2516372c1d7812d064623b443d871f03fa4efc23c88271a72229c076c53107b20f7407684d91a9d0e3637c888f11350c8e191802702ca00641ee928b019a13e40ba8dcb025a15cc01585610cba0524b9e969b11350c8e0b284f902ea372c09689b919ba224a0e2c3d707b60f748f79231094640720b2c323038a1ca4013801907b20f6ca0381650aa254240ec80cd08d60e3447288e310f613f420c847524510e36a4f8505071a224c4cf80bb08ea3dda1c6c4310a0a04b42b985610ade15a4468819b118235ec45c419b8e420dac9994165918a13cc0e2940706461af429983af025a0f641ed83dd02ca34d40aa83bd0e42066c47889a911a21064a2189cb23e61f143329215244e115c416419b82ca5fe40e2416589e60714a03832307ae0f6c0b2894111b611644979443102e1dbc1d284311ab257b20b2c4f3038a501c19183af025a0594478899b08b2238c30188a32e9d059646284f3038a0c8c0bf8533075e04b41d284310e4207c420e845911a20e344d094430c06034c40b974f0ee21dbc3e8866303360594ba4438d8e4205fc35e8533075e199426b88170f8a1f443e1882d07860b041c648d1886207c4096872102fe0f641ee947727c60f043e7876d0f8a066ca21813711711076218872102fe0ebc1ec83db083a1e944d486032e9e199426489ca883b10c444f92750839231627983230d7a14cc1d7812d137e12bc22c899f28861f14a3889350c0620b4451c72115e512be09683d907ba12ba346cf591b4e3dd2191c1c5025a0f5c1ed89b5280e23a428b8f71074a10c405b81f12bda4c243e4974906d623120e2c323038a04b44e9871f0db226d41d284310a124e7440f884d2832187448885b906d21a320e2c323038a2bcc27b939d10362034a218459025a267c944895106aa59320e2c32315e604b43908459134a0714301947112791fb623f96f0895f19943338d0a88770f5c1ec8dcc864710ec09683d907ba0c8c4d48d35137e277c4eb8941113e4a24298817f019e11e40fe89cb196a51dc413895f09b22332191c32302aa277c4eb894108b711cc22d443b89f626a4257843b0c06250221dcd9b08751b661ec83dd0cca199c4c944af82aa13ec4d483239b360c8c21dc9d7038b10ec27b8473038910ee1d7812d139212bc4dc43238dea277c4eb81ff08e605fc191412d825a10ec1eb83db01923dc221dc43b0fda278c47989c107b60f741d284310db2149c3fb897b21d6234236cc7ed13c62704284843b11e60e94218939d103a4c240f987172522276221dc7ed13c623cc0f9812d138214241ec83db07ba27c429696d713d6206c40e9629101a4c244d6898113b21fdca53897b03aa077c9f380b7021904b63f689e3138214242b98561004e0f5c00c83dd114635cc32b812d11e6033429680bb1eba3dfc2508f86825b22dc451891b0fda278c23c89c10a1207f42a28821025a25146b989f10e361d5c40e884307ae0f6c1ee82dd28b21b644bd87f70a4a10ea6b9c12d128a228c48d8ded1ae610c416e8dea9ae7228c6b98ded914604b44a287ed13c611e44e0850903fa1514410875728b22bca6f5c3d707b6453c21b915c9237228c48d8deb025a25126f5c7ed13c611e44e0850903fa1514410875707ae0f6c06780fd089e10f48a2491b914627ac096894505b60b7448d84311bcf2d4c427412d93d6379ca388d35135a1fb44f188a308f2270428481fd0a8a206c406802707ae00641ed8de90a4a27640969443019a0e744bd4de987b60f74278956d09d1379e30597869bbb0f5c1ee91f7095a491a6c6d02d094240124e6c3d907b60f7480d902508aa404a3f6c9eb08b226b44e085730ac20f6c1ee87ed2a16363426489cd1bba34fca0389d90cae106423f9227246a110c6f1c4ad1ed606e480d4ddd93d6270426489cd11a211644d6802b00320f6c1ee88f30286) (ReplayFast.packedGroup 6 0xf6c1ee84a11bc50c8e1eb83db07ba47b48fa864713b611fc191430182fe00340f081650ae6158432b8459025a0f5c215842f083a191c9094027804e0f5c00c83db26860db4a859485085603347ae41c5801a05fc0cf85730ac2195c0f0816508b203b409683d707b60f741d087f70a4a360c1b68647085648320bfc1e102ca116407683db07ba071418083a10fee05fa1d0c97308e625a2180c1650742110400683011b9603b41ed83dd073e25bc919847f099225b21d0c30103c21c9c07683d707b60e7c1d297f90862249c8a2861f05b22d4c47f43019b960f320e2c30102ca078401383d700320f6c9a181c5280e542c0668f6d08563d720e2c16507ae0c040e2842b085e482a0e2c1e102ca11641d0847301da25a4180800d005600640e243a183c2116438b8301001a03b4015801912e60f9c0e2c1c50742050a1cdc4a30372408a1b6c3d707b60f748f79231094248ea0b2c165001a15cc2b0839b0cba0db21cdc3d707b60f748f584a1244d0db61ed922e82cb0034076812d0ae600ac2b083d700320f6c1ee816506da1fdc6e58d3f0cae25f432391ff248e128c6d9436d82ca078422c800d025a15cc2b083cd0cae1074323836d004e00641cd950b0d0d0e6e1eb83dd0a5606e466c436d87ae0e6c1b6441d93b610644d743cd81da078422c839f12de10644b44301801a03b427984fd0a2e067c38b896f074223a20b2c0ed07b60f741e687f712e60c041ee83db02c90c0609680ed07ba0f6c1e687f712e61c7c00685730ac20f5c32b8de912fa1acc323830123fd0d5633383550d110f360f080ed08b20f3445c841913650f3609681e108b20f9c00683cd083a1064b448950883b0f641ee96cf12ad0f9e4e9841913490f36ba3812c83c30034076812d07b60f744bc87f713ae0f346cd89df03c247cc27e83d707b20f6c1ee83e7135211cc20c91eb0a864e341ec83dd28ee257c33388cd029e0d64b8f868883c30f741ed83d703c247b48fb842f24090786096800d01da25e40f0841d0ae6158432e83e0883b191c1d089ee87c30f6c1ee92350856491a1e6c1e107ba0f6c07689790fee003409685730ac20f5c1e691f3280e195c4f7864724ba491c2209206879b0f341f089a8879b0f741ed80ed12f21fdc4eb8419079a078400683dd07b603b44bc87f713ae13f409685730ac20f5c91891ed0a46489c32b89ef0882191c92041e1801a0f741ed80ed12f21fdc4eb84fd025a23c40bd81e113be10744d48419099247cc4e584d510222024a7988cc883b0f741ed80ed12f21fdc27d88f1004e0f5c00c83db07ba033444f80bb07c247cc7ad8f6b08563dd21f0c3d907b60f741f343cd899247ca0f0c3dd07b603b44bc87f713ae23c40bd800d09fa04b401383d70032150438f938b0a4e206c3f583cd12825dbc4d484fb019a227c0f080bb1eba128c48343cdae6605521cdc43723fd0db61eb83dd0d19067e0cf851506da23d20f0c3d707b60f749189201086e3dfa0bfc3a10a4d05963fb928b09f205d407688df001a5a6c096400d81da25ac006839f138504461cd8430801b03b44b5812d0e320f741ed87f7136a140c36883d702ca26e42928869022202dc0bd800c82cb26fc36883dd07b61fdc01383d700323dc408881950a56542c0664111873a2392076c12d075e04440b2871902fe239425780ed1a7e26d428189bf0e6611644cf974f0c064b1449a40ed81da15cc2b08657022205940bf98211372143c47281e107ae0f6c0de83e28603143c2158435131e5c9a0f0c3d707b6135a0bfc1650ae615840768657070604b40158021004e15bc1e683d70ad20f641ed83dd0c8e145420e830102fe07840aa82b1049e115c1f041e183c2272438c81e12e562d944ad445782fe03b4296841d02ca04b41d1843103c2363a1f1d637270a47d421e8f6282ff04b4076811102ca10746f08d3f0ae6158432b817f08ae22da1f0d23b24ae483491091ab22424414315811d07c20f8c2d185ef1d9d05fe28a86470e321aec1eb83d907b60f7433286670db225540bf84d926b20f9c4a844578a2a1c641de972b10be2134a349742883b151c22b83d907ba51dc0b28515025a1c6435d8111075e1af469f88e70a6a107441485ff07b20f6c23488e311e2180cbfc88da8d7b0f641ee96ce8a8f115c1ec83dd28ee04b4088899b1a7e134226cc3db09b24ffc4068859245e110436a44d9886a10ac929445782ca145409686470ae61584076865707ae0f6c22b84d7a476483421a926288af03b429581bd1389107632387192ea1078635d81ff1a89059607683d907ba0784a3b89cf022223d409689c306da05944ed84d708fe204440494f311a5059607689c3022223d41b683d907ba0784a3b89cf0a6a059409686ef075e34fc20e89e7135e1c7c2398543103e206c42688290c0625240aa88d303fe1c7c1b5946e86db13cc68f8d1a83c3044407688f5138607844f38d3f1a3603b408888f503c2279c69f89db025a270c4b18457135e1bbca21881110120db222bc45913dd0786076811111ea059409686ef13860ebc1ec83db0a621c7c22b89db09ea078440d88290bfe136423489ae89b313d4bd381e088af04b438f853101da258c08888f502ca1bbc1d783db07ba559c68f841d0dfe1c2427989af08e6150c40f881b109a20a4301894913de0554b2185b90c41)))) (q (q (ReplayFast.packedGroup 6 0x24a4391843b128e0e7c49297c302f202dc1939474887708bc36880f8886308bc1f340f9928e23640c880f8877f4c243e483be883b08bc46c893f09e6144449d950b07cf600cbe1422f927e08bc27983e7290a24ea1f3c22f0752143c4a3422f873a24941d489470d760644494871d045e1f2442186d70c9e24ca07cc3e7127203e41d543e7832224a40bd8507130e22aa193c19112520d74455422f832224a4a6b88aa83230c9c1f38191083a24841a688aa832310744908191073224941178932883b10741cc8925068e087c10d8add126e22ac0a883a32f86236405b96dc883b087c10d81cd867e0cf438081cc832306441f3c3a311b106460c88327874a251a14fc29f064d06460ca8029002e064445581410732249410f821904360f9c1b88375124223dc17581351f2a3eb41298fc887cf087c10d88e112420d3417581351fbd0646324894281f3064407c43dd8e460b7cbf143db83da4c4ca7e43d998de58f21ebc2f1072d0f2e30a97b8874316ac142936687371a4c34f871486db06e4194c0ab28590c0625484a323a907162d0858104b217020bad16902e33f4c0b2c31520c1055e33885b682ab0554b6c915b0856452a0aad15922c610cc8a3412d8a0214642868cb08223177c66940f9843e0874366839681db2f7c5c040d389e213ac361852c80572ee458d8ba32d0e2efa010c58907c900661ba85e105210036010800d099e04b406980f901da15cc015801905fa051c1cd895f139626fc4ef88cd02ae04ec0b2959d086227bc1ba81111fbe0bac4bc4021801a00842ed80d28043003426780d30bca03e40768573005600841eb856900320f744df89df119a05c40ba81550862093ca74837504060a440a183a5299e2a820bac89f01f2257c09689cb02ae03b493987231a6a3584b2c4171801a0714069c0f901da00341b680d302ea0e6c4af889f025a13ec26789cb119a277c0ab81f902e21d6c3af87af103e53e4116894102aa1c8cb8b854a82eb03a49b5830102ea0034267812d01a60db407689cb13be2334336815727ba53840aa875b12821ebc1944175801a03e41eb83d91a52257a069c02101f215a4126836d123223ec069936b0741034e1d880ed001a0f64b1492a9121223e429b80d3025a133c48788a9122a054433694e103f224343ad875f100a1d1440f87ed02ea5b5c48884f9123d0db603b80f901da003409684cf07420f6c27d8301135223344df89df079607e4239836c87b70f6c466807d113d0f6e03b8300874300341eb83d91a5224621b6c5092e1103e607c800d074201dc357836c8743003407c86a7001a03e41b9801907ce4dac26784fb0ac208a41b8843107b20f74a3b80ed0ae600ac1ed86af028e0e8421d82ff0fee115420e88bf137e34444dc81f7300a1c8ca7089350ebe0b64a404455803200ac0a388a9121e24244868911027611fc4e6443b87ce0064015800d01f20dcc0a3936b099e13ec2b082290876242448a84732dcd10ee00680f906e60f9c00c867507420d140a6802b028e1abc267856104520dc421880ed083a26e43919071117d10761eb83dd263a3ed460f825f1f410e8600c802b001a03e41b981470d5e4dac27d856104520f641ed832b273e60144668919074226a44df8feb1f365b9c09d826b08aa3e721f3c00d01f20dcc2b0801904521a9c35783e71d2e0cac0158019028e59ea1f3c02b07ae00641ee81471cda24321f0c7cd077d0f3639188228743003407c837108620f641ee9477119a272c0a8816581da003426789bf13be04ecb6092da81f30f641ee94770736272c466815101f224640b280ed001a133c4df89df0e464f749d8889f11e213ec4d483a12fba01dc2399448874300340f180d9273e067a1cdc00d071b177c30e40f9801a07141c688cd07b20f74a3b89cb02a205940fb83bd001a03b444f80f900ee05c4267875f13be1f2c391944925b622b46b0438d8bb600321b6c3d707b210520b2c43107320db2076c0ed02ca00340e2c5e5087503b60b280ed01f300341ec83d70bca1052076c0ed038a232443b81fd001a01dc45f88cd08b222e41c6850901a2151407c882101761d5c45380ff0746543c3d4416582ca00341eb83d90736177c9b58414873703b4466416582ca03b41ad88a882cb0d1c0b28430860300341eb83d91a5103b60768347001a5f841cd412d899a0032076c347001a00842b48301025a0d740aa824f01da179414b412d825a0db41cdc35d08610db6006857300560bfc6844301801a04b41a3936b08260db41cd867506020e842188731074a35dc35843a18c3a49ca1cdc077001a133c266834d12aa256c44189530a6a05440fc812d12960ebc1ae813b02aa10c40b5892307461d6c067976d11b90db6006812d068e15cc01583d700320f741ae84310e624bc41d281d705fe051c6bb87e3263a0d344a9432381a211dc9e59782860300342b9802b04720bfc47041e195da2baa096c35d02590716267800c833f19d41a1417f8e364efa0b2d7e1001904b61cc843081db0d341b088fa804f1adc35a8558801b03b40968573005615841eb801907b20f6c1ee800d03c2059422c817f0cae071401387f71a7e25f44b4864726b210ac1f084a30286408a013c00d03c205942b9856102fe195c0cf81c5004e04b41ed83dd0a560c04191844306da48d41cd8f7286db) (q (ReplayFast.packedGroup 6 0x1c74a1597c90f9e1f1c3ac87f10f322054a1d93d300ee00c4980821b043e256456e89c7000e180c43983b3041e244c11b84d50f1627843a780a12ab50c860038321131a268c38e85370c065f243e787c70eb21e6440a86fb00ee244c1c2839d12e10e1610c821b2a2e199c4f085e105250c869f9897f06420e744b24321800e180c26b871b03fa14c406783b3043e086c10e83f1132a10ec481822d0df6430c8628385064110ee38d81fd0da2178421d85010a9110ee10c821b10421d5cb76933a83930c9c20e80070432086c1d181c905ba10ec4bf898d0a6e180c1ce83a903fa25944cc86bb0e361c444a683f105d626542f08291068e22d40a785012df51c4600383b3043e086c56e84d5130a2654332939519690726003821f0436226444482d9073a0ea443e8885114a1aec0e4888115ba135444a88a10c921c420e4c00706920bac0e487d2864f10743e288ef064e0e8c27d4327864e0e8c4c84327864e27723e2c41d13ba23443e289ed074a2644193c32727d51f1628993eb13220e643e248d189f60e941cc89ed0f8b52d44ba441d883a0f9a3d7c43b19560b64444443b800e0af416d8caa883b0ea422a841d043e0864b7e9484883b15c401283a9074610941ce889d134e25d44f684fb13221ebc3e787c5087610744ea40718b1e197a036c07100d923362ec85cd0aed2326071802c89331aec24c48c584d6160401a805f01ea4d6a460c289264916f62de9622890f046424347f7a5fa1fda45fc70d0e061ac245cc0552a551f7e3ef82368bef16ac10d858f0d3a4ad4c0785c58bee15da2e1c6330b2e566417d8015047208a22a9c5c50aa6170a45bc35b2d3d00360068c9c9167003463b45c7801a171a3c8c00d0f21173e00685ce8a43003429043ef801a0fba3c6c00d0f19063e006818e915f0034be74185801a0612456c00d2fb1174e00685d28cdf003433748ab801a50f2454c00d3061229e006979491470034be6489f801a57d244dc00d2919224e00694fe911f0034a834887801a4d1a441c00d286921ee006938e90ef003496c485f801a499a42dc00d24dd2166006932890af00349684855801a4c1a416c00d2519208e006928e81130034044402d801a00b22bbc00d0aed0a7e3e587c70f661ee414f40dda546215487e80dc902f564c790480f85960aea3fcc2190052005c3fc880f1023051c7c9480f8c8a087c4078259225a0c2c8bb480f8c8a086c10f90c50616434a3fcc1330c8a087c10c87ed1fd6096409ec13d20ad191610c821b0c8a1fe412888058d4e1ffe1d283808ff315d42b186a70cb11fb610f821904361fb4826830921b51fb610f821904360c54b3247cd843e086410d96a51f1d1f0e21e844f21cd1eee1a58361115d1ed610f821b18551ebe38e97c889b3136448b47a984a62bb23cec261110d1e6e0218e348df70b6c42b466d80ee58322b0c7210cd90f5e2ba8560831306241eb46398086203a26ec63909b907fe0ff86fa8a7309f4c1a418b8a721fe2043c18b010d1dc639197048edf00046a04769800237923adc00119c91d160008e1e8e2f000470c46fd800236ea37cc0011ad51bbe0008d128db3000471046d58002381235ec0011c2d1ae60008e248d6f00046fd46b3801a0af400393a08d130d34b61468780864b0a338c3df2d2d183630680808cdb0dacbe345db83da1eea0d0c1f7034117061b595bc8b6f0d94bbd457386ba5a622b7c5870ffd15a610a8d0c87630ec43da45618cf24a9a2acc5172e41151e82593c88a870d4ca724519a7aa4c5a283c1e1207e41641308e768a03143c4cc44fb800e227416e899089f301f407b44d9800e0b644c843218f3a1e6c0e983210df9135e35986b90d76262226ac21f04360dcc47044af8bc60a4a23fc21f043611fa24cc1790ed111fe1b888e0864f00942b8842509ee144428789d511de5a0c4f642d7859e03e638181d925e103867d3830520f5001e07c8327000e5cc416b847708fe2272003c499064e038407c821f04360874a8982cf0e12077c1cb800711fa240c1d183a511aa52d448e400781f2544c38694c5043a086c986895d01f203841938499043e544c384821d04360b3c0ef83970e1a531410c84af12ca13541a382eb21b241d445a837b2ce617948cf85810b421704003957089ab086c10c828f2b0a01dc45a94dd0bca2652257c21d04360b3c0ec94e90aea087c01482190ac6005c1d183a502821964b734499864e03e423f95130e1a53144ae965306a6232a16bc2d70436087498689a6864f0c9c07c89dd08ff086c10e930c81c303e410d821d261a03e416b97310932038444e8477134d038610f80f92a261c2410e821b059e077c1cb870d298a5cc4128801701c2087c44e897512ba11fc4654499864e2772248c0d12fc511fe175807d1d65116683a9083060a3e7a22bc89110ea5e4c45044558aea158c32f443b840a500c28f84318dfe154220ec6bb0a061064a0a42d781ca185416b4327802e158c9dd80f92e62086c10e9513059e07642ba8c4d064e600c7b843278e06158c00b8551277606f47b8422f9fb641a4184912e832304d403e816e81f308bc07c800d086224fc0c8893b2a161ccc11788d90aea087c01482190ac615c42b580170dce1474956893302924eec49c8491093224b409f89b10832408c250901a8323107411788d90322) (ReplayFast.packedGroup 6 0x12b49c1467b826200b21c4c3890cf615da4a0cc19128231824b4c1f913f9259e39986208d971b2c2bb4965894612b47c0496382524d824afcefd1e1a1284782495d8dca1c524adcc3b2041256677e8f0b086a3c020dac1b50a9e08324abc957095212ac8e04957a37612b48ee4955894e3fe24a9c67d0cf215da4a8c5f50e29253623c8a768e5f1cbc2a846a18612460234ac6950d421c524a5c02302c525261858f42924721740d681a51245251eb778c9f001d25161bd89438d361ab438a494186b22b92337c66f0d6124feb6f8f4e927b4444887842b222524ee20a84b909a124e69518f70926f16cc6d64935897a034e0698526830b09340c2882d03d124ce39181a0925f1c1c37f86b0925b06cc0d481e892533e4482a830d20a1249e25c93a2924b23e47cf492382c607a2490c66f1021247e163837e923b21e42bb491b899a0ffa086c20702192466195954a85df01742d082ee922b1794ba549139036093a479c123005904f6479813c9223244409d813f13e524464ff8135142d243e4878f1f0af63c72487c5810b0e3e22486c72510aa1ba2484c30f062641aa477c3ef11dd241e1879060920723ec1a148ff9046131a47ec18f09d923ee380870d0c3d23e61878313216504066188d53020123de6248353184123d652282d914d923ce18a8ad886431c8c19048f185ba2df2477c5f5085123b616d82df17dd23a61da873510e5239e38a86e9076e0eaa472c8e5061e0c0c7f248e59fea0c248be48e3a5f6237ea54915d0856453a46ec1590261236e904840f1dd523662528ee6912f088444b826904d63bca46bc06f00d607a246ac12f0c7a52aa469c627022123462be9294919716249d648c184ee168467848b58046051a311c0470c45229645288b52066129c80348b58936127480748a5a05e40da450c48f2a960dcc95c489d81ca4d3244cc6752dd1225e835917704e23ab244ac425084617d427645c585965f7a1d8c3b51a1221d431b85c480db0ec4036489187624dc223fc3b108fd17de1d885f687370ec41cd488d876260aa311c3b10c45139e1d884e691170ec466d400d8762003234bc3b10d2d1fa61d887e891130ec4617488587625812440c3b12f6921f61d8981890f30ec4c074877876241ba43ac3b1305d21ce1d8961c8c6f0ec431b485d87625342094c3b10251216e1d892cc90b30ec442e4849876221da40dc3b126c920561d8885a8d570ec4355481187622162403c3b125691f4e1d8929c8e2b0ec438a41e9876207a23e2c34729da5894af5447b82f21aec23d47bb85b20b6c53547af80ce0a14a0546f78abe179a216c5670cb90ec6216958f0ded05f60be83b08f3358bc11b4743850655f22a5c09d042a01742a54711852e4ce237dd80702764baa2a5c7430bad15264fc834913f9151e351937a8a7f164c13f93248a7716ac445432183ee0c82280c6af070110b6280842c8a6360dc41b442d885a111421c8e06885b38542168e228a0314ec29f93110a0211142288d148a0334942238e228817036c205846e89f721ec30f44d78e4e187a26ac51d2a11121640383152fe911fe022937088af1c7428d80bb034110ee1a38b4118390de616e82df16fd05a62c988c0822304642518484803f163c35295e68003044400092ad003d0446088843b003e05a410f821b0e021cd422b977906f104460008111003d115e00382bd0f5d1156228914e8877506400f4323862a3f7a190c1512b85007e00f889c841f2b741bd401f841e0c8400f800709f60b6c4ae891713d20dbc1d283a311964f1c4f688ef2fce2772190c323064110761d180cc87cf44ac8b4830b20c10c8618e801f02d213ec941837b06410e167878f2f06163cfa1bcc379183a0c82107c169041d007e0b4801f09f6083a193c5e50525083e10f80290432005c107906b20ae0c34408420f841e051c56c420f86160c540a38fc8803f007c00b820f012e11fc0b480070432086c19382db0f763a5c3578320864f083c48b4321843e0864116d14120b20c2c893420f86ea1794ac2416988aa0ea41f3400182d200041078571004a10942ba821f005208642b1801708ea133c9dd822d028e19744d589b10c9a10ac10f82192046466418490a8845b11d44ce420f88ea11e44d1401983de146c6b84001883a21e41c28327114a22740038575043e00a410c85630436087400b80010032228432c88750282192409a820f2ee22a22000c385064e2294003888d0c0605a4000822d07322212116c21f043608b44408add08fe0c8444a88a110921994b80422d90fa001c10f801f0432086c00b822d05d64314820809712cd10761d18385911a22740b4847311321ccc1c2839d110a222419388a5111a05a42b18571002e535422a88912776225c327970f18b90e1643c8889064e2294446816908e622642678456864f22340b48563004a15c400b8425277611cc44c940730063d5a191c3a307cd0c8610f821b15ba11fc44a887511420b1633283652cdd083e10f8219026a07267ee8fc906163e4a0b4c3e707460724193841d02d222649f9888882d305a410793f307522792107c3a9133105a600380cf043e086c190820f0a6207f438d838512fe135c4a686030e222b7448189850a960c8c40d82c50432086c2a3826104ca177c0b48994870b143c9f5420f800e086410d898d1346))) (q (ReplayFast.packedGroup 6 0xcf24ecd77f0256506457497632a0a0d041a289ef289a0e024b6c2bb1a260ac2095c38d025523a624f896d240d21264248d3f13ba09744ed48499db64bcc12e89d88817102c79e93e51e6d102e20585a9a28e113c8b3440b8892110c8a7412b82565064b148ae90c12187447d884f1092102c2478d1500e616a46a08b4c88170d0c0eb840a90930cac1968a8a88b7317489c412b95d22d34474861d1682030410f80c7105a0324a0c83b92b6e1754bc688fb04520d0c09582f31092196422d4ac39d8209a4841445b88b627fc20689738a5a240e68f8d17087e11148df445b92e629ac206852d120504ae4748ae9283218745a680c1043e031c41688fb06864bb420387c10baa08a409594832f1a0324adb8b41016e0ee415b83ab27da1c9c26b88492f7218cc27886e909e62bb420689ff11c6116cb268ac308e65432561cb3d1892539c621445b93fe2b0c22d8c5529762d12561c2d919a62b0c606872103412bb6694950d15da59345e88b1f156a15845e049039a3e57dc69289ca8257030410f80c7105a0ee409589029a7f322c217826904a63a4a474d419070218741038b4d1a7e2ba4bc6810f109e23a406b86051a8317544514d3f95d20cac19780c1043e031c082810313662df269cc01b0495344e1c782ba969b2d345a0941915d25d8c08588fb0c3a0d0c4f787af09ae4f64a0883aa969b2ba419592a928320e0439a82070732042c30e8d13169904ae10f81050206019c09581e89a6b420c65291b69a53272c47c8d2586ba2bb2571c26b239d2b5e13d89c091575d5c455412b8256220a22dcae315ae2b9455f845b15bd31461b28c509a430d7c1ae8af8989b31348874d17a3a246dc22591cc98bb44fc2209132989b46cc62690dc95d350645744ad185665eea4a0cad11281307615683969717438c88a91c5189a44fa574cc9d1682307468b861d171651c42069357018e03040648727255a32742e497130826101c26b978d2ed21814bdc822900ea30ac62e8577005a021c2938ae91a3d317610e8c5c9a330e7c1584b8b97165fcc68b4b8b971632745a08c1d871a30725c5cd170572346430e838d019216e464e8b41171531762b8800725fa24f25c5d44712e62e2c5358c5d2c9a2eac5c386672b412e2e5c58ba729922f4268fd1db237611048e64d198c3a4d5c64e8d189a3704ac0f44d19882630aa49ec93d11c60afc86f90e30882437268bd7350215345615593ec86a70d4c5594d13aec602b430f4d119a22112c2268d209a2338bc2278d169a1b36ac567c44f1a010d461b38351159d342e5d58b8717260fc45d64cf180ba1684add4ce58a2e146c64a4b9997162f4c5e883f11731336e1ba83aa99b32f4c55a8bb9174e5ddc58f4cd396620b6458f4ccbafbe006cbd745a78b4e1c5265ad54b05253276a0c8c9c937321ec4dc4caba9b6593221bc4371ca210d472c4437889e10dc76e49b5936a3a9c866825720c925ae9c1896b272e229264ec38d06f931de13490b698bb2ac4b438a989697143c2888b4a989b0afc93e4c3b9dc2059c813438987121c522e3c72d0b8d30c6115809f00ce520c46b413d826604f2617d7d505f130ae0f090591cf6097482142f785ee087c1cb47a98c6204c20f0c1e10f5209a41338e8e98430e4c17d40b38166108a60fc8d7049503162ea8576817f02fc062802c9833276c76d8671085e3b2a4dac9b51d2a094c7414bef872622125efc8792a6d2e06247841496ff1b0c38a4255813e2dfc130825519952dfe04f8cd704ae35725a1c22b0492206e04f881a967f2d0c59f4a6b8a1e29aa5bec3b9105a00b40f4812b068919de0c786768ff31fe44854b65862a45da583c14f2b392bce76191d904e242124c6c10913190d4e5d1835317112bb65d08473174d2ba65748aeb8a22142458d4ae99792141458f47c58f8a3b1256ccbd915762eb45df8bc711870dac4614ad380360ffa535c51b163d29160208ef693ff0d841ad836315d127c60a88d4693df182cb9149eda2d23f4c186912a93d721bc75149e9a27244dc215913289eb13d45b549e78aca0ffa4f2c42f1edd278ea9486b085df099417749e18ab64ea24efd0ff13bb43e487749db8ce23b524ecd0e9086a43da4ebc207276527562128f7093a718a485949cf8ada169a4e6cf4d2961272e558835f15711a0655d836517b1169e2d38680939315fc2bd914e938f01047c949258b0e5ac247cc92511f20c4481649c5938a0c1c1898fe4938b40b418291a29387254c1a049c192a60d124dfc2032c5526e62fd8576935b26b414742f78aee0bdc44949b584d2097482449b3811650a2365c5890b1a53d486046c7872e1b1c3654471815611c24d7cf9b13625454b3d49ad8b5621da4d5c167205526a6165828e934f1b1c1cb49a58e0e17ec4a949a38d9a5a124d0c7270c35252e00d894a933f21f49b0499d83b60794083499badde327c57b48998e6222624ccc36f053126565878b0d15b60fc45694993826a2cb24c8cbb12dcd263e46b8246931b08040df49898e0e0e4c1a24987903621da4aec6df12b926164a9871493030eec16892a100d625c24bfc06b049925f6845906d061a3e5a4bdc97b08291a8684486a11ff925ee266962c92f31c9443a497585920d124b9cb25175a2aec5ec979d17a525c640d824c92df0c2418a910c92db12a4452496b914a) (q (ReplayFast.packedGroup 6 0x3f3424d8fd4900315b440048eb85a658f2457cfcf1b06455a2f8c90908fd11564a8842686970d2c56a435b86c20d345c7429d9f9645041869126821b0434799845522950436086844b089a3cf2086d171089e3ce2012c36106b60d2c565400d881e0034012810d01aa375c6bd8dcd004a00349988d7b021a035414e43578be217d4355883a801b0094006886b06ae1cfe9e383a3074a14b21abc00d10d600941da8d7b06ae01249f8855d2be622441d2820b040614b21abcc432c3e23e40128d7b053a35ec006886b09c2102401283b5108a31c41e5842500ce24dc4a189510e56369a0cfd08f11d63c62012c02527e2165c02493a506ae272c1a388bf08161024b9a88af01025d8c2af855d001a35ecc0e8bc5084a14e49a88023033e052c17e89c486af00949f885970abe1574205800d1af65cd4b9c886b0e7e2f1463a9351070213340a5955f06ad1cfe47c8de508490d5e39f8c9f1b1a4092012c40b08125cd401283471a9e5d8c15d89391a8a26da048c7250d610096b9a840b09b210240068d7b2e720e041bb869b0d5a1a9cb3083b912a200944358bc5057624e405a8d4508de5884270896d06ad009626695b313fd00362078413001a37a45fe8de908120244bb1800d2e6a00946eb8845136f02044db82a2804b37a4b9a802519a537a6006973881230034b9a8091081637949e38d9b2e7209d45014bfda78e133c4e54b458c66197a0c9d059168a3f2a006c40f001a0ed401281932c4e5d8c103960283270034b9a80251af623e4204884508160a746298a7b074a2ff4a4f820b03252ff66cd8d290c9e2dfe53f842188f2324214ec2bb0bf2262a0b7c72b16fd00966bd92a3012204340128bc4812335ec95188f9084a00962ae93f1057500366bd837707720e0434d86ad12a21a9cb9a8409099a0094422816f2ec6022c0488bc501021ed4006972302960d1424b840b184e327c4af8443089240320b7c0252e6a379420540258702133c6bd837707721a6c3568951068e5cd403b8c4717624a8c2588425084207dc009801b004a23e406a800d08162ff41ec96ef065605bc4d1875d0ebe4c243e593db192230f414e8b6c9bcb102442280ec9bc7377432f4de1873236f26eed77d10f125462f88950885314f42144dd781b604320c9cc4311f20ed4024889107460e640c94dcda7e215742124dbb9b765c0a17ac2f506893506bdc8d409b9717c42fa89429b77136c98e4db389b6125268acd15008200f477c4dad827604d458d4da786fa196cbc44d9b979e11e4519490992123e4c1888fdc81f311ac07c84689b1f0c248954d83862a41726bdc40f1ee135de13a8267215d07160e28d738b0255c24ffcc6918fa04ecb738d8d092e4092483c9071fa507260e49066939727fc4e5835d06ca2eaa6b8c97906ed25c643a89709ad70a9c1d54ae395c6420a056c46b08d221140ec81e301592d2e39886751695358668982fe9ab33f4c18a916896cb0d6c1b08ae083932d947ec413d827a0722683cd07089e375a60bc043182d1f0e3e18f248cdf1c943374d53889e45d24c2c3b91309353e0768d478576351642289389a83209438a4cf799ee21125fec7971762311c2398bfc99cb138438a463f8c7e2f52436c4d125722a7ca3b485390a62adc6728ba890a721b44294d3f8102334e2588c4706ce2ec2613cc271775291601e8a44982f00ec01f8efc82af250c0ab808111dd1bde6698b468c7f2e345e794dd156d0d5e31f889e86a7159c37b435186a60d4460b835715c122be47c8c43115e03b268fcd1f17a934a654a82db182134965a88a1f08ee2db268fcc0f05b62a4a68bc89f08dd345679980391f9933961b58bd499a72c8416c8b32993b2b742684c5d862a454262ac52d2e050b4ea8d80672a3203641694c4992a622aa621c01526d115a631485689843123c2da8518981b3f64833830922592d362bf8b4c972f160413596a0969b56ac1f24b4b86e260025a2c309224d2aa638c8aa894d707b45354b418a2233921aac72106a91e462ae8790911f2c0c447485f9606217a59ec63b184107ce0f9931e89ab1ca426a47ed8e3e4e2a3e6c04329d51b163f687cc810f1b140434b03ae620002576c093011a0254000802c903708ac40d4ae983da2c0a554c3592f1529ae0a897f68f0b09943c2447f9f96416418a9140836706cc0d4847e94d3536c5358bd293df339428a8b6e9373536c6728b56927b2aa45a585110a1e0d9c59248f980264d2a451c8a308825efa451d1c9085647423d4cfcd20b60c248944689825600044dc44d794d2135a2d2d15120b60c547e644d789ae2e8a291c8f92a19135e51682dd16f510ee8db8ff5095a474a17bc6330f5104ae095950b05ee0e9429184cf28325fe4104861d09ae16949d997350702042c06393a52ed223ec1a1843b1856043c06a8733255a147487e840d073e5f7c344893d172e2c4a17bc61d025608244d997f90bc617242ea84132766043c08594832ed2032406387ef2f1a228c3028c9d278e0adc17b83aa914704ac3f788fb0c0a228c1a24689816e0adc49e8b7515561a2458949d993b22b941b08ba6825718742ef812a93b30d741ad8ab493af112c8b1412ba832276415b93ed0c3a172457488fb02565cd4bb4834513ae5dd24eed1631dc209a485649db86825d5c41649d993b2042a4e1c9c30436) (ReplayFast.packedGroup 6 0xa5c0364ad395f20d7c570406d98562e2c12a873300da49ec31086070c125ee42648ad3082901b65c582550e6604ac31087130c0e1824264841507fe5524102806d29092e2e2ef85e3171630ae61589ca9887110c92284a320552e2eb9c85e312b630ac14789cb04aa1ccc30f92ad0c0a2e2a273c4bb09cd30ae9e3825584aa18725fdc6dd073509562ef825486972544974425584aa2fec14b89cb2c56075c1a5950506852fee2f18bfb139609525fdc2550bc61cd41a588fb300111c6052847084ab095430e4baf8af60afc3c24ba5886a3afa298c5312ad1255e0dc942c84ab178c2e485d5080e5ce44518903037a02ac47d812b019a14b4027872704aa4ab46a0495592ae3fc44aa8ffe97174bf445140af815e109a5abc47907990d6e5ab835b15c92d5e1b2835d18c12c2e5ab8b0b089a113c8ed4b0b9eaa112c7a8435b86be2c2a12ac12b03ca09546e8934d122d0d2e1a5835a96fb4d742df4b61910203325abd1bf237611447a548e191c20092515ca2b13e923c64788ba4960b3b2418a8e64956321f42494aad889239aa555caab06220c1c73c4aab9d760c0c7444a89a2f641fc18591c0950f2a1c12d82731d212a1e7518261219128ae55882dd1555274e5d582dd1705269613382731d0125be2278ea292b7013c9d24929934614a23fccd170849009601287f8922f28ac5d78a30907320e411148a3914646fc8da91b6921710f48e346db8db6201a47cc5912775131626289628fd31fa48be482f88de038ca054507a0c23a94136913883c3141c61581e11ce906a69a0882f227101b60d4806c87ab16ac1ea48eba0ca09b475348bbaed64d5a448c58f0bcd1f4e3e9926a8837017c20d440388062112435c2e925710d6e1ad8ab9069e2ab21adc36506b51fe64ad8cba8fd3474c18590828f0f235ca05469d8d3a1a44408887900e11b6e31786db00e11cde183905686970d841b1834a89eb1c34a61412d825a142c27a4677951225bc49446599e120c247a24645a00a50048ff463f90d6158e39b85628aeb15d423c970c8aeb2fec5364563950e482c2248f5c8ab3186499797b889b34dfc848441f8a9a35ac295441d8ab22d5a1a8c9d320e906ce24b88a4833f47fc1859182831f42ac25090b282eb5a2c0cf41578c2a58b2045c46d27450036209800c80cf063c2784065960a2812031c1b7083d003620780650812018c0d981752fc2003408282b901160ed41a880671696133c0818045099a1a9c06483a5073214b4b3084d90052346c0948157114a107226cc88305f215d44b188a519a6242a032c40f00c606cc0ba97e1001a041415c808b076a0d4408184cd0d4e01944418d1b027905d62078063001a04ac0ba84d90116019c44180c10366040c08280450c7e1fa409582a30ac518fe34d8b7d06ed05d620780630366003405b863f02ea0d4466795211b2e3664a8f83031a550d4608181051b0505d631f81b300c6133c0068103020a022c0338045016e030420481750432547c9f8888318ea22fc2ae87e90252020498e92fd06a227a20bac12b19ea05d434988ab0c8a346cbf846458546064a31fc00d00c6040c08283770772360c0d983770cea0ee403184cf001a040c082808b00ce011406480c116fa087c56e80650c8a4dda0bac12b117e11fc69f817482af220c06081291b964bf433b842702ae1844311c3ef09d901962ba87f912c64c72031c00d008a025c6d39735081e00340228c4300c6050c44881b907760a840768da1087e3692031c40f001a011404b9549001a011404b806300ca02dc15c8cf505a706c40d381e880cf06cc006804500ce025c2678103020a086c441840f0c461fa41694623801a01140338097020a040ca8d821b1106030406486a70c460b4e15b82d28c47346c09487d30662528445d8527114a055415c841dadce26c47f5843f085626dc85141b3881e06ca163c70d134906ce0068077058e0df40d9812b020610749e3964905721c0c311840908de0adc1698b61176218fa311c37d02565a3c22d441d83660b1c1be89cb083a158e00680c9081204ac07480b7056e0ae447582d316c235ec37b8b8d189a2e2c0a7844b2c8d10764e582c706fa116a0d9c00d008a23e420e81b3001a011404b806700c6353a0d9c9cb058e0df489c9133001a01146cc88f9019a06cc21f913a858f373400682c70772040c08280c90c46022c15b82b90f0e0e942b181591895158e1d2812b1106086c2b1821f0aea196466989168f0f00340608103020a04ac1dc804507021364441882d1a360cf41a0870d0cfa1e1a6e6c2c7001a0ee40458105020603243118dcd074a030402282b91bae220c4168c4b8252528462584d11bcb14aca4f4dd78ac6087c2ba8659027937361c089cb08b50b1e163800d008a025c6d3c3a32a910b1e0068045012e019c00088f9105a310c1c082c7067a0bfc1ce95489b0706dc3114d7b956e2b1416c8ae69a37049c68d4c4b881251da31fcc4b0c7d35ae1f78714912301140d181ab1121353eb9a80ed12d70adc16748e98fa6051a452c96b114a12ac4744cd39fd609ac12f966697fb2ff455a4cbb955a0d245584c758e1e1c143584bfd95322e3e55794b51575256e1b08cba92b325644ad843d089e400a56ac58128be088a565cd6b057527fe7ce90a9061a41ca4dbc26b194924de31495509213)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x279c5e249638572042a25ec4bd12c53e1e186910a846b0afc03082349f0b160c2bd91769f031a8c7bfc3532a6d21dea4188769ee731b42398c909edf0ae467a4e4da142423a21bc4371c993bce5be82771cd937b66fe8dec9d1f4dbc74749cf939e35024d6c9ad05312bce4d896e70882121624291b121820c2481e46cb8d964c82180d1bb06023fe2136c26d15e510b62ad842c87130e242634ef1a2ea3bc412e910691cb3b9c740830b1d65116647284589dd7138c0594eb9962e3baa75bc5810afa15ec8604b3f9d723a1c1858ef48ad315a47b74ac39d6e3bca2b4cac3167e167c335907720a642ec2b490a29edf42dc930830b234d2cfe8c7909d06164882282c50519592b9685c9035061246a24b4c541167d07fe0ff896894db07fc57281f514d93db639386e9114e5e5a7b5c1b72f613d8e027822895cb07fc4b48ae493d710fc8a7486f93d621bc73e82531d21027688c809d1ec13cbe2278e409bfb37f4b664ecb889610d480e4e4d9daa3b2c21e8e4c9ca339847288eac9ba33be479f830d1e5d32566e8808b0525323e78c8f7d062a3c0a4b4c1fd12d132366478c950a0632327aec89509d53d6e0d281409bef0ed46fb4efda7ae25fc1684eef9d4603c47994eb59f0639541388f1a95bf580454e4acd959a2b7a741d5c90be124a649483aa9aef3b6c77e841495873a0c777830b1d69141e28389a5934a2b0a571cf5b1aee2b8a7add16520c209bc89c4f57916a10927a6c2db17e93bae63b8eea9e7328742878a229e4b0e8c1c04f219dce3df407791689e0b206c1274f01882601b2460c57f1181171e4f08d8512c904b62e3812c98d707ec9fb80f696eb1eec52149ef85ba2dd24dcc9b929b627ba53aca7514fa11d46354a7588e611e453a4efd8a32374276cc1472a563b62770c26b04ee39724abcb5f12ad09b61368eeb04de3a0a1fcc3f91a2d3b1603b94089c375f945b64cf1a4323b8485685b12491323e27b850f191d32c628484fd0a2a32c260ac25d19e123de60a88f68017097c0054bef84c63b12528d5491c35171e2888a5089ff1bfc27f416f876a05ba2b5c56b0b8d1e46581879091e7087c47941858436061249ac1dd12690ec639883b08a9700c42a544ff8e122fba096d589025a13fa76ec5d10aed3b6e2e884150b6a0a4a25bc647096d37466e88292982b0dac60a4ecf88123b3a76cc11f098d3b3e20382989d9311e4537474b80663874256874b004138d671a90d29d8b1a1446846798ace19e4bb54ec3910e4a8240ac22b013e205275fc22b1d635eb414843898e020e221adc35b08f25c1a753d38706a6217a74ac00d0f893a4e4a685229d1f103420782989d173d9c7c18f1b0b62395273ccfbf301539d668d82f894a3146c5284e0d9db2394a234c46908d61c0c7064c8388ea320a308c3f90c2211a2728c3151ced36766ce90369307260c1d54e3f86e60a4c16597ae9c6f0bcc42f4987967a5ecc4c340e388da123c0714c81952611d46404c73950a11d463944b78cca0544af284b69c6b3eac18a903e9c67103c1494e319f3e42ac25290b29947328c5eb4e2fa2d63f5c25291729c530a340064e27802a36d6a5585672a8d13be1bd8db509de1342712c3a302952bb665b84791529067e0cf908e8127024c5768e2385521aca710d00b0612461270fc0df0a4211aa70dc0011bb6148204ac0950019386639495089c2f1924694cd2917ad3856c0586491c27583c54a4e119dae0c2c7584e0fa0d6434c12b8eac9c1b07642a84e0b94fe11d46364a8f81ea03cc7264a518a0a32c2507ca0f14a22a3a056cdbd0159382600893a498df31bc6de4c2fa94a253244bce970656295a08dc897217e046c74442cd9ada22341668c2e94c70ed41b7887790ee0a4a52bd079027929465108a97296a298a507c9f914a25d1c50797e714ad381e25691469c0b217c0ad86b38d660b3a58bc27704d63a0a58acb1516462c5c1f88b24996b0dbc65a4a51952229441f88a5e93f327e450389fb07e22822701cb3305b62c826ffcb23017628d26fec27704d639f26fdce6d01de257a6fbc3b906ed2306460886699cb1534672408b811610526fac4cf070137c6bdb849f229137be01b80411cb937b682d914d04e23a8a6f5c0c3019600b2661c32b1ad92d9e6ee865c883b330c5b3841c81c711ac23480e32ba937a60778f209baf12e424b4dd1aa9610526e6c0532a9e353a53bc27b262925364a68a769b6b0dcc107c20f09a1369e1c08da584720a4a3a3c7472a4d0bd66da82f49b4308ac04f4d8385260dcc43b4d6b83ba0e441a24d4f85a2217c167870d0e121acc09193f89a7f5b1c830916504e23a92695d06522de09c47534d05916a051c416812306890bd642f82cf03c60bd43594a77a7be29da464c4610829037e06f88c88ca300842c48650916b004c45a4cd3905a0d1265dc6c31a091ede37f87b698eb0074aa34c61af1e540a5b7c5170a2a2c925b5c5150a2e13f45b5441d998610725b3c4fd0a2e2d9a27fcb6f09fe2d9a07dc0bb01f52ac6249977d1561313617d977d11191f9e3f38236989700f478c43898e0e1c3438783889857128c85545f58bea4bf25c5d44117e909b61368279216d2df6908920320621284805496587de13c24afc95f12ca57a47b14af980ba16845be4885920e44e212ac123110901b612a84cf1716) (ReplayFast.packedGroup 6 0xd401f8e6a9d3f3a7c857857f211d3a7e2c0858d23f5346668c82ba9ce740b481e8e730882403a739c40d1d3e103c7394e9f9fba3a7c07a902c9d3f40ec75b8f0d1d7619ac74f4ebb8802405a75bd03d089240b274fc2b91f513a56021858104d6555a738d29f2a99386e181880a9c1310f49154aad955a39026a8c7331aa137de115809f2a9201ac037892c837f077c0ec81be9bbf18c425e4dd583c60d044bf4dc3a81601b26d0c6a30cb534161bd838104f634126aec4cf2b3a5912473c7e31cf1215e38087070e1a215a2e5d5e1036e172c38587130e0a1c3c1da88e6865306dc19445cb8572172a43fc09f076e0ee41dd83b51006357415f8d8905d630d416e887e9abb0ee41da83bb1006027c3cd82eb19aa37146e18b558af61e123cdc3b707762f922e5cda107720ed40128da11bee2d546ea8d5d013e36643cd85ca96ab368438587050776104c20686a316aa3dfa6d0d53d1d7e027a3e9c10502061f4c6d082909b03334c1a280c72ca135e606c89129aef44a47e6830d22a135ce27b850317a534ee80884a5243934869029213094a403220dcca51cf6420420d908a99f704847ad4ce382620e024e6c1310531096601d82590389242e4e691d112163d3a46ec8dd176129e615e824a8af31c1c380881b0af10da653c857506d2245a465c4ad119531466b995ca8f3716843cd877d0e7a163412985be901746c462880e919c641f4898880b235e09ac67d8d212326468c07995731e9200fc2178fef233206dc6664d2199f6314489891a301ea101475d4cfb99f64622628cc51231246c467dc44123453146628840f1d753146671907d101646bc3358c50901744c42098ebb19f6338c83e82690b1a101c8d1919303a703d4bf6409b9016074c04d84b48a63160413885309a1f1604aaa969c8b631604138805f0b61024633a809099f710348c44ce3857246c405c8f48997f09fc655ce0928150bbe07882ee992b0a249d24c7589b655ba628c40123253136143800c988b0a1c0984b8b84f60e0242bc715073651f442b47c19a76123c3e04b6797160d7c1ae8ac695a72b4c6908c5081bf037c9fd40f783f603da5aac3b92a7a2d0c0364ab180ba095c2d845fb851217ea531c6530f1924762e997969073161c41c46c1885a165c48e46bfb03e3b2c80484392005173e3748a450d821afc2e74a53897a07a2148c2910019291649786e893ff00ec01a8e46939f094474a49af8d4e4dea059d311016606fa4c4c55f0ab631d4a55498780fa1fda4c1c1f914a525ee0fb866506d635e24b3c5e312cd24de006810a9227003408748ff876a53dc32d81308053005c0148146907b20f40a548e1a1d2311487748dd825612c41b38c46918f23844e54877982e29123fbc36129c11bfe65f94451a1d1b3e2c5858d238119ce33988fe855b0aec15683aa846b168c11a46c7a3fa47ac21c91f88d8b112c6c0467baf822d9a33bc281001917ee13f828b00d916c601a8ce28b4f44b474f827120ad15e619982488ad33c3c72382711e7506660f780bb033113be9aa914e89bb4cfc77841318262042a1fdcf3f089e4542098cd95021604c4141828904a204ac06380c101920adcb1e857907f613741b783c907325e4462686cb0256101c2b496e713623e6cb3d84b100be4b2c09d84411f4d137626e839f07f604c42f28283080e13ba2b4c0e9135d137609885e505060dec20394832ed25f6c2b443fb826217442ee85e5051215e414182b72c7a0324060812b07a2520c2d8836f07920e941cc949f1bca313426484dd11c6039c1fd85a712c916c6098820913665da4a4183d10bba1794144857905060adcb1e837b0ad2386426a86df2622238c073895d0bf60cbc4a985a7800e19dc15f86c48af310340984569856e03241bd83ab13120e5c0c4821f110513764e792fc87f721f426e85a687a3082406d810e8707491421a92268483140cb388b548263042c0648963052604c41d282b7073e090493c983d2b9a330c2af93f50c2a49b44bd4241856e258c047825104820dcc1c184cd1aed0e0e34180e908024eec2bc96e7027a59ec7f586771f3619ec1e888c50b3e55a40198fa910623e5449b85b08483258c149821b2ed2520c09883a50182023c128837b047e220c46e824107f603a420093bb0aba1344259848d0a4e10749748cfb2dce59ecacf8035085e27fa120c29304725da4a41812b04121354394960309922ac2098c13112c60a4c120832b040e4c144c342418262258c149832b167a23541a3812b24f21ab44a1881b10ee09041d580c1056e04ac9ea860f07961fdc4c1812d2bee311c65594a284832464bd7801d29565df4463860c8263258c074813106de0eaca4182b707060abc14989a3072e4ba410d82410dfe1b1c2cd84010a5654242b4413192c6520c15b80c1052604c4a7b8cdb0d5a1a6c1c189a3072e1154411954b0d9e0824c1246cf81d224a42b4c12d0ad104c6149821b2ed2520c047837b040e0f241cc930525ba298c46b96031226224c2ad8565084a1b3c098848d2776325243bc209264e21da2d6c5ad2b2930e62b692e8930f0f244c3467b8cf604f2411c7091bbd15a67f58eb70ad116c67d390150b6240e233dd67b1fd63e6c33597531871141670d97e50a0916c62d88e7087f71054268893b07f619ea03ac82307f601d24f3c0d701b6)) (q (ReplayFast.packedGroup 6 0x276a389c09f1bc5096614982970d4e0962387cfa51cdd1bfe30e894c84bf0944006825e89bb0fc45b8426584a2003212fc2650dfe097c22784dc84bf099474b825104be09dc12e933921d9097e1328e9704a21c3c12f93391d211c3e74b825126723b4a37fc6ff04ca3a5c387825f05723912387ce970572395a37fc2651d2e0ae479442659d2e099437f82b91e751bfe13286ff04a23a5c99c8d532679099637f8e9704ca1c3c15c8f228e1f1bfc1288e9726724cf4132844f21a11c163188df28dff3a5c37f82b91c8d1bfe74b82511d564ce44b746db84f6262411446c5824654d2219c6c5245a10cc92545fb8c12211441745cbacaa152e418800b8f1e4a5c00543bb84fe4e1a1dcd6a919950ed61e593f485db130c2a8418186ca0602150d1650b3e454a12cc09f188a0a5a0f2c5870b0245d20edc00f027e2a62051c5ef0145045647b8acd15e1027e1508115013e08ac0ed82ed1c65076e12c871303ca1c140ed83bb076a244c30f80ec876f3d6ca6c8ade85434dbc08a4259822a4dbc6ab82591a5e0a846d78db70612365a150cd5704b20c5469742599aae096417682a11b32045404f822b07720ed4719837e84b3027c1768da90b963404341825885430a846d482ed881a0452150c2a11b2e36dc1508d971ad234bc1898dae8543027c13185b9068e0454115870507721c3c18f82a10b96340417689e3052e33444ce8db914490bb61dc83b525050a8604f831f05420bb41838dae854334bc04f82630b720d1c15042edaa520452150c22b07720a5c6748cd0822b0a842a58115054302dc7b7411587760edc08a8dbd0dfe0a8208ac2bb05da17ec04a82ed022a0ed415083b907761bc46834115822a16e4ab245fb822a16e404f822b07760ed414b806d133a03b2176c2a105da33fc2278d9285db31343898705022a16e430d809f057e1684150857f079e0edc1dc83bb076a26743cd880305d60bb46638ced19aa4aec31282fa85db1c4c38281150b72186c150809f237203bc667887e822b0bb42fd8cf5016e0a841db83bb022a1bfa2fdcacf05da338415082b91e1a1b6c2fd89ef199e36dc2278d4b062638f24f7cd030172371236dc6db1a0e0a822fdc09f07720eec1da825b063e200c2fd8b8713de2892567c2ed1a5e33845678db71b5e0c541898d570db63662567cd97159e0c246ab4acf9b2e34bc36d83051b311b6e1448dd285db33841768dab0542338417685cb159d152e68682a08693380cb1142ed8b963c346b482a1079e027c1dc83bb076a152c2c98169264a4f8415985fb10061b6c71c82ed063e0d246c48cd5057e03bc51e42ed813e36c46c582ed19ad1b6e04f8d331a05152e2a585cb1ad20a8436d844f19f238f41858d7499f335a46e246db9a0633e41858d268a97172c15087130db63442176c2ed0a953dbe2e58f6e9c73027c71c8dc49f3b18c49b148bb8b5622ea7c5c4b905493e0e31e95dc9ec31a1413c94e29a0b42cc77392510a6248723ffcb532899025e02480968ea7547400a9598817b014c10c86a7107a215c682409da7c20a2464a933912b6004400a802f1f3a3e2c76a8f610566453c88c809d01de02f43a992970ffe461c6da90ef1b663e0a3ffc28926723e2c3ff9213061a3ea23ffc2890d4a196c35287fe9f174f84144895b1f163ea4144895b1f5a3cf67d08f3d01e2459a7d6c6af0512256c49b8381074624427cecf9d1f530a240b4895b1e164ce4806844320553e76144895b26723e748a78f3d0886459a7cec28912b63e740ca893712223e8607780f51ef5385e1d28e169f3b0a244ad933927c23b547c5ce5908863b927c1c40723cd3d7e0958ab68feb12e43fa48d18c3a28ca1e9c26511a1028e1e980a329213d4e35793869b67017c2d1825d2b151fd66d980230fe93d1679080f101ea3cfa5fbcbf7175a0b6c5394f09a45e494c21e8f7c9d6f3adc7cf80331d013b0e1b98b3d128538fe1308faa9c3f0cacbf84e019c024dbc78e4e019c023c247bc84451f06387c7c5830f278a3d4a70fce01062a3c22700cf79088a3e0c02a93b71c023e2a4f2cc2d13c9380618595c71e8930b66168435085e47ec21cc4391c0230b42178d8724a20c54af09028887330b4217843924913826aa4824c9c0330b421a8e01212a30b421a843d05723d7a701d29904613806616842f26de42ba6c8c6e70a5930b69158445246e30b4ae4901e985b30b44f28d87247e4dbc18a90a493cb364422489e49b2338247bc4d839af24eca665c57f2ad11b1622086c4898b075c26246db9c021b6a20cc729083105fe285817e983b1ccc9564a6d86e6003243bc3df10ed1c2e1658cca831b063460e41ff94da15040ff44ff8e1613fa65ac3df11c5091e12685670436156c7618246883f107c2964c439b060a624cfc9470df524d671f82988d3b163c34e4847996a0a623f5c0451c3d139e273899e8fcf113c62143b1899224d210ec21d07611bd61288e0283230d840c842cd9b220b32262c1e309891b6e36d933488bb1f9c1f944198d865cda0bfc1f902fd0666068817b083206643b387eb101a117437a88469f3706ec2964b518a5a18fa239cb6d08e62d427c8c441087e10ac91c4edd8bba3b727adc1ed03de07c44fe4da79b4e0dea7a4c13106ed3c3604a899c9de30a4c1c04ecb880e417275fc0d9111d3aee1f488f29d6f) (q (ReplayFast.packedGroup 6 0x2eea0f9c13503da07cc1628e6506c20d345c442c580fa03d45ca8bbf296a2ee20f9ca5b149e2a0c53e85132971070e1de8ae1026a052c0068683068e0dc40e181f3145a296c527826904ba0bac18b967d2c9d07ce09a807d0ede07ca0e1c347026a33240e181f31459070e737825f04d6070c72e41f3826a2e54bb98b88838739bc99c8e67250e39a42cf8b4d005e00f41148e410ab6382203dca4100f62b04162834503e62dec26b800d00fa097c1d18b2d029604d47378b6504d639940e18e5c83e70b142a181f328324baa0f9c2c50a862904560807b07465cfc59683a5180207cc603434580f61794162854300f60d141d18b2d02962b0409a839917c629045bd800d00fa2d946648e6501d60dc40a78bdc868b135c2f092ea858b0b14560834506ba2fb21a2c3a500f61cc4162834726f20d141d38b6516f50e9e5968c0700f60e9cb9f8c00874f2b042899453103a4c241cc8d9f17c50d162a18a4100f6133c4f742c58a8629041628c0108f20b14600807b068a2fb42a18a41158207d42668bff02a20e9c2a29681103e1d7ca04807d16f60fb44c943a780f614445968ac117fe05442a18a41074e301cb8a807d11622dea1f6c8b100f50d1603d84cf0a8629045ab8c00858b133c03dc543148201ec0fa8ac080f701ec560409b880e10342fd8f0080f701ec5f689a91806150c520809b17fe50645bd807d28121d8c42882c5074a301a162c2c51809026e601807b17da1cd44d48c050a8629042648c01068a207c3af809b00fa2dec2f1941b17f211dc49b87ff22710d1660284c91802150c52084792cd5026e601807b17da132460087350a8629041a2809b08ee2deca0d8bf8868b30144d494e1039e1c7c601807b17da1cd42a18a41068a1d945698b7a868b01ec5f6854314820e8c0c88b2c81370944601807b17da1cd44d48c050a8629042648c0129c232bc23b814d17ba2fe433f860907ee0ff469184e7025e0d142fd944c80f726a4602854314820ef40fd872115a23004560807b09ae2dec1e2807d0f961d7ca04848c80f7150c520807b0a8629040fd8c050e4226a46018ad118021ccc56983c50f962134404875f04a22b042648bff12f6540cb9694090afa39c203dc4750a8629040fd8c050e4226a46018ad118021ccc56983c50f9e1fc43ac87cb109a094456083ad1262259c2ff860917f214dc068849101fa117c03d807909922ffc332815112f65cb404d83ed0afa55624b3cc0315a2259c6004ad396a650da568cad11352594a568c54308f229024f7c479180126a66028365158124de1b7974717b922de32481351ce51cae2dc825e8a8704ac0848c02891b13245ff4109821212349ea82b7126d1236084800d02564c9c7b98109001a3404246932701b25f740958543116e2d622a1c12b19211236084812b17750966016848d11f904266839411012a150c2f285431a0e04244e689ef1bb20a62084c5431a0e096413d8109117e0acc9fa41098a86341c68083bd13de0ae406c8227111e18cc317810915a109662a180950bca09622a1cd01077a2b4c68394230e5608ac11c854302561344be58f732ca5150e2a18af48e57001c6808d07077a2bec4ce870d13520dec39580951b4a360409885dd26f526a668380d9059e0acc06c8afb13520b3a395c227044a31149bd8cd28a87308c2a18c928cf702540958b690e5604c45ef97910cf534361d2865a9a033404683c12b1805340668080952609340e09c8c969a0304ac6274b3d9efe1c9c5ef497da26a3a8489e853120b1127e717849f1faa1274739432392fa0c8c739830910150c8e185832289570cac59e449f9c5e127c255916c905f5afc6808c69105e31f2680d6bf18c619346344cff99fe110c22790fe99ff3cac2208f2699f3077c77595f30ada345a04fc09f1e9102f604f80bc99eb027c7614ced813e377a42bc09f10ad23a604f88e8939b027c4e64ce3813e338a360c09f0d81311604f8c448263027c098467b813e19ea25ec09f097926b604f89ac99d3027c73a4c1f813e307a5b0c09f16c1339604f8ce489cf027c2734c43813e310a12ac09f04a92fee04f8bfa8697027c1a54bdf813e2f7a496c09f1259131604f84c48f0f027c3c3469d813e1a7220fc09f083d115604f845499c3027c68d4357813e0d5a66bc09f1b950b4e04f82d299ab027c6a04951813e2542668c09f1bb925c604f897092bb027c4ae4923813e248a4a2c09f12891a5604f8694931f027c4c74921813e248246bc09f11ad061604f81848737027c1cd488d813e2232445c09f1115222604f88889103027c440487d813e21f243cc09f10f1333e04f960290e7027c4394637813e18da42ec09f10b904a604f812890b3027c42c4ccb813e4aaa355c09f0d55204604f8810900f027c4034715813e1c520f4c09f03d1294e04f8a52998f4e9499c80111b8517de04f82cb0bed319e3268e72970f0c4473948dd82562372578c4cf0a592b7e44393f4959f3b1c12e90e2959b2b3471f8e60959b09cc12d8e5e944b47349268cf10d0a492234bc09f0d2d2676009899c935302544d44943813e250a4f7c6550ca63afa4f1c5e5053126760118e2292df0acc9ea491385660b3a47bc5231afa1162283c2b90a0d21fe35797e083e704d428995ef03e603cc633482f827639ca3cdc1510e465d02178c01505e2) (ReplayFast.packedGroup 6 0x96c566933912b65cea2b5c6af04a2177c0e184370c2a21fc1d28d290746103457889470296240c739864f16c910de35781c30e624bc40ec97a883871cc421b83710ad6070c35783a30b9b0944006814b0e1d15ae12885df0ad64e9c124825e807b00f401b80431c8510de0e18251001a1cc4b2493c72c4a26942ef894c83870944006873103864e9400a88f519562d2cbff8437013a096e567825b04e63a6221bc25119564e94009895b0b9a176499c86ab0d222a1c75e869919aa10da348c2512786256c79782511956256c10c87c30d221a8c74d469184b61a442278e5a8d23177c66886910d4a23344a88ba48f87232c18687d51c923a343c785d705663a72355c25119564e9400993c30bbe17342ec821904ba09cc3e192ff11de1aac4038faf21aa0c3487247c384e6094465593c312b64ce43e1927b0d4a256412e843512251f0e12e87c291eb070c39888f50d5e2422489d0d7061a43ea484d2f103b2244a47ac25103860e644ad800d25aa4e9400883a32786177c99c853b06e2342497685c311ea39b41398aa091eb4f1c128800d001e578c1b08ff5035224420e1c2512672003412f88f512120af44988899074613340a589370ab6157c126801d038524de12f825111320e8c0a582bd267200341148011002a09342b381c3a6c23bcc0e149318b2e08a41cc80110b86342412683a515f924263989103113234242cb821f0e2523d6398856b0c364e9c1258ea90022547444c48e191c21be458248e19cf6584c72e48b1867239741298e5e8e1f251c23bcee10e1d045623b811491230d1c2f189bf0bbe272a443c1ed06ca5b6a2e7d47f0b9d21ee304884e86f30de447a8a3080b3052c02c486581762a7242dd16504f23a92415d3a300e60962414c5670c5e216c127414980a6533c1d4814887df13b43548afd07dd206ea4f838089f74ed42c7872709f5095e8688eab04ae41a2407c80f01cd20560fd8dbe8fff143c5e447fd857206c40d38c4282c700046f58163041a2d823f8cdad153204fc55947e18d6224bc33a8b428ee71e44624476f85760e740dd8dbd10d11da67e09001046a3ec23b2c44b088242b23adc0352af51d662208ca520d11d166f4906a8c6f18dc6b047419e721c5e288851b15211be61878b868d8f10cc363433b867607a2370c04d02462054adb46c593a60b7c7a6433984d209747c7432fa4f23bc2180c32f06720a3a10fc6dd0dc61b9c37c86c50dc20ae46c3821f10ea14dc19783392c923ac44e58902843f1b8c37386c52a121b7437c83a90dc20ae46c3814b025618ccb518095043e15742c78655082a24ec26893af0d520af49828da50a860e044e5841d0601087e319821f110e26bc04a97690e1a04ac1a1881b0e2e1a8c44880e709751c5e14c8b808dc31b1437e952902151b1637086c50dfb1b9c31f46f9873e35f2377caa706be2a72370c633073e0bfc00a929a8db31794a9b46c5873e1b1236ac373051d1b1631983a92ff91af640d824a8d6f04ac000887a81d74a6c00a82a4800f0af40038886800b00140754679800a20aa2e7c0050ee5155600288648a8f001441445378dc61b7438a4535a2723f4c1508ea522a654c4ae78e1c8a6714cc4e3905a8a67010c01f8fcc897712ec8b389eb22e112ee25d9147088a452a25dc44113ad126e47989da89131c942e74483a3a645f41868ff481bb4f5406e4481862644e20afc13d065617c2094c8d7049904166f889092f6d040e8ee9085061645fa05fc60b0cf23aa403640898e5a1954095800114c500160448407000a1ada044c0050d6e02242008768811304a408186f90e8a02243b780bf0d7a12e424b83090df90226094874502061be425d81051f3a0224af086bd09361c5a094c75b000a102435b40bf894661144334063824a01349498063034606ac05f889302be07a2044c57f006e0f943ea87fb097614cc29a89b71b46120c08995d0800b1d0400284bb0ed21af4044855d0db210d436a844b2a821c5a044c0050d7a1d043b48129012a000425d84890e2e1b6424080888913112c36c4481837a12ea094c105000a1af431887410ed20fac25d84150d46361436c84350daa112c055871709b604a4aaf40058e821da4002849b094612043778488890312042a385550a6e1cec2cf88311a9a560c698455589761bf436287168a8f12ec3b7804d0a8e06e4adb86fc8a8f04147168dc10b1e151a240c75b0ede12ec0228d650df9001600287d50e761b82002c5330a6a1bbc2418481000a15541f246ef8ffa1f84370d5430dc214dc3ad46e188261d1235cd5a90c660e7ca6744bb8eb21bba244c62b023a1222094c4bb0dc21152082c6b90eb21bbc08186f9062a1dbc18595d30df9040e3ac82b90ddd022621a86d5015629440818105001a04a404447598eb21b621fac12507e91d6622787690e831034207936f0e8a1d6c37c8401257a38ec35b437986f22e9c16d8bf08bff15ec12f85be8a6f14dc29a98428bc309a411144938e823472248c0250fc6272a246ccff11c1117e206973887db3b1c76084491c950e9e59e865a868b4b1c249431793ca493a162c309062a202a0f9c1bd057504266138c69057a04220e1c54300f6070c4a78c688387150c03d873103864e9c5ac41c3829600341de8ae10a8601ec1cc81c3074a4f1c0f98d09169622642e189cf129e)))) (q (q (ReplayFast.packedGroup 6 0x41e11085ab00de093419b8159254a078c0eb821b001a1394275862103260c247578269020e37ac3f84107801a3abc0838f4101de28b409d89f489d7052c1d48da089cb16ac110806f049a0cdc95281e303ae0c8c474805509ca2a22274c007254113962d5806f049a056495295d107be12feae48b0a897b06940d681e8893f133c64b4471808637ba020c041007e597222ed003201a17ac3b4441d83da07bc4fc43cb85ba5f221d8c7210e3a32e219ac1232b2108062248e0083d71af412f41dd8056103c08540df89d61edc274402b881e00aa069c31524a5027e38185508057037c0db8051253600ac069936f278e133c20682990f8a07740f5809f139613241008497064508065dd893b105e127a0f5c0d301be0774a4240df881a1874069936f013e376c015840d278e133c200926b01bd0776015840d01a64dbc9e384cf013e100430e81bd2f62037e3e28299139618844be8dad18f9034e04f805101be56340ee80d3037a33320eec09f01be563495b805109be06f4066852d014a0e941068a5281a7019c27281bd01a5019e00080672ace552206fc40d0c3a00ac20682b90532027c06f8ccd075210040158051253610343e28d9b1226289206fc1dd0572100404f802b081a1f1449880512536037c0db984c83bb00ac20696e282c744e4096c31322d1037e9b780df122624da06fc051075257c406689a108e23a4a04fc2b9025600ac028929b081a27343e280df07520e940a5809f1396024401240df805610343e280512536273406f812b080203240968bb10102211406d88bf25ba214c4be8c1b0f2d04b6064802b081a1f14028929b139a037c20089130a5a289206fc0df081a014494d936f139a00ac9e384cf08024c9c4e587c5278e04ac4be8d7b01922eec5908bd72eee2ea206fc05125360ea4015840d26de1f144e693c7099e04ac0a589cb013f1304310402b80a24a6c096802b0832037c015820900a24a6c098840d013e097c6c1855b2775027e06f8051253604c401584cf0256032426085cc805700ac25f926d0aba037c028812d253604c499c812b081a10041d486c3074a052c468809f0182058c97e83cb08a6225c18e81dd02be0774457845d1c6907760848d7b0f2e1bdc9c88ba882c7037ca418051253604c409686c307520e7c0a5926d267204ac20087a509e207749768990805704b406f8051253600ac36193812be25f5c0b78ce28057058c09680512536037c0989339068e103405b840107be5da4a418201252600ac4dc8d2b162e31dc46d402b825629a40158bb12bed00ae534812b199e07ac1038cd900561dc49df881d26122adcb858b20840313b427587090156020444a41638192037a096c0512536037c098812d099e0e04a4f81bd074a3792096c0512536037c0989339081a100409683a9074a052c04f8527083a058a096c0df0192100406f860d00a24a6c098812b24da10342ad812d03ba2ec499c8529029657da0eec55b00a24a6c06f81312672103412f8d83131208040a58a56825b12f4096825f0402360a0b1c60d026204acafb88971761037e15c805102c6033406f840d03ba0a4c4a3929b24da156c2af81b7056e0e74ae684d10ffa4f5437f96e682c7037c20681dd128e006c011896b066a01441e38162866b10340ee80df014a25ac0eb894713321ffa06fc40d03ba0cd44a383b1014a037cb2b899911021ffe169820c81bf02ac053802300361034149800100a24a6c93680df0ab61bfc12796170e1257c40618b5f28661074afb43b180a210340ee829325361004266861d076226646d2832b06663b643ff43b1819a0e8c1bd4335928e0774028840d26de4adc4968ce70156030c1d88334925b339c01180a7015602949b080d312ce24b24a3c1dd00a210349b784cf128e13244a7496b9102259eb2b894a929f0cd40de9657129603324a3c0511ed64dbc0ee929b081a5064a4f832f1b4e1ffe09e86b3a5d6602c37d8c66897b35cc3ff8bcc83bb077402884bd078e0e8c5b044bd881a1874936805103ba0cd499c929b097a0ea40db8df50d66097c4c48a568d67244c6cd95f6897b01440ee8b611bea083219ac1bd16c2153c1e3820c83bb4ce4028929b081a10040ee81d703c63dac936855b0abe1874b3184bd04be251c0de82b7199a376c06680d30d6611ac1d884cf2f82252c19a832d12ba04f44cf85cc928f251c1d1896b1275251e02882b7199a376c359893b293e0e9448989312bed24ee076849f177524de81391cd06264932498c9171a46366a489ccbd17a614545dc48f59a2e3d72477c733265d23466b8838090ff0c4470d47c395de11d450240ad908a02b2387c2211efa00ec92896f52b5e1dfc3d18f0914f6103c790810b1a0a0b9446882bd05320a4c15d8dbd12320e740a596088d5709ac56a46a59e064014227902a8c433fd43528ff1081a1a943108ff08d4b11047fe46998dc621e2348c99d18e117be2f782348c4318842078e648c433fec2008ff30a624dbc7cb45cd8cb65c940a58e728ad7193c739425b899a248a0e1c25b04a200340e1889906e23424b1283990ea5070e12d825f038609442b5896f220515ae1d1856b04b617322b5c1c30c121cc412d8620886f2b34732825d1f5d096e43f80010386094400685d90bbe10dc386889f0c2a0e8c2b586a50c66251c0a588bb1162) (q (ReplayFast.packedGroup 6 0x21cc2f343e7899a0e02161cbcf2c9a2ea2150c5e31aa105962b3855f049627020a4c6bb10c64e6208cc179295d04461848e608117167c56a40838c66087c32f401f87e605240458fd3003e0444041913909e2125c25c915309663a940b3803304a204643a485350e7609fc96790ca82932214041cfd30292020c0b282c28293007c088828909d5020e041936f0975020e0418885029245a483080831fa61a9c184865b043e44aa0b8c5950d1d05260b88083803e022c088808305420a64149817d1f060f9a092c1250c620522041c40d01160494ae8810c803f022c00f8083081a451c2269163094e13948b4444d8116020c27291690b5218f489584810d5e1132240c5a901060d4c0458083090213942ea85a90c7a4c941f345a98106022c2068481228e34dc65a44e58d4654e2240c083081a451c00f808b1fa6496c2568dc922d1020e1f98481010641847e9808b0972125c6c74083890245940888401010512061f99165003e022c0888ea5090216a438284e504f244e22d4cfd3003e45a499c8e0689cb007c1f984810222022c38285970a6a12cca9282a489033f4c830830f227235647e984e5278a496a1f9c3f3009a01542d48f368543022c0b1c0532a55007e00f8fd302c618a415043f3aa56022a150d1650222451c04190611a7e32920b1c01f0c4a3f4a00fc1111d4a058c0b3913905421abc045801f07e60e048b4830d0c2e44aa00fc1111d4a058c0b3913905424184099801f1ab10a86088916509024184150865d026613946ac465d82221052240d33901050a86150912b06124182150cdd70115058e0b19061026635640b181110542163c69f8ab2854312040b1c08b02c618c438285972672197435182a082c70444752803322d24ce435c87d50e76020c8b2808b080e0c348a9912b025e18f40b194ab21964b3c25984968d7300848a3469d881a34fa343c989270d022e045855720c235640888ea50aae418401a862522ca34fcad7862522ca022c8b4916102223a943c087db0c5256b48a346298116155c19a83e68c4b155c04583e72ba610342054557a6de084a275d16526de020a1f9c5971ec61b3a045c08b1fa64edc0be84eb05430a848a3408b81161a8c2c7840d2a6e1204319912b060a44e415c98090219022e088916509ca451c04183f3011513962ca936f090304cc8308907061244e44d7912a82331a74752411182220464006828720c2103c6ac83f3a78a451c8b1844b22cd0b0e9e291688233103c89c81111fa613c40888fd30826451c045811922d21394a8f4111881e451c209811122d205f4150c08b04270ae4205417d82960ea46ec4111822200341438119a2720c1c240912a8223011c204915308260a848b2840f228e0f3c006825120c2022c34386771aca1cec94b90cb2256459c1f9957f0c5210d4161408b910a04440db8111011622143e997b082230f7c44280bdab920432045c3df0816022c571888520c23a942c683df017a06e425d40bd809a0fa4965408b9d4a017402f90cb22a6221410d80730532123c94383df196a12ec20580ab009a0db4479882d264e4ae43f184d08107451c75285b9082a02f4433808b0faa1fec0968fd3022219044f688670fba1d443ea87fb252e0d1c01b85b9079e0ba453b85572196097c8b082130e120174ad881190c96234c3df87390106033c0fa817c8aaf4b5c53b831d2a4e432a088d14722d21c148b08df30c4a044425993c50d4e51f42cb89af04321344a4f82ed2cfe0dec0eb8ad6825b572425d40bd8b7210548a3812d1fa6014c05e9169094254ac8b0444d860e44e205ec05304324ee42cb86b9028e215c05e8023003a276c14b954b2b8a197c32d862f099a055c1cd412d8b7210548a384ad094645a48b087051f1644e409784f0811744e40458fd3025a13c2045c5b9082a44e4752914710ce1e7486585b500e61f5c39e87d9107e1f543fd885b0432014c22691691f3a165c8b086b910ae44aca968df90966134c0a38023023e332c28c808b0556109a226c6850aae0c1c226912b2e52458a240c4811fa61d1e091961e8e131d1c43346cfa78a4dbc086401fa0c20c24895821f003d1a76aad91528bd7249c25c954b2abe11b2278c305225513961439139025b04b4319821f299d11363699166883702549b943a1829657ec31042f7a0d20c2c89742ef8cb615aa161d5510585064e018857b05dd060e441965081b3036400e981304a20e8429d840d080e34d42f8815b830603d40ad8e7a8307106c75e907f23661b3c0e9406580ca2c220adcca51d7903660c9845f003a604c36c80d90206005417b81d503062d8206cc5ab003a093c06c98130326163c1d084070d464c9c268815b111d064e00e853b0c42005447c8ee9025e0c8a083c0ab1145040e0eb810303c6041c67092a5066e0be41ce85e30326117a083c107254a117a083c10304fe4a942268323023e041a226c1030bca1134952811f0c42196c2f183a91335113608185e300de4a9410d8deb032749ac0acc99b0c41041eae883228207041c2d5806f049a0cdc0ac92a503c6075c0c993c311d2574427580551e262a24ae4844d0205064e2d5806f049a0cdca0592a509ca064c19144e580de502c0f184e48327064c3058f8089cb164c11480132672256c15993d525420e9e30789d4832716ac10d869d074d) (ReplayFast.packedGroup 6 0xee62fc90c10836442420784130812484c9329253244a45e412f844307723e3415f82b522491b6e04a80968bf31b6c2fc91e08db708848bc8267081e1b2c90986390efa1cf42099265081255a491245f9881e484c0219179001a19dc146910924ca168425f44f5812a338a271c2cf09ea0b42270c12b1af604d437b4189856e15b42ae85f90ae20ae406084e1019202542968d670a56082427189b3021e220c36d8131135a5fa40c483aa8db7132404a812b13ce2f1441d84148d9f030404a83d108450906b3882408d831a8c9d546b9897a4b92355ce011f1119f636d80111c4d13ae35389e083f307e49df930b1b3d03ee6e380fa864757c44d041998fd213acb34417b864605ec188819883b736b40ed45038cfa0ea427ec67d0d56244c27e85030d721454360961919451b0626784c915b11ae627e867d122658645dd4503874619f227ec503177e13f45e645038a2a140c5db46ab82561aac28a8bba8d5704ac5eb468f899e02c233ec67916de2c6c28d8bbe8cf32bac33c8517177219e428b8ab309922ed40a884cf074a02c45d187212e8119e65758b1f099e2bac58f84f3153202c46d6814b06ca206c310465d8056105231ac84d0cf118a6b4a827704d63a1a312d4852d96134230cd4192671185e0db82ba8c0f07849e1825e8bf7178c2fd44339f2210ca2fccb0315bd17ce2be8f60812f0a1c04b43c38ab60f0a01cc8770071178601a85e08bdf010c3ad42f180460bc21ddc5930775150e0fb8996898b18d4262407b8a8601ea2f3ccd10aed171e44b87c48b3708643604075802201d22c5c9d10b8d12fe1358c5088bb0d1c46344398e4a291219cc339261d0fe63058efc87972a3c77743c38ace0fe2182c8ed16e9074e0f18cec822f09a40e94115822e04544a04199860e0c4c7ca417b9ce6202c182832281632ae40bd8bbd027617341d180b082f70e94058cbd5175604ac51a817b16460664362812b146a07ec0588bd107522f6438e83c30f92210c399820529aa513c5de8bcb09e6193c495419981625fe45e8417b81622f4439992c502f62f6428d812b032a37fc5d5871d146a2e0c1e587cf0eda2ef4b858ab882f72eac0958a3501622f4421c817b17661174279851d177a2f2c0cc81371571117621c819515722ef428b81370296409a0bdc12b146a10e40ca8dff01622f444779471170651643aa9309085e02c45e884f30a3a2ef45e5817b28b62ae221cc12b146a02c45e88475183a2eca217c40724e102c65ea8439164610bc5ce817908ba2f6438d812b016228d2217c439085d11765ea83a517561c8c0958a3508722c8c1cf85f3173910e621c83a917b211741ce8b9c88bb5fec5de4439887211e451a443982562f52217c39f0b9a2ae409a8b2288234b940a28eba84832dac1208b5c880b1b9c70c43e18eae0f821afc95b0c390cf62ca89ae851f0d741af8b10815302a4083c09514a102a6006828f012a02a419e9677051a041a19ec00d051e0254054833d062d02a6b3b8405082202a404c825108720a0421744398872477a217c42f185a488c91e91230bde441a217c43922e90cf6616923d0856483a147c28f003e0a3c04a967701520264015800d04a210bc1408f6b081216042dc90f308ba1df439e85ff067a48b222ec6392d3a1172217c02b11450a3e04a96770056003425f810704a20a047b5828f0086110462885a113bd0a3e2c5842f21de0a3c806458ba0060a3c87344bf8056238a19ec33d21ea4054147c5a1051d0cf62cf833d0bde0a3c7e2433d9f6e0a3e01f8c5084b70c4c1888fa6845b2a9c1ae8b4883d3233c4d184268377216468c414580aa01640268145037604320d2c22d10fe1cdc835405980b2096c0298055009a0aec0a5876f073a06940dd81ad10d231bc19882c903d109160f1897480b301641d293c7009a01547cd863e80b3013402982bb0022004c02a804704b60a3c02c845f067a0a9c31f81bb002e2b2c49c86e70dbe1b9430a80ad130a101c2cd4059809a014c12d804700aa00542b3867d1ac20cfc122876f00b10cf6125898b12da01b419e965101d9117e2fc8f70851f096c0238053051e08e402a804d0b15096e12d845f1c4a0dea12dc45f0d5e014c02682bb008e12fc029845f0026004449a825b16c6250a12dc14b008e12fc02982930592004412d445f808e013408585e7008e014c25f8299009a117c52a804700a612fc14c85e7009a117c008828f0b56093c15d82a7002a0be40298047009a181c99a8055009a18fa303c87f155603bc3a283071e21179e25f804700a6278a2d4c5a10d5512fe7128377004a12fa2c5c76f029512fe0268055097d0e4e0be813084ab1cc4684887507260952062c5c9018913ae43f87e8807713ac021803b1eb113ae625908e88a7585497288fc801300bc275803d253613ac01e802f11f2002401a80311e3a13ac34184531062154c13b856888a7002401a80311e3a13ac01e84530e7655342008f16801313ac01e858b00761a0c7448453081a10047428e7f0afa00222c5c4eb007a114c3418e431cb6162c20684011cae393c004c59f00121cec41885ba807b00f49af8e7d00623c52275c40f09d614d6ae4863e89e3052c1d4877689d749a443b840f0071139604a894c8073305c78a80391f31120630586070c1234e4bdc444da816575430c43f38b26))) (q (ReplayFast.packedGroup 6 0x1aca0adc45f057501ce02d827f07821ebc1d4801d047e01cc0dd928325ca1c34380825102b6228c2738aa083770e7c02d983d04fe0f040d2405b8752502c00d805b0256552465f88fb0375016e206940b00de006c02d801126ae0f043d7821b0b560d0442a83a9270e1f8c4bc839f197e4b9497685c50d960aecaa4807109c235ec08488e10c420d8496584d887830a0ca058011192a006c2bc83a9078204acaa481ba87830a0c7a9834186820a0c1d2855f0aba086c4668380868317741cf855f07ba569c1e081030b225724af893810c7e0d0415b83d487bb17541e083a5073e16442c9847f02f618849768ee902110f061d285d90bba272a1d6c82325c10a7e4488102840704ac00085d3100d03464548536804f03441d280d1004e2d6464c83ad19220a7c10180d0875b133c1ee40d18782313c07b82c301a22bda07bc0f7189e0eb41d28c98875b108407b8c4f0406009c5ac83a52e7e3264648829f873252d461b40f7893e009c5ac83c114fe2bdc1d68c97053e03dc22b8c98875b2bdc1d68c89004e15845ac43ad899a0eb4210c6d107bb009c681865b0296266c73943ad899a325c39083c114fe009c5ac8c9913360e7c50d8c36853f009c0ac40f795ee009c5ac8373184a04641ee402795ee0f0453f802719220ea464c83a3189e03dc64b84c91ade322207bc29f004f0e8c62780f7078229fc21083a91932080c62783c114fe26ec4de8af701a2133c64b84c9191227c41b5871d03f601e407a83c50f961f44404884d004d080e10184cf09f1080e57b8c97078229fc23c8c91293e4f1c26484f3068e32240a883ad04060e8c5ac899b2979080e1e08a7f017603cc224820316b10eb61e08a7f08f2324470584c919122bdc0fa82c3001a01f457f940907d61d84422875700f60b6c1d684491d5502b61cc80ac89f30f045bf43dd873e30da101c3a9040653a4681865b22f10f061e080950192042a07bd3e901ed0f0657b83dd07820d7462743c187ba2bdc5b283650781127e1ae8af687bb2d6457b83dd189e127c64883a52eaa326224fc3dd189e2bdc5ac84c9191205442678c97293e13cc57b88870eba4c246cf8399186d0f8632e810a87bb2bdc1ee8c8916b20f842678561192d0f861ee8c8916b22bdc3cd8c9087bb2d64264979b19210f0616194f7192d05660a5815881a30f040688b5914fe01f41b382df03f60ea4a1f8c98878329fc03e8367039e054464483c109923242068ca7f017603421e0c47907b903de1d48c9881a30d9c53f82df03f60f8453f82df03f60eb403d807d01ee0344636884507d60f041b384c919121d6424f43c180fa0d9c16f8c910e4631ac0e793dc875b033c27c429f899e324208cc17906ba07c40a782eb053e0f0437586ed0f7a0462013c71d075a5cb4a81897b0cca15f4ab4859f0c8620c439e873b0ef2009c41986010aa91e5e8f58c5921d11dde29b83aa8ee73df44a48f188ed349dc4d341dbae4a076c739475b9d7234aa177c6d105dd1a3e0a589110c4116de0aa92fd021915064a686c68983165c5a243bfa90e4a0a18dc35310761fe2161c3bf156e2eec1058b8d029e0d34ace8bcf058628cc0fa813b15521a3a105c3bf1776193c55b813b058628cc0fa820b17521c74a6b835d0f961eac18d82e9098202c41c08c2925722f0a260c4cf0981082e260820b25f20b0c55b8bbb077e28cc0fa80b10e3230a45e184c909830efc5dd8ab7179e05fc41387d129ae2ea4a56839917350efe5eb839f0a062f5c1d48b21173613040a58ab7177604dc5d4835d0c420e049c88bcf058628cc1df800502a2132c5e143bf89822ea455b8bbb17ae0ea45908137058628cc0fa8b9b077e4e6a260c3a517ad0b0e7af82c3175215045eb85b7164207b43ad8769179e133c1cc80b1173613040a4476985862ea43ad85b7164215045eb8f5f07322e6c9c997e7171a337c058475b8b6e2c842a08bd705862ea42798513293e2f3a2dbc2c307462ea22a0c2c3074a2ea2161cbbb1ebe0b0c5e784cf016215041d485b717ad15067af82c3179e133c0588b210a06066a161cf5f06ba15041de850305851d660fb8c611ab51d56008801b048622aa3a2cc87168d1cde5f282dd14c1020642280e70101183649c82ba8b1701646b2453daada162c29244c3908a357a1ecc407051a0a0c2f285e3021604c41ec87a50a7a508c261932d17bd14f62f28283051a04c42ee89af041d0f661ec80e701021356a3e92fc82b7056c69a407180d2103425d841300e20f4420380810e1a5da400f88df0816183426d84c709aa13442f286af0bb23d8c74144d58d461342038c40d097601c412bc6a3266901c6206840b0572103420380690976007c26a840b108a104c0de95492816095c03844d5881a12ec00f8251081601c646f836d057206f46ed80711b764c7429e92e880e31d642d24069881a12ec00f8407081a104c034812b0216237c2fa97a526224bf434b856d10761b64098845b031204ac5b484d510da0402034c01f081a237c20592fd06da4c442b68069129a14740388dbb1c1501a600f840d11be102cbd292fd0ada157498880ab06da23ec30f8ce514ea01a46dd425790de110412b409b91f6177c2f18407013622749a685fb255a078c39a8a8b06fd17ee2f1848f0bf51c3e2b682f305611b96859870f003d17e6a4382a90ee5) (q (ReplayFast.packedGroup 6 0x43a43c88ecd00ba55fc3c587890e9e1e4c3d1807f056a4bf43cb407f803e3d6498c80ef00fe0d741704285803e0ae47158f58846b478c15e800323f6167c128841504fa43a4abf9297106217fc8fe40038952094484782bd23c6007c8fe8587000646dc11a8677051a43a4b5c91fa846b09448f18ecd082a1784141877b2d4e43a2001d08f23fa161c25482511a8e0af48f1801f056e445c2f684b51d9a130c14290e90b46018411a80030a5d130e24f91fb1a1e3dac80244b5868e423c03b830f0532401403195d310fd12a684784a9236e003421184148953003476691fd23c6007c84785870bc21df439e97ef23f6140415e91e3003e423c0068ecd04d247f42c385e10ef64a5cabf877d0e7a5fbc8fd8399304e1abc8fd806321d24e1cb1a819e894b478c04591fa893f025408580c90256052c4cd9004892f520c98189ac891304ac161447f874a025447f447d812a258a218c277058510be18790048847018c18891fe88430c0c8c1440581de3052018c03121d10f7694c962280630174018801f01de09743ca85d687b30f64224844723b50f667aa84451ea10a7614e8313060e3f221c5c879299d0d2e0a2814b028e35941d4811f1c260d2c1c5980d02a235741a387e30de10e2e1a5814b0752384c0a283d9116a3594000867309962284b228add10061bc4583434b869607dc0fa8a6e8697052c1d48e1330161c641ec81451aca04ec5548c291006603495c947715ba06dc5c584010edd078e09d80ed03c6384c1a5980b01ce39e4359862106f610141d483b70e8a04ec29b867f301a0544614800530450d2e0f18e1307521d1409d80ed06961a9c7478517201240d422090268697078c70983a90e8a145c09d80ed000205b4452936f1f4639ccaf88489061633d47f441e38da204ec3278e7305de145481a81e32c8a07fc1ee8771295a0e2c23e83d507be113c349869f2a021afc1a58f0683c704ec0f1416d88425914264816c884311f437d92eb300e0f742118e1282db125cc06847d25d6601c21083a902da1d1433184c514d60d1c47386f088430f6437d92eb1c26078e26782ee82db4bac07683a919761ca43a2871501ce145c211964507520edc37d98070996603424b8151084205b41a386f10fc6075c0f181d308322222210c3a90e8a10843ae442387520edc3a2847d0df64bacc0393910a1a108c3f693bf0a8a602c3768a6f01ea1334c068151096a4afc0b54423a5d60ea43a2850d300e2074210d3091b3e10161cf83d487bb142c32796ff02fd0f660a2952a87ab1cdc61a40e181c242221e0c30f06063fb21c4d25124861294814437faad25adc418847511790a5669d9216809704ec2b5402d9e0a00b4025829486372c2423c8a0483b7052c0ed42d785ae0b42116c6ef06ca08b2163c2890701095e1c484d080cb534c6928065026a0d9431041bb83be076421884ec808301047cc413796320b6c50940bf9c26146c3a2407589b6204c011842280c7095c6d080630002104c20686a30b1e01d42f1872726f60e9430f84fb070202fa03ac3a500ea018c203840d0d4604dc0dd86c7129a130c03841bb80c606ec20681370c7e174400084070d46163c18d837f0aee4ba431886a903be0b1c237437f87aa04da18dc137081a0f6431f41bb80c604dc206863f00ea101c422894d07b21b1a09bc07500c6101c20686a3107618fc09b884502cb253497e86c6826f03b4038407580c6101c20686a30b1e01d41e0831b07ba21a4234816507521ca46ed95490aa21b1c93581d90d7e06ec9c3974d0f86382c09b807105aa1bda0ddc413081a4b14226967f00d90596206831b07ba21a41e080750992018c0008413080e1a8c2c781bb0d82195caf38d6706fe1894a27862f0c5a55240eb818b02c90f761e086e7301206ea18dc3c100c600042098407081a163c18d854d0a9e3e0467c85c9258a307cc04806c86370f0426480630002101c20686a30b1e18fc05583dd07521ca46ed8551054a07540ec8895269a0c6a1eec3c10d461b046b3842f25f90f06203840d0d46163c12b863f07820f641ee8d850cae359c31792e909da07540ef982d0aa10f761e0840d04ae18fc264806307521ca46ed8551054a075436c841718710f6697e83d58ada1b621e0c5e300c6095c20384690d4610343638c81099231cc33287c30826306403a85b900e203d42e08a6e858f039c0384075a93e60249e3406380c610146d040638826042c1e084070d46018c040807080c71a8c2c784210b1e1a8c2068413058e0f042e883d502560f741ec847f0d8e4a8c41292fd262215c4031807523f22bdc28b85091ace0ea455140758826096403a9027089640aa12cd27f1dc901d620686c7015609440748413010a1d243a892970fba127c187876504fe013c268807504b1127e203921b2496447425487cd216209fc0388db321fd11fe21086c7104a4bf4988857100c630ec22f844b13563b9222fcecd02ce4012031c4d1009a018c229442189aa1b9c29e43dd8962311ca66836b07b3135445143d587820b1c1ec8070878304ac7c042c782563e0420993050d4619ec32d41bb88261034351858f0d82195caf38733017e21e20d2c1e1176101ce2d5805b04fe0f043d78073049e0c040d2805b04fe16ac039824f0cfe0d0410d89532702178c0ad82b7058e134420c86cf2b92) (ReplayFast.packedGroup 6 0x54ec6d3832f0d8e0a4c19980e703d21dda040c2d3012a020403196e28103025416980810bca5b8a040c2d301020ae47674081810a077498d82d3003e094400180c1012a0204172816720565f4418f844b084a2da40c48c3a863f04acb4642e5800603a48e1843b2a2902160ee931b003e09440018037025603a4042874d0ea21e8c3ee82e707ca0ef4b46843a85c7123ca05865c85a7025408542ada5ca05ea142c0250e1a5dac2d7845c84ff2db461e8505195a4e6c3b387b9101a505ca21829b27aa31ea119cfdb20d20c3c89f41c5806e0f920b7c52702de14b20cfc0592b6d0506031813081ab030406a92d30559040631494ee81ef475c82d4055870201b2004c003001201540be814b036e100419a86772bb2103468284012bb223943b98101213642bc07b90b082030c2c8cf91a1231a03de364801e80ab000c004807f081a4edc200840f0282015419a88b90296564445a95c9036e06b408f810109a2527ca4283a90aa21c044ed928323a647348e5849d01ee5c92080d477098e1c0400f92f1250604020a0c055066a103c0a5959119f606b408f87e32782156c2cc8299025104068e88ec1239e470c3648f4e806b15ec2e54009800601fc2068055001204040a0803521be411c6b2830321b100d60a0840d020201542078035210642bc7408d650b4241d418f94c7252e20c42ff90b0806b05042068055006a473c6b28303233d00d6207814100aa359401a8ec106063aca01ac5a10282100401a819f15aa0d3c29891c2833f16842c094c7252e1dec2f0801e82831034080840d029606dc0be86e48203103c1598101003e05f49288ee72202494c5d7911e8013000c03f80550c82050400493390b320acc30c8c451a9e007c0a583a90746384c32792ea8013103402a83352b92052c0a38cfb036e217400480299e3242c422890ac8013052c0db802900120c2c8d04009916a22e40cf800906164362004c055081e4eec20088950aba119421381bb08a61c1c1fe8683001233c40e284511ef1067e320819f087a1dca0cfc30b2329050600183350c82000c20681990203103c388407f84a2000c99c800304ca1a72024c14511e5000e00184070063187401891fb00923d6403f91fb0af647f203fc19f04a20af400f8101211e01fc8db82b323fa445c2de823301de43a413e8ecc8203094415e881905c61dfc3be83bd0f461cf417296550b7e154c07790e90b3a1a0c76682392bae04048db4049856e47ec0018031033e0944024834723fa15ec15e849f222e4f542f6807f211e15bc0a085fd047a08ec9d186d1123612e47b5865b0c8a03da0cfc003003e102416182771d9901fe143827b1d9a1e148744049857246dc847842f211e007c8fd91b704ea00c4188830323fe460c31986612dd6082a018c049211e000c018863f1ee20aec2d68dbd1a260e548c18303033e46dc34a93348063012484791fd0062000c03f8347028224648c1819f061205f48024141856e445c84791fb0af6094400f90e90526002c3bd969d015206dc802407f809200c4767800280bf378415b8f708093007c8fe803104a247ec02f83bd009209ec874807f00d7358c005879e8093007c03580491d9a03bc15c8f58809301248db406ba78e0e8c1d2849f152a287c54694b50732298202fc031003e47ec24f82b905663d6488b805f236e012476680ef14de0d74c03405f850e09ec766840521d100c6001848f04be0b0a001c01f000600c402f91fb0c3a0b0c13b826b0e563b3429c908e80bf00c402f806b093e000c00f8d1f00c647fc70b80ec80d7007c24f80030062017c03580ed0d5e070c1d191b7156e052c22f406b8062003202fc06b00621abc1be91e300d638a4766805f23fa00c4001801f063a050465f835f056643a47ac911704ba0afc1a44141828201ac3578063074a0e8c7148ecd0062007c847826903b5050603586af00620e02035c41300da00c4001940b00d6006c00888fb11764d5c19b849f04fe15742c9814112d909fe03680310006502c035801b002223ec45d9357066e16ac24f800104fe15dc0a08cbf02b509fe0188003093e1c3c9d282bb02830b4c0664031a83200c400f8003093e601c97586fb06964012018c03104a2478c00f8141236e0a1c146828123fa423c8fd8e9f21d255a4418883700161e0c88b8819056e3d620a0c34700620944001814107320124847829104fe35b4210427f84fe1a0c44c8d09094a56a401f900484ff0c3c1889005107a47fa0a0c03100060a2c84787af068e0e8c1879005028a56dc0a085e529665a3a024c01f0a720a2c15c82b321d247f48fd8f590466445a018c25123c63b3402f803100921e2c3a7828480931054018827f21d23b348f1801f1b6601fa018d1fd23c63b3402f8251003e423c2c3803101de5faa018c25123fa423c2c3801f1d9a00d4111877b252e10548f18f59056e445c6d990e90506108c8db4003857a000c02491fd00620a24143827b23f63b345aa90e8806300c40068ecc8063007c01891fb0c3a10c2018c0030062012203fc2b3222d00c603191ff02d240144ad8f5923fa0c348c1867d056600c488b4049800601fc0248415236e4f0c802831300c647fa024c07f0006012425493a5046912a68db801f04ea104c8fd42358c3a0b0a03fd1b70006211415e91e3003e094411a827f0516))))) (q (q (q (ReplayFast.packedGroup 6 0xc74159801f1e5a097415f82311a861e2a051c02102d23c0c0318f7d03e60c347a14021a7c2018c7be80211e063d3c01a8e53003e09cc3a580a28043008401a80631efa129c7bb83df07ea1a32010c53f006a3d3c2098e53006e00ec793826100ba33f4209803500c63df47298037004100ee0b58f030226058c01a818f042e00ec0f4870509463dd201dc18f042e018c7bc81630b2e094401d8683006a3d3c1ac81671ca6106c79384091eca1e643ef84a309663dd4bde84d11b0a137c26d96ba842f058c01d80351efa12b40f48f4f127e059c1458e5283d300d4143828904f6394c7bc801f11823c9a0c7c16300761a0c01a800d1ca6059c7a7837d063a063c7be84ad03d23d0c0f98f270e123de42038f6511961f5494b823704ba007a0f4c30d1ef9063e0068e5302ce4f147a741638076058c1b28f4e8147101c7b2409782d6323a01dc0a3012e018c01d8c5304ca1a9c0c780b08077025c0318f79014600d47a7803b08363c9c2d08263269e20c494b84091eca0d3411b403b812e028c7a78f19006a018c7bc826f0afe0f7c01d82230efa1cf4a97817e812f028c20980a3012e3134006818f806a0f7c01d8f191ef20a0400f85a91e4d025e7bc80351efa028c7a780971e32106c7938bef060e20d47a187db11961d1c781417f88123d92051ce5302fe028c0b1c16b191e00d41ef93c50c7d028e01a8e53006e0f7c0518f7d031e3dec0f48f79042e3c0c0b18f750d1a189c32886d32b923dda10bc03511960c343eb8f430e7a0f4c79381f384f619f20f4c18f1ca60a240b486af058e3c0c05892ef026a01f47928a20831f394c0bfcf4f02ce3c0c0b5d5c9022700d41ef863e81e300d42c4803707ca1f5c39e80f08147086401a8e53006e0f7c03185971ef215fc0b58f4f02ce3c0c0298125028e35947ba8d55116a052c278885702263d0c1d489db042e18aca678afd0cb618bc1ce84cd082a0e6c1ff815708c2552c1588f691e4e028c796416b806a018c7bc857f1ca600dc0be8f0302760f943eb873d003e03c67bc82770aa501fea0c8b0c806b3d6401a816b26de3c6201ac035276e3d6201acf591e0600d42ca807f1e320c3c7a789af06123d0a03fd36f1eb100d67ac80f100fe05ac78c840f1ca610347bc84011eca05fcaec8f7b003e3c9c01a82b31e5905fe7be8f790afa3d3c49f8d2c82d708847ac816b066a323a0b5c2210ee503c6019840f1ca503a673680f112bd037e05d822c812f0c447be406b81be361426582a480c3002c272801e8017105426684cf012a01dc006941900d6106c0058061185e05aa030c3a3074a0ae45a8400b882a01ac20d8095001a023404b941904a200c4030800b0572280a005c00d04a20254341855310620acc005808b857214d2005c08b0016444c0f48fc28117106c86f81e91f650186341921b249e05fc87f859f1062018494b958b05664472035c415001a506412880310d0601ac074921b249e022c85840e9882a003412880950896063c2a98027106e1e0c31c8e4d19e61d94528895703e603a463a8c2a831f003412890af24920c5c5018ca512ae294407481f3094631d463f417fa43654bc92740e9a0523e7c808808b8086022a035c415001a025426784cd00621a0c035884501d205fc0c782e5888258fc21f817521720db47d3418f899e105400680950d0600c4266806b108a03a40bf829108820964844417f882a00341288095088218e421f877d0e7a154c8ef830f140640e44ab925e81d301dc1a38a6d0d4e0dd440181ff300e4bacc06816d0696321426c8e9516f901ae26784e5082900c6035840b057200c41a3861d139e03a407cc299058503a60358031229a450c0c78fcd068e273c82d8291229e58cc79983030dc244a2018c06b229a450c89980f920b600c4074866b012a3a8a07cc06b2266313420a403180d6416c01886a70b4900c6035914d1392450c2cf86830062453c2dd88310e761054006867704a24324b1995b51e660ca48a2406b882a0034a0c8415012a133c018894d0062133c20a800d012a009c1288077099a21140b583bd06ea0e8c07c8de10296327c7e0900b201a01ac7d8841b14a20aea0b5c1ff300e5914c0686fb02a205acc0380270ebe207c0bf8e1307521d149c88ec884b3266c1d182a304721bea0f4c001001a266c1d182a3010a1bea0c7c30f20b5047605d8196810b089411382390bf1020609a800480eb0254169808100ea0ae47404075810a0b4c04080c7023a01d494d800280eb0b4c0648081012a021408e867104b2136c03a83d12b2d047604a8ee70056000c12c83152b7e39aa042c09501020b4c0648085023906260158002823b3b9c11083151cd64acc4724085812a020476f822105a6007c0408095025600ac03180031a7e3b8c4db82c309460214735408185a6025409580810586141c08e812b01020b0c0ee800305a6025400f826905725b1c7cf8e4d21620d5c031876525d242ccaa084d3119642ac3ea87fb0c950476095808105860774001803705a6032404a8189003e09a415c800302565b1c72690b106ae018c2c2876525d256fc26992b32156063c1a89075023a33bc1f241898256020416182d3012a141a040c0811b2a0b4a042c085012a5b8a042c095072502060ee808108fe025409881410d4e520c00f82d3018203249e282b9056e) (ReplayFast.packedGroup 6 0x245446e849108220b0c4e7827304ce3a1c72e844109c2100c73e402d83ba0b4c064802500ce25ca012c06b02565a34392806700ea01cc01288dd0cea5d5c01680db0786038c4a888b30d62101c422805a80e702542f2847d053101ae1d4812b02b1019e23e84cf041201ac04a849705a600ac0338c310182023c1eb821b0532018ca4180c9278e4c0c04183011dba0abc03983aa810708240358095092e0b4c08780670436023c449829900c616ac06493c726060bc41d587290682215403880e70e2901ae0338209012a520c6bc848f0f0e02541f0406780ce4ff4244402daeae00b2033c09503c100b604a833f068605740938182802f00b400b80670a59005e00b8067899e196a00bc65b099a03ac353869f005a55b429280832536005c009802b00c61654a918401276e197c5a28afd10f22594bdc80670fca4dbc22c806b089208045bf813b155a3bfc2988ef6810700b494d801700264dbc01580630b2a548c9db865b0d3e133426786a701d61494ab6865f168a2bf443c89652f72019c3f2831b08b101ae35083c101c100b60358dd9005901ae01580630b2a548c32d84cf0d4e01ac0b1816a805b027c2ca93b70056020cb0881bf2a46263494d8017002a004c0088063080205bc349869f099a1f8c07581870d064dbc22a817f08d609b4678894d12626014bcb802c80d74a6c00b801300561654a918401276e03c403581bf2c22054c0b784cd01d605fc0c3c187160223d20bfccb1191905be2ca8d851ace095a0a9c595276e00aca9180f100d6027e10282ec80d74a6c00b8015002610042ca89b90482133c0358d851ace278421281bb0c4611bc0ea809e81e303c40a98c3b089240d40b38eec82d72a94551812b005211e44f9416396824dbc9db852d02a6058c341840119e211247454163a06a0c3c85c415387b24732033c72d0ab10156396878c80a7014c6b24051874a18742f183a90e4e04ac00080512a9235fcbfc88a70bbe1af4006805480a31c9c96280510dbe1c9c1d4861d073e0adc03341139c1e394418a833880cf175403386050c3d019e03380ab255a1092033cd7f0256149caa485e3281621cc344811300ce1bcc03685e30bbe0e02089c5e3025621f430480290bbe28fc48b83690aea0e0416c89e881135e5c0f5405180a2178c0448727134250c43048b530b6e361c02885e306450146095800100a20e9408992c1123a0e02089c3a500a2018c044838080a35cd4095800107525524089806d00a24a6c7b641138e4e054c36e81130d79054e09580011ed9044e03193a681130224bcb97d681e33c1c7a881671ca9034e04a865c812f1a942568a7a80bf06f4054405da0d200ee220905a806b331425084ad204900a601a803b00ba00a430e809700bb00ec02e805f056e0624225911b0bda010c01a973513ba20e430e94190bbe3294058864700c6493202fc01f0c3a5064925850304d2104c772405d831200ec01a8765216100ee30e80f100be23ec00f81bd0076017430e83df01a609a4089902b086a018c80c816b09b640946c68ca4822704acbd840d380be06f4b9a805d006a1874735804d00c656dc472405f8076025c30e403b80ba00d430e94191f3e00241ef80d30076018c15d8f7100be36f41c785010331034e02e80351f3e0024095836d01a500d630e82b90069034e1ef8f710572393202ed7350c3a044c069805d2162025e04b80f081a7044c15c90b10c3a018c069411382260ae415b81bd0256552447d978d0c3a5064015815300da502ca38818b0a59054e0158003086a187403181630b0e23ec00f81331d6e13cca0c8153068e1abc18a911f1dce48bc2f682690bc205ac41c80b10ef6134c26d87190d161fec923884b0946121c42186b50dad058e47d81331d6e1874031802b2166000c726816b09b6058c855416ba6224ba460e88590a51058e25680630d96134c249864a82271874010844f01e3103400140978c3a16341ef973500424b9c227809719fe3cf4438409780ba00ec2fd860c807700ec02ec0350c3900ee30e840d0c3a101c6a34035804200d404e8619089e000a01ac035006f104c2f18cc6806b00d402b9805304e178c16389cb2e76474201ac5e3274900be3ed81c4804300bc0108096805f00bc2098f7902fe00d40108f191d2a007a017c037006a018c7bc8e5300423c642c6803b0b622ac47b28f27005e123a01bc01f006e2114010803507be183201bc0211e3200bc2048e5304d2101c11a402f806a008478c83df04a23b3c65292f70c7e1fd49e2868c804300ec01a80211ef215fc017825100ba394c01b861d15f23c9c13d8f4f01e208e4b47802f00ba394c0108f79007600d41ef8251006e15fc57c8f2701e210542da84cd05661462078c05d1ca600847bc803b006a0f7c0178251006e15fc00f861d15f23c9c31f8f71082a042c2d6954b01e2133c33a9807074605ba078c02f00ba394c0108f79007600d41ef8251006e15fc00f8af91e4e09ec31f8f71082a1fd40518f7d127e1a3407840a388ce51f42cd405d8812007c01a802107be002c01782871e9e09f4010803b28325a34b478b0d074a073499b893e805f007c0108f79046a09d413b825f1e9e19dc7294021805e00840b48f0300c63df464a801505120c347a182f90732373a017c5930042569472980a31e4e017464a802f0076)) (q (ReplayFast.packedGroup 6 0x1da4a55402f8056017403183ef0572086c0178051073e1abc033402f80ba00bc1f782b900aa0e643578063001a095c0449827109e21eca0597a51092076a044c21b00cf0d4c17f8af280ab0174017800d05720adc02a80ed27aa1abc41d8ea725fa0b0c60c82691c9a322cb1f932a80ab0ae402e802f00aa003412b80b7068e00a447d86af0b92175418387030c12182c35b97a5089a0bb448f8c191092053407a831b2cea07aa02ec02f001a0ae411a8101005637b422096c6805f01541f782b9005e017403381e5005614cc1118089278a16940e488af194a58c42774089805e01741f782b9005601549e285a5194a13bc98e84350fea3f4418a915e80cf00ac017805d00c60fbc15c80550436019c089808909dd044e03189250a66088c3c087db0f9a3172033c0631fb63f3421a8ca51fa2044c98e405d857200ac02e801e805f015415c8067005e4f14835402f87de0ae40338f930436095c017825f061a36d482b402f8572019c834802f0156417c6bf843520b500be15c800d00ce095c02a82b7209e0fbc7c9820b20d2086c208905b005e475c089c8012a8100be82d83cf0c8239dc089903f20d2160c2f6821520c6189c01787750b463b2a017d05b005e39da105c7433051019e15c83ef00aa4f140334113867221bc2568e0e8113007c2208c5d1f99019e12b800d1ca209c408981c90e8604f202ac02b001a0ae410d83ef00ce015404486af2cc21ab430e820b06e20be4172420b84360eacaf8836d2fae159436192e911162294084815481130e04105806707de003415c821b04ae0f241d2808905ca36d412f81da85cb295c161408984ae4e9c04481da8417019c00682b9056e095c1c083a505ca502c10581da85cb00ac9ea98271076527c0b2420b936a527c4dc405587320e7c00682b907021abc30e8df506ee26e43ad820a8003000402a40d180020342012c02505c909660128258810b0004042441d8002188a20dc0250a9101960128064869700941a54137804a04da1eac02507a9078e01281e282db00940b64411804a17a205fc025017d05960128164880b00943474115804a0452201c0251c290ffe00085e6818b000406243fd804a1aca1fbc02508390fd6012871687df0094bd843e180020fba1ecc00110550de6012837887a7009437f43d1804a1f0a1dbc025076d0da60128368878700945fb43c1804a37da1dac00110ad0eb60128744872b00946514393800219ba1c7c0250de10db6000890c83ff00940ff435f804a29d21adc0250e810c16012830486b300947644357804a0d6a1a8c02519010d3e0128e92869300946394343804a382a1a0c0251cf10cfe0128b60866f00947094329804a283a191c0010fd50c7e0128d28863b0094576431b804a28aa183c001083d0c06012894c85e300942ba42ed804a135a171c0251a3d06d601281b485a7000449042bf804a2442158c0250f750abe01286fa854b0004466427f804a0db213bc02518c509d60128c7c84e70004290426f804a366a136c001115903b601280ec84c700944014261804a4baa12ec0252e0d095e012954884870094c064241804a601a11bc0252c8908c6012980a845b000444f421b804a376a10cc0252995085e0008810819b0094066420d804a0832104c0251409081e0128a3a840b009451741eb804a282a0f4c025145107860128a6083bb009452f41cd804a29620e2c02514c906fe0128a5c8377009451341a5804a27ea0c7c025141906260128a38830f00945254183804a28f20b7c02514cd05ae0128a0882c7009450b415d804a2a020acc0251509054e0128a8c828300945374131804a28c2095c02513e9049e0128a42821f00944fb410b804a2922078c025140103ae0128a0681c7009451b40e1804a2a5a06dc0251499035e0128a1e81ab009450840d3804a27ca064c0251441031e0128a1c81830094549409f804a2a5204ac025148d023e01289fc810f00945384083804a286203ac025142901ce0128a2280d700945484069804a29ca033c6a7100a196a016c0250a8100060008025812a042c0648025012a019c0a0813105a600b403a812b1b0e01a435384d107ee01ac62383a511fd01ae01680750256009404a8067026205041698d8700d21a9c26883f708e63dcc0359799299901ae012809500ce050409882d3005a01d409584b10cba0fdcaed4067804a019c1c0806b05a6009424486af04be123c069406b804a019c1bb809505a65da43da82b7290611f4060802d091202dc03a812b075a4fd4b1e93d5076a183c309832b0486311c23984b1072e220c09a83ab116657c4279893304fe021c0a588cd0b8d019e033848905a601ac04a9305040e4b740ef82b90eb61e1c4da406b874a00b42964067874a26e4016c02d1c3202540128067278a04c2034c0950829019e01683a51bea0092016c209004a0254095802d293e4c1426788ff05a611f49e283d113660b8c01581db04be20ec97e825f012a2124034405b826a2d72016c4cf004a196c27a4025804a019c03a80950256081cbf0930525ba0e941d192ef08fa520c97880d501b6035c0638701096211cc09a802d093618841b294cc805b019c03a8095025626b44c781a4804b11f41698025005a019c18f8915019204ac4ec82c3127a016c03380950a5a23aa02dc06700ea02540959769063e) (q (ReplayFast.packedGroup 6 0x1cd430f92ad0c0a1034017860d13aa004c64a404d8bc638942808413081a01b4026805511f6017202ac40d00a90136206804d00a902260a2889b0046126a026c5e30826103403685c9009a0224380870304ae092c1269617093502262f18413081a01b496282572815017602685ab0bc606ac0d1829f0252220446b849a80ab3dc402a86050c123d5a02ac63f0c3e1ccc3938f9a80830154224936f0082005c10f93b708021034044805d2359022602a80170dce1654a9184471dd9017602e91910612405202ec8c5045d01569b78041002e087c9db802b00aa3c2c1848f4680ab4dbc015840d121e005c37393b70b2a548c9348401088a1aac7b38e551d6a0dfa020c0170dce00ac0208f1b088a3c7a020c449002e1b9c22390b8805b11c42f78040800b0014016838d0c3a178c792402d805e00b400283a9037a06dc0d88055057203b415b80cb01864f54044872f01260c04031805c81270e5439783012bee143c27e8ca102a5022602a8f25000901e61d4865a80ab01540448703005e01e415b96bd05a101e600281bd005e00b40db807881131ab402ac02d00aa00bc00281b7037a01e612081e304c1015600281b100aa06f439780c301960adc01681b727aa0c042f2805d80561b1c00580b30bea0f646384055800a0adc017802d075206f40d880550506154402e93d50f2200ac0b2405d868e0cdc11882370c925c441204055800a0ea432d8005037a06c402a8551000a0e7497680c305720adc017802d0752069c0de81b7068e07fc02e93d507a63d740bf95f680bb08dc19b87a70461015600282b9075206f40db81b1090a5b9c2a8831d0432111402e402f87460012016c005005606f425d4005800a01c40158005005e0fbc15c82b7043600b49ea80790526015411782b727aa0ae41f7802f000a0a4c02a87a90882007a02ac3ef05720014017825104360224a5588d51c3e15b498e92fd0b4a32948eb402d85720014017821b04ae0154049802d0525024eac08cc28113094410d8347229e41a465280a909de387c149405580aa0ae400283ef005e095c016829301120dbc1b9815f056e0eac4d180051ace4ba49e2815481130a4c12784eb027901561f782b9000a00bc12b83a5073e00b414980552f5e093c66185b30eee04f202ac2b9005e00141f7802d0526057c37384ba805b0d1c08380a901ee41a2002c02f07de0ae415b821b04ae00ac0168051074a0e7c02a8089000a330c14981070201001601683a500a2095c10d82b705720fbc017802b016e015404483ad073e0f540bc8347000a039c1bd83b7048204d40cb876b0ebe024c199867f05263b141214093875a04d44ae877703c626c42428feb136e112c7d14005868e0dcc1208263026a053c08c8005028102261d280790526029c6d340798502024a02ac06315e61794141828d00c60e9412883fd073e4bb436593d5133a31c460c805501ea326c4388fb5068501567268003006a3292016c2b900aa01140178079043600b41cc836f05f20dd46f3802b07de0adc20a8edb108e14649ea84c90602196cb73407985720fbc017802b005a0e64031821b06de0be4579402d80aa011401782b9056e022401683ab016e01e414185e50bba597c0678e3709c501e6149965f099e08e4067402d80aa0114015802f07de0ae415b83ab005a0264a0c829304ae02dc03c409980c62bca016c52d07560e4402a8045002600ac01783ef05720adc10d8257017e044c1498063014a0bf41b9809927aa31c401640a585e618f405288a527aa0982089d4ab06561da49ea80a4817f506401740a586020594363856d26220bf44d1408980aa0114015802f07de0ae415b821b04ae02dc1d58089014a506403cc283068e01e40538241075a0cdcbaa8236814f4f5411e891b00150296257829300c61abc1d5837b013219fc56e8d6b27aa1a4427f8cc10059022604484af0526018c265837b15ba0bcc04c85dd10bd026612083ad066e22dc1184089816e0a0c30e84cb00f30cbcb5f89a3048202fc1d6833704621c64bcf81a118b50156015802f07de0ae415b821b04ae033405280a7015601e41cc80890132044c140828302c20154bcb814c82c3132c6d3414d8732015412083ad0d9a04d429586be82270b3c08084af0526090419b806300960982080c34701525cbca0c81008133033405580a5068e0834440816106f6026416783271c5202a430e972f0203090409a83ac8133033405582830c3a14b44cd86be811301e41cc80cd01560294015802f05720adc1a38089041a22044a5832d06e60cc449482cf2c8202a425783ad066e08dcbaf8230811301e41cc80cd014a00bc15b8089059e506405b83470131033e1a380ce811301e41cc80cd015600bc15c80b7068e0a04141808906e63694067c2a10133090c05f83ad29760902044c02f050600ac15b825706f602249ea8611049d02269d1800a80f30334017807907560f1c1b7894b110101e60178cdb019a022432d8347015200ac1f785ef005e336c052825105721b2c111877b0efe1e8c1d583bd078e0dbc4408ce9029a379c36585ef0422026412880b705ce5a841d980cf0202044c1fb80788227146c28884c9196d040659c8b7309ba2cea03cc5cf02f205dc4bb8adb0e7201e4b3d4089819a02ac15c802b00cf326c726405d8c92367202ac3ab031a) (ReplayFast.packedGroup 6 0x1994017803710a1014616d82df00a22f6c3248363257200dc17487ad10a21a2c135831880a30d8c333803710a259ba01bc76305b60b7c0c88abe805f0d8cb37400f80de012403a800f02160d8c01781870c921c6401b839903065e143e5884d00a20d540c440518092042c1b181870c92060c0f887192f0a1f2c02887ab021e04d4ab187f310d60c12028c049070100de0448186805f01bc0248081074a0e7c01783810092042c1b181830e425e143e5884d0f82049ca6f864d00f500be0858363074a060c39097850f8e1ee43e587b3073e081c028837d0312199c1758325070e08ac14d8036801f01bc16c800f005e0e641cf8068806f0aec01b825e805f01bc16c800f005e023c1d2816a805f01d4037804906c20b64007802f074a0e04202402f8092020405083c3038a01ac30e802f278d01ae03583f50e3e07e2050c087074a0382007c049001e03ac368814b0cb6012c0ae400f80de0b6403a83630c921c6400780a1026a07b4ab18305073206fc28d814881431924037836305b2026c38c8399034a03c433296b30d760ecc3dc854705825142007c06f0092028404d800f02960afc17740a180de0d8c02480a107320e041d040a180ea132436881ed026a5f9c0ee83f5029101d6040806f0092063c06482d9026e0e941cc80d300e601d4063835b2f4101d60c782d9026e0e9403980490192035435d80d30766307403a86030132132404140998e32199431a8180810301bc07683a3074a0e6418f808101ae012417187190c92078435d817904122ba40134089840e1aec0bc810f0e321924574807a81030124171871905b61bd40f78be50932009a037c2c300de020404c83a9073a022204ccb1316320b740f54089809202c404080a70c92272c18d838101125c441bc4089814e029435d83af009202c43248c1d0a06512c0f48b79120a24046858ba10f82180c23a80a101310206037804901620e941d18399162a2c9454c864906ca0204017861c81030e8c0f581f5009202c41d28b250e324f1c3e08b1f163a260c07a87b080df0124058806f01520e949e383990112020432480b30e322ad45cc8365026a558c3e08bc081670124058864901121c7cbf3851302562abc5c780f308f5020602480b11576038c3408b9f297e02045c881510f822f1a054c06f032a0bb409f80a90cf20bb40ca804901620c6c4e5819b074102a602485cc80df01240378380814f2eb45c282dd01c502965c98b7705ba06ea04cc8f1040901be0248195074a02640378aba81330e641d28195009202640378aae8133012405887190c92022404c81350256140c05d847a8133012405880890a060522044c1ed03de04aa037c1350b9901261c68049011203b2024c04901320e34357806f099a0acc161825f1842002a04cc09907460e34024869b0d4e0ddc13a83a9072a042402580590b16185c0a3824510b9026604c838d0586012400680a500de1abc6fe838d0212052c2568476814b1abc353811a80df01bc1c682c280df01240378371071a29b499c80a50d4e171c08d814b02120ea43278394814b1abc024406f81320ddc024c04900de0e3404c8275021204ec052862100b235940a58d55028e0ea408f8afd0fc64a1ca52891a814b0e3404c827506c20b0a04cc38d01110126024800b00920e3499c80a68113070c161406f809222fc03780a905a101be04c8049071a01bc0488395117e19d43aa8089071a029413a4099809222fc04c80b3016e4a844bf855b264a185a05bc04901530acc05440b38296026602488bf125e0264153942503be25fc1cb855b0ace0bf400a822901530e34053c9cf05850266037838d009222fc497801d02f60acc4c081090e4a0e540258274803b0be417d801d2aed01be02488bf125e0e8c1cc873111324bc44c0888d03b20acc16a82ad12e101261c68049294a01bc1d183990e62070c48493c716962ec403188f7033e0662037c38d001a01bc024814b133610dc161406f80c60e341d4839500920b0c1c68275001a181c052404980c60e340378049013209d41d48395278602960258108813301244ad80a700924e94008853b0cea0acc9ea80130b264ce44ad85ab074e085a037c049274a004429d82b327aa4f0c99c93e112b60e341d183a50732070c9e38d0917620ba426092ed17fa009c6fd80e3037607ac1ed8130809301bc39892f103ae076402485f705960adc04c80a5003a18dc0bd40a580de012416585ab3026176410e409984aa1ae4c09404980de1cc497881d903ae4f1c0e183a3071a4f5404c80590d720fa402440999762018c291406f80c601bc05480590c2e0fa497280498b560264c098049014902a6037838d27aa133c1a7406f85560a9415b82c905960aac15485ab0abe0b4c565806f015205ea037c059097a06b40378184815318ec34b40a7899e10345a840a58cea375204dc08f05b62afa04cc2cf2542091c386849a812748742569010809b1874206841300da178c2e480930132093400d824900c6013406c8103080e017447d83f9098e026c24582ab0189026e21488a2813310342648063080e0134266805d00520d7c4aa886d1145024e206841300da132420385d50b92178c266805d0052024c95c94772932181430f873506d1024e0148249304e045202ec09b0c3901567b8955f0c7d00be35785e30702)))) (q (q (ReplayFast.packedGroup 6 0x26520b7c01b1335059e00d8af682cb006c1e8416180360eea0afc01b0e25056600d839482ab006c1c7415380363a9a0a8c01b06b1053e00d8350829b006c641414980360d220a0c01b068504fe00d83408273006c19b4137803612c209ac01b0601042600d81088263006c157412d80360a8a04cc01b013104ae00d82748253006c137412780360982091c01b0481047600d82368237006cb474119803604e208bc01b0431045600d82088227006c0f0410f80362b6a085c01b187d040e00d8bf28203006c56240fb80362c3207cc01b161103de00d8c0881e3006c0ac40ed8036054a075c01b0281039e00d8c5e81c7006c55240e18036316a06fc01b181d030600d80c0813f006c04f40958036025206dc01b17c9036600d8ca681af006c60540d580362cca069c01b1965034600d8b70819f006c58740cd80363192065c01b1951031e00d8c32818b006c60840c3803632e202ec04700ba103401580c30af64dbc200840f1e1e15a400f8f351c8e27fc1bf40c3881a080400f40bf862a00ca05ed36f081e028204eca7b0d4a0c4cb9c4015802a0ae402380331e6201be189809c802b006c0378c950512005427f86af07e60f24163409d9f9a113c77c406f806635dc14e82b9013a113c6e8403380de00cc02382b907f501be01985f1008e454422780051e7d00fe00d86868067103401980471ce641ac01f91770802103c8ab811b2ae500ce8bb8e73081e4ce47568251057200cc03780471f0a5adc2009156803b344c195801c8177006c62040b780362b9a059c01b2d1902c6047801b168e0b7c06b408f80360b0a045c80f0d310186206808b081a14d415b80b100b2103403095e10d8e02ac30b80cc80c35784058840d00c61b2c20380b3016e02f405d808f00c102ee08b843f243d023e04784a71dd9018600d8ca501760944133826904a6048c024835300c252ac74c40bd9daa045c8f340bb994a09a459f40b7881a04cc0129096816702c420680b3081a018c3658441080e10342228ed1022e4792059c441088a424a058c047003e103401d805780ae103c09640579b2a088402b864101620e1419a80bc80af011c02e80568163011c02ec449003d015e00d82211e7e018c0be856901f1011e058906900ae02cc755804700ba45e40be913f06063594897405d816202cc7558057008e0172059c0b1016e00ac05b9069016645d42008f3d0cd6455205bc40b1b2a015a059c057025a551402b40b180ae6104109405d9aca0bda02bc05d26de41a402b8fdb062a08bc19e917880af3f6c0588eab227e015c13c917500c60c4c8bc4057846644fc1098057081a45d202bc0571fb602c47558167006610048aa955b0ea220dc2f9929b22f102c6207805d80ba0014205405d842608ca014c6f904b6430200dc029003602c47b8402980ba00a4951801b057501b66e8844f1aed00a603680132f72213ca0c802900da004c2128cd7070101b6a0c93a50c3900a6a0c80b12e6a01b424087ef01625cd4a0c806d0902213c05880b32e6a50640368481016e177c1b48028816f5064a26861b0e5a272a059c0b100365ce2058c40d0c39013628880fa803718742098005071a00ac03694192f1a23ec026873303161af4008801b019a0f04a42404d809a1342054c0df04b901d6054806b00ea44cc45191bd000646fc83f826b08923d2c481827f0c42343c20491b280eb02a403591bf226602c4887800d04fa0a2c86e91bd0b4201d2058c2b52e7101d62a580748153103c03540a7862a1882050c299010b1f1411a406b80c23af401583ec80c33b1c2208ec0809f0dcc11c806b010a0a42003c0010e4a1ba413684388003018c1d2800100c21a9c14c87c52b8a194c32a83a90dba0e6c10f80070fe20a143104001a6de195402782b90452000403086e70ca61a4c29b80d1000e1a9cbd592ff10d1013e34986e7009e015c06880130a6e5ee4434406180c20e6ca9480630dce02841d484cd081232ec0a5800b0209018632a8653045a1adca948063099e102403040a583c60902050c6dd0736194c32a86b7004d000632986550d6e080c000409b8b2a197a04cc04904ed023e1dc8ef48113075c0e9408781ce003a040c8d7105101d62dc85fe80df01dc7a2406b84721b541b9808480d3271424140518df233ac1898f98806f106c1ae834d01b500be2048844803318bc497400f809201bc00783a307520e7400c82d905b60f0c0e6808707e2036c01783e70f8100be037801905b2020400783a300920b6c04383a907860e740e686bb07660ac404d80990c0601740b74019801e01bc1ce83a9074601245b383810032060c0c382070216043c39085430c920fc43e58189109a1f04a6f8126803301241c08b6705be1b141e18be10136192438c83f100fa07d45ed87b10f820c12007c08100de012400782df05b600641d2839f16561b145f0817919ba0de460e8beb08ea00a200cc06f001e0b6c16f804900322cac59b8b350732192438c836315362ca403e81f50f622cbc2648b31295a01ea00cc06f001e0b6c16f804900322fd46098399158e2f9c0bc81910eba4c242ed807a8033003c0f7806f05b600bc1cc801915922fa409a817903221d74984811c80330e64037836300322144430851b18ad006616d876d0ec6064400c8abc805f01bc00782df00920f0c1c08051060a) (q (ReplayFast.packedGroup 6 0x25c203884525460efa04bc34700f34a0c11c829680430084004c3df099e004c04b80790cb600240258026812f133c009865b0296023608c80268043017c03b84cf099200940098f710c7e021c0108407108a4a8c15d8289010706a420240218006008400f8251057a023404182e10f421df42278639249e3b948e890b1237209ec67f408381060082046c41507d6007c31f84f3004201cc041c0ef25cd01ce0bf808d0ae6020c03984b702c50236061815d2eee0322043c51f0149017e0468077099e009402f809701ca4f54a52861508da33dc15482ab0c7e153c67295f30675017e009936f002e02640508f2502960df404385c700bd021e03580870211026602b80bc812f023403b8025082a024eb628791133a2752046c077099e10342038d450113054c2c982ba80ef133c009802700ee196c0a58118810f02c404c81592f2604aa03bc0270056133c2648013037a06dc15c80050cb606cc0bd407580ba3cc2035c08702a203ac03b806b00ea0ea4a2380870092023c049808d09ee0222046c09309a601ac03b83a9288e021c04781cb039e25a4046409380ee01ac03a83a9288e021c024808f0126038400086c32fae13cc044c54510421d5c07f808901f9024e03a806b00ee0ea4a238087011e073c0e5800101c21b0cbeb84f3011b151440f881d0ebe4c240ce89871539022603e886480d70224047806b01d5022604380750092023c07581fd019a0544b93881f10421d7c3ab80ff039e1fdc05b408780ee039a026c1fd009901de2678075811e03ac05b89cb00fa0e04020406b80fa02da033c025053100de1a3825d006e2fec04840298052422405391e080bf133c009865b03b501560128296808b14b40824041804a01aa00dc01b024d004e267802700260114020805509920ea40a5839f02de39cc32680d901a6042c07d80d103da0742022c3a90296009c02f8419008a086c03383a9099e009c0a5805f083201141d2800501662a82022c4c90089017e37384cf293e18fc05980051205004e1d4814b004e133c39480130006017c01a87e728fa008437385510866075420b92e880bf004c02f86fd00c600941d4821b1f16197202fc0130752052c013841900be086c033c4c90929017e04b80028027133c02a801309920d12009c3a9029600949b7840d0802009c00985951c620e2414a805f0a622364735405f8a623b7a009c02b0752052c012936f081a100401393bb002638c41c482950a623832009d3bb0026133c02a802b00421034200936f28fa10b421386e7004a1ca41d4949f08d202a40c08da712150156394851d08321544216859502e2075420e40458c7e3dc42a7804300aa22242b680ae8087257c3f380030892348201cc0c1022a03c446180ea806304dc1ae82f0805f0acc16b4025881e104c0128031001a00bc14082870ac6280c24680ab02ea168425f95c9007100be01880250812103c2098043026a00bcb9c8a030ac60114055800b010e045c051868514f501160ba831114f64cd400580aa8087010c26793c70165010e012840f2e7100c60068031004a103c2048043057602b430640438c7e0a1c39f4031804a103c7b88031004a1024207841300860aec13e801f0d22002c09f9738808700c40128409081e104c9519739003e00bc005813e806302340128409081e104c36d82810576007c7b8863f02b6002c34880b5278a34640c18a7a804b0014006840f004a000c15c8067008601141288ca500be041c01886c72fa2128c1c181b5003e0cfc044809280bf103c01280030572019c1288ca50086102420982b9036e06f4481801f0016006cb75928280870014012840f07464f1c1d281070a5a1b1a018c21b02850096006808d004a10242098077000a01d401884cf00860c8c0b28365029d010e10d83a3016500c6012841300ee001403a800d011a102420781350646086c1d1803106ad00960068409081e104c128808d05720094021805f01ba326a02fc30f00bd010e099843f088210cc57290b904e632940978d48804b0ae463c843f0856110401281450086088c3be873d1b2a55a480a4145a072497c13f923c80cf00ac00190b100ce03743b240938826102404983df1ee20ae40338e95062d03760de81068197104c03040ab80ba102a03cc4cf075202ac03c80c281570ea41d180cc80f3037426483a90156133c03c817f03ee0dac1e287cb0ebe502406540dd8752033a055c07900ba01dc26780790752011c00f84bb0816238c220851f037202ac2138fcd1ace01c48a8831301b9043602e810c80f30e8c26780788177185c164832680f30ea40c780270272030c0c8814500f20a3c6b2864d073a202c05d82eb02d619940638669019505ae40a8dbf03ee05aa0c8c3a90cb60ea406180270322319a0c9c14d013d0646067813b004d063e1d480cc823305bc73982ef0232030a06ec45b00af00ec02b80dd26de3a8a06ec047003e037402b803b031e094499c82b908923cca0c7c2b9008e007c047827b26de43240c98f3281bb015c01d936f2299015e00f8441008d00ee023801f00ba00ec02e8047003e110402b85a50d4e4cd425d40a5aade037200dc01b0149062e00d825880cb006c032418780360d2a0c2c01b07a905b600d816c804f006c01341838036100a0c0c01b07fd05fe00d83b082f3006c1fe41778036) (ReplayFast.packedGroup 6 0x23a001c00301ea03cc01a4089936202542278484809b022402640098012013200dc2bd003500be017804c801f0af4007404f809e013205dc4e9009902e615e8184816f0af40b640b5857a05e2058cda7009902be15e815e815b267402640ab857a0552054c1530099000e001966c814f0af409c40a59c0a0132051c2f5009902860ab804c8137000c0ba4099857a04c204bc5c300990256001881681271e44026408ba94a0132043c2bd024d021615e812281030af408e407f9082013203ec519009901ee422804c80ef4f540264073857a440a038c00320fd01ae11d804c80b308f4026403f8006420a01ec0031f2500ee0019058806b000c721401d800604ec7d38ef7089e3e62001c003007e00ec110803d000700ec047801d00060094110826904d600d40be8d9515862cfc0e3840d089e384200ec05d003900d602c806300d609a4135803480d701640318003004a088403b85a704e2044202cc003004a088409e82691cc500ee110802500760a6401fc063000621fc16280588077005c03980050006088401d8063007d00ee01d80031c4201c4227806a80ef000c110813d00c63032039c017000a00ec206822100063fac6068025005a0a4a038c003235901ae0018658805b1a9c6ec808b005900ee01d806a803b005c00e93c5000a0432035c017003a4f14002863e803b001400e403b802e088401285b9052600ac03586a71bb200b43718879101e00ea035c221000600fe16284851ce60c2c05c8efa806b000c0128172803b000c1628221090a39cc4d8830b089e3bea001c035000610340128221010a000c015803500061034110801d00c100d601a8003081a08840128299133201ec1494035800600d4001840d017a00fc001840d004a088400b83770b8e023a01fc003081a08840128299000a000c2068221004a0a64149832b095601da01ac633005b026c00094668007005c001802d043e3762016c00300c6009411080a08007000c002822100d6148c11084410051000e0388003006a0884357802d04a200fc039833904d202fa039c0250442394412981c1116101c601a8025044201e412f8293011d000e110803500e21b2c012807900e6000c1e5887080f30cac255807900f70f1c1e48399059901e619580778576344c385894480e743c418a8fb080e3009473383151dad00d60358025044200b447082690be100b62c68221004a00b41118ca50f021f6c0388035153e18fa038c95911960f8a035c2210df2029c6754035806a110c4af401580c610340b4801480c3097c047405f84a20e94398839904ca4bc412f87c503ae0764159805f254216bc30788bf0b2e547400884c11386093202fc73122061f843a98d088027004c1d2811501f2033c23c83990746043ca5a80e28027004c267808f07324f1c1b78176809b017c08183990099017e03d810100be031400980d727220ea406a405f8202017c06a839d01b61aec03d864f0a2a512a02fc09508ae0402026c101009a0e94062404d81b6013404a80d7074652dc06a404d81b6133c06f8719009a023c1d193c706de0fc40c48b2703ea12645ee404d84a2017c1d280c502020944030809500fa017c267800f01ae1c6c026406181be0184128805f001e01ac04a80d70e3e013623c804d07460352035c01300d60d8c0388649012a04040fa87b1099203da038c013018901ae38c80c480c3025403e810080bf017c009806b012a07ec047800f018a017438e8047001a04041b3807d078a3a8c3e78441089e34f202fc06b011e017c1b3810080bf025406b847900d6003c1e64059802e1882029c40d002a17c2011c5e5009201c2010c725073e223200bce25002e014c011802501960a6200bc05300b20dcc0128023002e13346aa814b004202ec4914059804a008c00b80cb1b4e0082029c01700920e040658023007b273c0474023802e008c0a583a300120082011c03d004600940298607011d014e01280cb052d008e01e80530046005c02c822700be0dd401082b31b99017e0a58053007a0e8c1074059809232741be403da6de009429f84150572100429a40238b2e0ed409282b9002e01640a38023024200f41f093c110d21154213869f28f900f6029801700b205f42cb83b5028e008c4ed811f0242018c01293b9052e118c373865f010206bc0a54039804a015a00bc025002e009c0658057278e028415c84c9099e02cc0d48038802f155c01280cb0076005c00f87c50251008609381870245005e02b82988013004c01284cf00ee017c0048061007a008402b80f301ea009c0398401108a005c0a7814d0c8e396a039c077004a00f4004805f00c2133c010805701e603d472c8441079500f601e8401108a0184004805f00ee133c264802500264dbc0c982bb05320a9c1a38149029e050428a86650c8e258435d8112807b01fc9ea82b3004a133c03b805f00c201fc236841507d601e426482bd002600f414c834700ae18fc2798087140605d40398b9680ff0094030841500ee024a030c079001200940098063080e018442281410096064a03cc00900f2101c422816480f30454004805f00ee133c01280130042015c07980f502ce079c0678647255d00869e380790351002602f8077099e00940098009022a01fc0b380cf0c8e196c790400980be01dc267802500420d1c9e380091ee2))) (q (ReplayFast.packedGroup 5 0x1f405d80270c62006c94d800a80374a6c0224019800e000403f811b000600049e3807f074a0a641cc82b300ee019419482b9035100460038251000600041d2801300222264013813b009618841a680c6802300041d2808c801b045c04e4007800e000c00083a50732023c4e7805f05664ce4a8e89e1002229e404789cf012e2d3c20a40078002000c1d2808f00be0232001c001074600040018007003a003a003c001000e0dd41d2865b003200cc15c80410055001e023800300020e9400382b92672023c12f807303e60dc432d806c8007003415c800300020e9400d827b044e08949dd805a8037012400d400d8002003400ec375074a006e32d808c801b000c0248001074a196c047800d0b8e0df2001c001074a000c0008375003209ec15c8025008e196c01980411df239847ec8fab056656c41ee8fba803300f41d2865b008200ca001c001000e4ce400184cf074a009c3538c54800700041d280072672011c32d8f8500665c9412f81f300065c0c004852c800f05bc01e40038572011c68a8d771ba200cc1f282b30faa1e3cb118f871f75000600b801b0072007c02480010572019a000c01b000e000400f8049007200b400180210132021c04280a70c4200740558225299e130411f84cf07ae0064040818d295a02e2010c01b000e000400f8049007200b4001806b00420094a678019099a0e6c05084148043006c00f80490072019a003c01b003e012401c802d0006009445f97c505320ae401883a9000e0e4c048802102de15b401380690c4210542f580e9006d00c600d801f009200e401282990572133c0168003004e013c5508b0b2a7e49ea00fc0030072006c01d8001006a165c32f863108b600641cd84cf004a009c082956b119200c400f403b808e00e42f88055007500e600d86a7003600e4024805704f60ae4001805b010e02dc021405b811602b404989d480af006c3538005003600e402480250526000c03c80888007006c001805d1d1e0122027c04903160124739812d004e013c32780a680074dbc001402b803e011c2248ef88007006c266802500ae133c0158003004e045407580f101da04ec190401b8166006a02ac2b9068e02f40378032806b273c033808e8037005c00d402d80aa018200dc01b00b6188404c801b0c4205bc1d480350572009400480748037005c1c0802d044a089c5c5837b00b60acc051801b266a02d2016c017000a00b402d8025065e02c40449335003500b61c0805b000a00940588293005a02d202dc039007501065ad86492fa6193402d403b808200ea03ac1a9004e027c075978101d9010615c8074806b0104012866d0532) (q (ReplayFast.packedGroup 3 0xd8407d4007800600040028023278e0e8c029800f000e058401740078046101c01f807b00c900160008413002e00040318007000a0ae4159800b044a000401181610b26101c05a8009014a1342005c0010046003c02640078002018c000840d000a000c011802911c2148c07a825d088201c2002c0010006018c029400380021abc00080030512164c00a800f056602a2001c0050002103404d4001802e00041d18025000600b4008800700060a641128227057200041d293c70016006439880af07164a6c4648d9110d100660008d0d0021002e001800705320acc0008011044a089c1d293c700b20064a7484cd03b2) (ReplayFast.packedGroup 2 0x1082600040318017000a001c12880090016004c1b28003000a4f1c000802305721034006400b8012000c000840d0052014422085228013000c00283a300120ae4041400980060004206802900e2110401f40078002008c047800706c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36991 : (runProg 6 (evenMask 217) (s36991,get4 s36991 0) p36991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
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
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h56 h76 h86 h88 h90 h94 h100 h102 h104 h106 h108 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36991 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,Z7128,(R u1 Z3 1)⟩,⟨(R u79 Z786 79),(R Z4745 u76 76),Z7755,(R u79 Z786 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5490 u106 106),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u63 Z2820 63),Z6598,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z164 u36 36),Z3998,Z7229,(R Z164 u36 36)⟩,⟨Z1004,(R Z4887 u106 106),Z1004,Z1004⟩,⟨Z2104,(R Z5835 u56 56),Z2104,Z2104⟩,⟨Z3068,(R Z6757 u104 104),Z3068,Z3068⟩⟩,⟨⟨Z379,Z4209,(R Z7382 u104 104),Z379⟩,⟨Z1287,(R Z5045 u76 76),Z1287,Z1287⟩,⟨Z2355,(R Z6046 u88 88),Z2355,Z2355⟩,⟨(R u127 Z3249 127),Z6893,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z643,Z4524,(R Z7576 u118 118),Z643⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5219 u56 56),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2545 49),Z6255,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3495,Z7026,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3761,(R Z7150 u118 118),(R u65 Z27 65)⟩,⟨Z864,Z4766,Z7793,Z864⟩,⟨(R Z1918 u102 102),Z5630,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z6647 u104 104) u118 118),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z212 1),Z4042,(R Z7265 u104 104),(R u1 Z212 1)⟩,⟨(R Z1045 u22 22),(R Z4915 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2144,(R Z5857 u56 56),Z2144,Z2144⟩,⟨Z3110,(R Z6794 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z437 65),Z4318,Z7485,(R u65 Z437 65)⟩,⟨Z1357,(R Z5070 u56 56),Z1357,Z1357⟩,⟨Z2384,(R Z6094 u118 118),Z2384,Z2384⟩,⟨(R u63 Z3271 63),Z6916,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z697 u30 30),Z4628,(R (R Z7616 u104 104) u118 118),(R Z697 u30 30)⟩,⟨(R u94 Z1536 94),Z5260,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2598 49),(R (R Z6374 u88 88) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3546,Z7047,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,Z7175,(R u1 Z44 1)⟩,⟨Z952,(R Z4806 u106 106),(R Z7817 u118 118),Z952⟩,⟨(R u38 Z1936 38),(R Z5706 u56 56),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2965,Z6713,Z2965,Z2965⟩⟩,⟨⟨(R u86 Z276 86),(R Z4098 u76 76),(R Z7292 u118 118),(R u86 Z276 86)⟩,⟨Z1133,(R (R Z4959 u76 76) u106 106),Z1133,Z1133⟩,⟨(R u108 Z2224 108),Z5907,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3152 127),(R Z6822 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4360 u56 56),(R Z7511 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨Z1390,Z5142,Z1390,Z1390⟩,⟨Z2454,(R Z6143 u104 104),Z2454,Z2454⟩,⟨Z3324,Z6959,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z726 15),(R Z4668 u106 106),Z7651,(R u15 Z726 15)⟩,⟨(R Z1629 u30 30),Z5299,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2671 u36 36),Z6435,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3595,Z7072,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,(R (R Z7208 u88 88) u104 104),(R u1 Z104 1)⟩,⟨Z978,(R Z4846 u56 56),Z7850,Z978⟩,⟨Z2015,Z5748,Z2015,Z2015⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6734 u88 88),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z343 79),Z4148,Z7340,(R u79 Z343 79)⟩,⟨(R Z1203 u22 22),(R (R Z5005 u76 76) u106 106),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2329,Z5998,Z2329,Z2329⟩,⟨Z3215,(R Z6865 u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z557 79),Z4464,(R (R Z7546 u88 88) u104 104),(R u79 Z557 79)⟩,⟨(R u26 Z1408 26),Z5179,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u113 Z2528 113),Z6195,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3436,(R Z6999 u118 118),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z749 79),Z4714,(R Z7687 u118 118),(R u79 Z749 79)⟩,⟨(R u38 Z1729 38),Z5443,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2691,Z6539,Z2691,Z2691⟩,⟨Z3644,Z7097,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3719,Z7133,(R u1 Z7 1)⟩,⟨(R u79 Z793 79),(R Z4750 u76 76),Z7763,(R u79 Z793 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5496 u56 56),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u127 Z2840 127),Z6607,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z173,Z4006,(R Z7236 u118 118),Z173⟩,⟨Z1011,Z4893,Z1011,Z1011⟩,⟨Z2109,(R (R Z5840 u56 56) u106 106),Z2109,Z2109⟩,⟨(R Z3094 u44 44),Z6763,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z401 u104 104),Z4224,(R Z7397 u118 118),(R Z401 u104 104)⟩,⟨(R u26 Z1296 26),(R (R Z5051 u56 56) u76 76),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u38 Z2359 38),Z6062,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3254 127),Z6898,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4534,Z7596,(R u79 Z656 79)⟩,⟨(R Z1469 u30 30),(R Z5240 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2549 49),Z6298,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3501,(R Z7034 u118 118),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3765,(R Z7155 u104 104),(R u65 Z31 65)⟩,⟨(R Z914 u90 90),Z4773,(R Z7799 u104 104),(R Z914 u90 90)⟩,⟨Z1923,(R Z5640 u56 56),Z1923,Z1923⟩,⟨(R u49 Z2921 49),(R Z6667 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4056 u76 76),Z7271,(R u65 Z226 65)⟩,⟨(R u86 Z1052 86),(R Z4920 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2154,(R Z5861 u56 56),Z2154,Z2154⟩,⟨(R u108 Z3114 108),(R Z6803 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u65 Z447 65),Z4326,(R Z7491 u88 88),(R u65 Z447 65)⟩,⟨Z1366,Z5090,Z1366,Z1366⟩,⟨(R Z2398 u102 102),Z6099,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3293 127),Z6929,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z706,(R Z4640 u56 56),(R Z7628 u118 118),Z706⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5265 u56 56),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2623 113),(R Z6390 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3564,Z7052,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,Z7184,(R u65 Z64 65)⟩,⟨Z965,Z4811,(R Z7827 u104 104),Z965⟩,⟨(R u38 Z1940 38),Z5730,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u26 Z2978 26),Z6718,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4108 u76 76),(R Z7310 u88 88),(R u86 Z287 86)⟩,⟨Z1167,(R Z4965 u76 76),Z1167,Z1167⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5959,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3164 127),Z6828,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4368,(R Z7525 u88 88),(R (R Z510 u90 90) u106 106)⟩,⟨(R u26 Z1395 26),Z5146,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2478,Z6159,Z2478,Z2478⟩,⟨Z3351,Z6970,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z731 15),Z4680,(R Z7665 u118 118),(R u15 Z731 15)⟩,⟨(R u94 Z1645 94),Z5303,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u100 Z2679 100),Z6454,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3615,(R Z7082 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,(R (R Z7213 u88 88) u118 118),(R u65 Z118 65)⟩,⟨Z982,(R Z4852 u106 106),Z982,Z982⟩,⟨(R Z2024 u104 104),(R Z5817 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3031 63),Z6739,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z353,Z4172,(R Z7355 u104 104),Z353⟩,⟨Z1235,(R Z5010 u76 76),Z1235,Z1235⟩,⟨Z2342,Z6014,Z2342,Z2342⟩,⟨(R Z3224 u118 118),Z6873,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z586,Z4484,(R (R Z7551 u88 88) u104 104),Z586⟩,⟨Z1412,(R Z5184 u56 56),Z1412,Z1412⟩,⟨(R u113 Z2532 113),(R Z6206 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3452,(R Z7009 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z757 79),(R Z4722 u56 56),Z7740,(R u79 Z757 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5453,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2700,Z6555,Z2700,Z2700⟩,⟨Z3651,Z7103,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,(R Z7138 u104 104),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4756,Z7767,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1860 100),(R Z5507 u56 56),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u127 Z2849 127),(R Z6622 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4022 u106 106),Z7251,(R u100 Z180 100)⟩,⟨(R Z1018 u88 88),Z4900,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2128,(R (R Z5847 u56 56) u106 106),Z2128,Z2128⟩,⟨Z3099,Z6769,Z3099,Z3099⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4236,Z7426,(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 Z1303 26),(R Z5056 u76 76),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u38 Z2363 38),Z6071,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3260 127),Z6904,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4542 u56 56),(R Z7603 u118 118),(R u79 Z660 79)⟩,⟨(R u94 Z1479 94),Z5246,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2570 113),Z6318,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3519,Z7038,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3793,Z7160,(R u1 Z36 1)⟩,⟨Z938,Z4780,Z7804,Z938⟩,⟨(R u38 Z1928 38),(R Z5650 u56 56),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2946 113),(R Z6695 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4072 u76 76),(R (R Z7276 u104 104) u118 118),(R u65 Z237 65)⟩,⟨Z1075,(R Z4926 u76 76),Z1075,Z1075⟩,⟨(R Z2162 u44 44),Z5865,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3119,Z6808,Z3119,Z3119⟩⟩,⟨⟨Z455,(R Z4341 u106 106),(R Z7500 u88 88),Z455⟩,⟨Z1375,Z5098,Z1375,Z1375⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6115 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3297 127),(R Z6947 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4650 u106 106),(R Z7632 u118 118),(R u94 Z711 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5289 u56 56),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2634 113),Z6402,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3574,Z7058,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,Z7189,(R u65 Z68 65)⟩,⟨Z970,Z4834,(R Z7831 u104 104),Z970⟩,⟨(R u38 Z1944 38),(R Z5736 u106 106),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2986,Z6723,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z309 15),(R Z4116 u76 76),(R (R Z7318 u88 88) u118 118),(R u15 Z309 15)⟩,⟨(R Z1177 u88 88),(R Z4987 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 (R (R Z2291 u76 76) u106 106) 108),(R Z5974 u88 88),(R u108 (R (R Z2291 u76 76) u106 106) 108),(R u108 (R (R Z2291 u76 76) u106 106) 108)⟩,⟨Z3177,Z6844,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z519 15),Z4440,(R Z7530 u88 88),(R u15 Z519 15)⟩,⟨Z1399,(R Z5169 u56 56),Z1399,Z1399⟩,⟨(R Z2504 u104 104),Z6167,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3359,Z6978,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z737 15),Z4694,(R (R Z7671 u104 104) u118 118),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5308,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2683 100),(R Z6466 u104 104),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3619,(R Z7087 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3886,Z7218,(R u65 Z129 65)⟩,⟨Z986,Z4857,Z986,Z986⟩,⟨Z2029,Z5824,Z2029,Z2029⟩,⟨(R u127 Z3049 127),(R Z6746 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z366,(R Z4180 u56 56),Z7361,Z366⟩,⟨Z1273,(R Z5034 u76 76),Z1273,Z1273⟩,⟨Z2347,Z6026,Z2347,Z2347⟩,⟨(R u63 Z3235 63),(R Z6881 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4498,(R (R Z7562 u88 88) u118 118),(R Z590 u44 44)⟩,⟨Z1427,(R Z5190 u56 56),Z1427,Z1427⟩,⟨(R u113 Z2536 113),Z6222,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3460,(R Z7014 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z761 15),Z4732,Z7745,(R u15 Z761 15)⟩,⟨(R Z1787 u36 36),Z5460,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2738 113),(R Z6563 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3686,Z7108,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R Z7145 u104 104),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4762,(R Z7778 u104 104),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1873 38),Z5604,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6639 u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z194,Z4034,Z7256,Z194⟩,⟨(R Z1022 u88 88),(R Z4904 u76 76),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R Z2134 u106 106),(R (R Z5851 u56 56) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3106,(R Z6777 u118 118),Z3106,Z3106⟩⟩,⟨⟨(R u1 Z415 1),(R Z4244 u56 56),(R Z7451 u118 118),(R u1 Z415 1)⟩,⟨(R (R u26 Z1310 26) u30 30),Z5062,(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨Z2367,Z6087,Z2367,Z2367⟩,⟨(R u63 Z3265 63),(R Z6910 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z693,Z4550,Z7611,Z693⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5254,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u113 Z2577 113),(R Z6354 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3536,Z7043,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,(R Z7170 u118 118),(R u1 Z40 1)⟩,⟨Z948,Z4800,(R Z7813 u118 118),Z948⟩,⟨(R u38 Z1932 38),Z5693,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2955 113),Z6706,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u38 Z251 38),(R Z4092 u76 76),(R Z7288 u118 118),(R u38 Z251 38)⟩,⟨(R u94 (R u86 Z1119 86) 94),(R Z4935 u76 76),(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,⟨(R u108 Z2217 108),(R Z5872 u56 56),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3127 63),(R Z6816 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u26 Z473 26),Z4350,(R (R Z7505 u88 88) u104 104),(R u26 Z473 26)⟩,⟨Z1382,(R Z5124 u56 56),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6131,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3317,(R Z6955 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z715,(R Z4660 u106 106),Z7646,Z715⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5294 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2647,Z6418,Z2647,Z2647⟩,⟨Z3589,Z7067,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z87,Z3873,(R Z7203 u88 88),Z87⟩,⟨Z974,Z4838,(R Z7840 u118 118),Z974⟩,⟨Z1989,Z5743,Z1989,Z1989⟩,⟨(R Z3013 u90 90),(R Z6729 u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z334 79),Z4130,(R Z7325 u104 104),(R u79 Z334 79)⟩,⟨Z1187,(R (R Z4995 u76 76) u106 106),Z1187,Z1187⟩,⟨Z2319,Z5990,Z2319,Z2319⟩,⟨(R Z3201 u30 30),Z6855,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z550 79),Z4454,(R (R Z7539 u88 88) u104 104),(R u79 Z550 79)⟩,⟨Z1404,(R (R Z5175 u56 56) u106 106),Z1404,Z1404⟩,⟨(R u49 Z2524 49),(R Z6179 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3397,(R Z6994 u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z744 79),Z4704,Z7682,(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5312,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2687 100),Z6490,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3637,(R Z7092 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z146,Z3978,Z7224,Z146⟩,⟨Z990,Z4881,Z990,Z990⟩,⟨(R u38 Z2045 38),Z5828,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z3057 127),Z6751,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z375,Z4196,(R Z7375 u118 118),Z375⟩,⟨(R Z1282 u90 90),(R (R Z5040 u76 76) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2351,Z6034,Z2351,Z2351⟩,⟨(R u63 Z3241 63),(R Z6887 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4504 u56 56),(R (R Z7566 u88 88) u118 118),(R u15 Z621 15)⟩,⟨(R Z1442 u90 90),Z5211,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2541,Z6230,Z2541,Z2541⟩,⟨Z3467,(R Z7019 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z765 15),(R Z4738 u76 76),(R Z7750 u104 104),(R u15 Z765 15)⟩,⟨(R u100 Z1797 100),(R Z5481 u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2745 113),(R Z6574 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3694,Z7114,Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,Z7129,(R u1 Z4 1)⟩,⟨(R u79 Z787 79),(R Z4747 u76 76),Z7756,(R u79 Z787 79)⟩,⟨(R u100 Z1847 100),(R (R Z5491 u56 56) u106 106),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u63 Z2826 63),Z6599,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z165 u36 36),Z4000,(R Z7231 u104 104),(R Z165 u36 36)⟩,⟨Z1005,(R Z4888 u106 106),Z1005,Z1005⟩,⟨Z2105,(R Z5836 u56 56),Z2105,Z2105⟩,⟨Z3071,Z6760,Z3071,Z3071⟩⟩,⟨⟨Z380,Z4210,Z7387,Z380⟩,⟨(R u26 Z1290 26),(R Z5046 u76 76),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u38 Z2356 38),Z6050,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3250 127),(R Z6894 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4528 u106 106),(R Z7590 u104 104),(R u79 Z645 79)⟩,⟨Z1447,Z5220,Z1447,Z1447⟩,⟨(R u49 Z2546 49),(R Z6266 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3496,Z7031,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3762,Z7151,(R u65 Z28 65)⟩,⟨(R Z887 u22 22),Z4767,(R Z7794 u118 118),(R Z887 u22 22)⟩,⟨(R Z1919 u102 102),(R Z5634 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R Z6648 u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u1 Z213 1),Z4044,Z7268,(R u1 Z213 1)⟩,⟨(R Z1046 u22 22),(R Z4917 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2145,Z5858,Z2145,Z2145⟩,⟨(R u108 Z3111 108),(R Z6796 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u65 Z440 65),Z4320,(R Z7486 u118 118),(R u65 Z440 65)⟩,⟨Z1362,Z5071,Z1362,Z1362⟩,⟨Z2390,(R Z6095 u118 118),Z2390,Z2390⟩,⟨(R u63 Z3274 63),(R Z6918 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z702,Z4634,(R Z7617 u104 104),Z702⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z5261 u106 106),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u49 Z2610 49),(R Z6379 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3547,Z7049,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3847,Z7176,(R u1 Z45 1)⟩,⟨Z960,Z4807,(R Z7820 u104 104),Z960⟩,⟨(R u38 Z1937 38),Z5727,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2966,Z6714,Z2966,Z2966⟩⟩,⟨⟨(R u86 Z281 86),(R Z4100 u76 76),(R Z7293 u88 88),(R u86 Z281 86)⟩,⟨Z1153,(R Z4962 u76 76),Z1153,Z1153⟩,⟨Z2229,Z5915,Z2229,Z2229⟩,⟨(R u127 Z3153 127),Z6825,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4362,(R Z7522 u88 88),(R (R Z507 u76 76) u106 106)⟩,⟨Z1392,Z5143,Z1392,Z1392⟩,⟨(R Z2475 u44 44),Z6146,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3325,(R Z6964 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z727 15),(R Z4672 u106 106),(R Z7653 u104 104),(R u15 Z727 15)⟩,⟨(R Z1630 u30 30),(R Z5300 u56 56),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R (R Z2672 u36 36) u56 56),Z6438,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3596,(R Z7075 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R Z7209 u88 88),(R u65 Z115 65)⟩,⟨Z979,Z4847,(R Z7851 u118 118),Z979⟩,⟨Z2016,(R Z5750 u56 56),Z2016,Z2016⟩,⟨Z3018,Z6735,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z344 79),Z4160,(R Z7341 u118 118),(R u79 Z344 79)⟩,⟨(R (R Z1204 u22 22) u56 56),(R Z5007 u76 76),(R (R Z1204 u22 22) u56 56),(R (R Z1204 u22 22) u56 56)⟩,⟨Z2330,(R Z6002 u104 104),Z2330,Z2330⟩,⟨(R u94 Z3216 94),(R Z6866 u104 104),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R Z562 u76 76),Z4468,(R (R Z7548 u88 88) u104 104),(R Z562 u76 76)⟩,⟨(R u26 Z1409 26),(R Z5180 u56 56),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2529 113),Z6198,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3437,Z7000,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z751 79),Z4716,(R Z7734 u104 104),(R u79 Z751 79)⟩,⟨(R u38 Z1730 38),(R Z5447 u106 106),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u100 Z2692 100),(R Z6542 u104 104),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3645,Z7098,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3722,Z7134,(R u1 Z8 1)⟩,⟨(R u79 Z794 79),Z4751,(R Z7764 u118 118),(R u79 Z794 79)⟩,⟨(R u100 Z1854 100),(R Z5503 u56 56),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2841 127),Z6615,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u100 Z174 100),Z4008,Z7237,(R u100 Z174 100)⟩,⟨Z1012,Z4894,Z1012,Z1012⟩,⟨Z2121,(R Z5841 u106 106),Z2121,Z2121⟩,⟨(R Z3095 u44 44),(R Z6765 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4226 u106 106),(R Z7398 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨(R u26 Z1297 26),(R Z5052 u76 76),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2360,Z6063,Z2360,Z2360⟩,⟨(R u127 Z3256 127),(R Z6899 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4536,Z7597,(R u79 Z657 79)⟩,⟨(R Z1470 u30 30),Z5243,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2550 49),Z6302,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3505,Z7035,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3767,(R (R Z7156 u104 104) u118 118),(R u65 Z32 65)⟩,⟨Z917,Z4776,(R Z7800 u104 104),Z917⟩,⟨(R u38 Z1925 38),Z5643,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2932 49),Z6670,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4062 u76 76),(R Z7272 u104 104),(R u65 Z227 65)⟩,⟨(R u86 Z1053 86),(R Z4922 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2155,Z5862,Z2155,Z2155⟩,⟨Z3115,(R (R Z6804 u88 88) u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z449 65),Z4328,(R (R Z7494 u88 88) u104 104),(R u65 Z449 65)⟩,⟨Z1369,Z5091,Z1369,Z1369⟩,⟨(R (R Z2399 u102 102) u106 106),Z6102,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3294 127),(R Z6930 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z708,Z4642,Z7629,Z708⟩,⟨(R u94 (R Z1549 u90 90) 94),Z5266,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2624 113),(R (R Z6394 u88 88) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3566,(R Z7054 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,Z7185,(R u65 Z65 65)⟩,⟨Z966,Z4812,(R (R Z7828 u104 104) u118 118),Z966⟩,⟨(R u38 Z1941 38),(R Z5733 u106 106),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2979,Z6719,Z2979,Z2979⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4110 u56 56) u76 76),(R (R Z7313 u88 88) u104 104),(R u86 Z290 86)⟩,⟨Z1168,(R Z4980 u76 76),Z1168,Z1168⟩,⟨(R u108 Z2274 108),Z5962,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3165 127),Z6840,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z4424,(R Z7527 u88 88),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u26 Z1396 26),Z5147,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R Z2479 u44 44),(R Z6162 u118 118),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3352,Z6972,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z732 15),(R Z4684 u56 56),(R Z7667 u104 104),(R u15 Z732 15)⟩,⟨(R Z1657 u88 88),Z5305,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2680,Z6455,Z2680,Z2680⟩,⟨Z3616,(R Z7083 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3883,(R Z7214 u88 88),(R u65 Z126 65)⟩,⟨Z983,Z4853,Z983,Z983⟩,⟨(R Z2025 u104 104),(R Z5819 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3036 63),(R Z6741 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z356,Z4174,Z7356,Z356⟩,⟨(R u26 Z1236 26),(R Z5030 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2343,Z6019,Z2343,Z2343⟩,⟨(R u63 Z3232 63),Z6878,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4488 u106 106),(R Z7553 u88 88),(R Z587 u44 44)⟩,⟨Z1413,Z5186,Z1413,Z1413⟩,⟨(R u113 Z2533 113),(R Z6207 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3454,Z7010,Z3454,Z3454⟩⟩,⟨⟨Z758,(R Z4724 u56 56),(R Z7741 u104 104),Z758⟩,⟨Z1765,Z5456,Z1765,Z1765⟩,⟨(R u49 Z2706 49),Z6558,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3680,Z7104,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,Z7139,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4757,(R Z7768 u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5508,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u127 Z2850 127),(R Z6623 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u100 Z183 100),(R Z4024 u106 106),Z7253,(R u100 Z183 100)⟩,⟨(R Z1019 u88 88),(R Z4901 u56 56),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R Z2130 u106 106),(R Z5848 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u108 Z3100 108),Z6771,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z406,Z4238,(R Z7427 u104 104),Z406⟩,⟨(R u26 Z1304 26),Z5058,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2364,(R Z6075 u104 104),Z2364,Z2364⟩,⟨(R u127 Z3261 127),Z6905,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z669,(R Z4544 u56 56),Z7604,Z669⟩,⟨(R u94 Z1480 94),Z5247,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2571 113),(R Z6342 u118 118),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3521,(R Z7039 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3794,Z7162,(R u1 Z37 1)⟩,⟨Z939,(R Z4781 u56 56),(R Z7806 u118 118),Z939⟩,⟨(R u38 Z1929 38),(R Z5651 u56 56),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2947 113),(R Z6696 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4076 u76 76),(R Z7277 u104 104),(R u65 Z238 65)⟩,⟨(R u94 (R u86 Z1107 86) 94),(R (R Z4930 u76 76) u106 106),(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,⟨Z2189,(R Z5866 u56 56),Z2189,Z2189⟩,⟨Z3124,(R Z6811 u104 104),Z3124,Z3124⟩⟩,⟨⟨Z459,(R Z4342 u106 106),(R Z7502 u88 88),Z459⟩,⟨Z1376,(R Z5099 u56 56),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6118,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3298 127),(R Z6949 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z712,(R Z4652 u106 106),Z7643,Z712⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5290,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),Z6410,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3575,(R Z7061 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,Z7198,(R u65 Z69 65)⟩,⟨Z971,(R Z4835 u56 56),(R (R Z7832 u104 104) u118 118),Z971⟩,⟨Z1977,Z5738,Z1977,Z1977⟩,⟨Z2992,(R Z6724 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z320 15),(R Z4120 u76 76),(R Z7319 u88 88),(R u15 Z320 15)⟩,⟨(R Z1179 u88 88),(R (R Z4988 u56 56) u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2295,(R Z5975 u88 88),Z2295,Z2295⟩,⟨Z3194,Z6845,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z524 15),(R Z4444 u106 106),(R (R Z7532 u88 88) u104 104),(R u15 Z524 15)⟩,⟨Z1400,(R Z5172 u106 106),Z1400,Z1400⟩,⟨(R u49 Z2509 49),Z6170,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3372,Z6979,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z741 15),Z4696,(R Z7672 u104 104),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5309,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2684,Z6470,Z2684,Z2684⟩,⟨Z3620,(R (R Z7088 u88 88) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3959,Z7219,(R u65 Z130 65)⟩,⟨Z987,Z4858,Z987,Z987⟩,⟨(R u38 Z2032 38),(R Z5825 u56 56),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z3050 127),Z6747,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z369,Z4184,(R Z7363 u104 104),Z369⟩,⟨Z1274,(R (R Z5036 u76 76) u106 106),Z1274,Z1274⟩,⟨Z2348,Z6027,Z2348,Z2348⟩,⟨(R u63 Z3237 63),Z6882,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4500,(R Z7563 u88 88),(R Z591 u44 44)⟩,⟨Z1429,(R Z5191 u56 56),Z1429,Z1429⟩,⟨(R u113 Z2537 113),Z6223,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3462,Z7015,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z762 15),(R Z4733 u76 76),(R Z7746 u118 118),(R u15 Z762 15)⟩,⟨(R Z1788 u36 36),(R Z5461 u56 56),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2739 113),Z6566,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3689,Z7109,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,Z7146,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4763,(R (R Z7780 u104 104) u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1875 38),(R Z5605 u56 56),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6640 u104 104),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z199 1),Z4036,(R Z7258 u104 104),(R u1 Z199 1)⟩,⟨Z1023,(R Z4906 u76 76),Z1023,Z1023⟩,⟨Z2141,Z5853,Z2141,Z2141⟩,⟨(R u108 Z3107 108),Z6778,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u1 Z424 1),Z4248,(R Z7470 u104 104),(R u1 Z424 1)⟩,⟨(R (R u26 Z1311 26) u30 30),(R Z5066 u106 106),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R u38 Z2368 38),Z6088,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3267 63),Z6913,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4552,(R Z7612 u104 104),(R Z694 u30 30)⟩,⟨(R u94 Z1530 94),(R Z5255 u56 56),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R Z2593 u118 118),(R Z6362 u88 88),(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3540,Z7044,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3813,Z7171,(R u1 Z41 1)⟩,⟨Z949,Z4801,Z7814,Z949⟩,⟨(R u38 Z1933 38),Z5700,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2956 113),Z6707,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4093 u76 76) u106 106),Z7289,(R u38 Z262 38)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),(R Z4936 u76 76),(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨(R u108 Z2218 108),Z5879,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3128 63),Z6817,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u26 Z475 26),Z4354,(R Z7508 u88 88),(R u26 Z475 26)⟩,⟨Z1387,(R Z5135 u56 56),Z1387,Z1387⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6138,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3318,(R Z6956 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4661 u56 56) u106 106),Z7648,(R u94 Z716 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5295 u56 56) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2668 u36 36) u56 56),(R Z6423 u104 104),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3591,(R Z7068 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z88,Z3874,(R Z7205 u88 88),Z88⟩,⟨Z975,(R Z4842 u106 106),Z7841,Z975⟩,⟨Z1990,(R Z5744 u56 56),Z1990,Z1990⟩,⟨(R (R Z3014 u90 90) u106 106),Z6730,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z335 79),Z4132,Z7331,(R u79 Z335 79)⟩,⟨Z1188,(R (R Z4999 u56 56) u76 76),Z1188,Z1188⟩,⟨Z2326,Z5991,Z2326,Z2326⟩,⟨Z3209,(R Z6856 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z551 79),Z4456,(R Z7542 u88 88),(R u79 Z551 79)⟩,⟨(R u26 Z1405 26),(R Z5176 u106 106),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u113 Z2525 113),Z6182,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3432,Z6995,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z745 79),Z4708,(R Z7683 u118 118),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5432,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2688,Z6534,Z2688,Z2688⟩,⟨Z3639,(R (R Z7093 u88 88) u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z152,Z3980,(R Z7225 u118 118),Z152⟩,⟨Z998,(R Z4883 u106 106),Z998,Z998⟩,⟨(R (R Z2055 u36 36) u56 56),(R Z5832 u56 56),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u127 Z3061 127),Z6752,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z376,Z4204,Z7376,Z376⟩,⟨(R Z1283 u90 90),(R (R Z5041 u76 76) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2352,Z6035,Z2352,Z2352⟩,⟨(R u63 Z3242 63),Z6888,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4508,Z7568,(R u15 Z622 15)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5215 u106 106),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2542 49),Z6231,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3488,(R (R Z7020 u104 104) u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z766 15),(R Z4739 u76 76),(R Z7751 u104 104),(R u15 Z766 15)⟩,⟨(R u100 Z1800 100),Z5484,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2750 u118 118),(R Z6575 u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3697,Z7115,Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,(R Z7130 u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z788 79),(R (R Z4748 u56 56) u76 76),(R Z7757 u118 118),(R u79 Z788 79)⟩,⟨(R u100 Z1848 100),(R Z5492 u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2834 127),(R Z6603 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z166 u36 36),Z4002,Z7234,(R Z166 u36 36)⟩,⟨Z1006,(R Z4891 u56 56),Z1006,Z1006⟩,⟨Z2107,(R Z5838 u106 106),Z2107,Z2107⟩,⟨Z3086,Z6761,Z3086,Z3086⟩⟩,⟨⟨Z390,Z4211,Z7394,Z390⟩,⟨(R u26 Z1291 26),(R Z5047 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u38 Z2357 38),Z6051,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3252 127),Z6895,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4530,Z7594,(R u79 Z646 79)⟩,⟨Z1464,Z5221,Z1464,Z1464⟩,⟨(R u49 Z2547 49),(R Z6286 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3498,(R Z7032 u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,(R Z7152 u104 104),(R u65 Z29 65)⟩,⟨(R u86 Z902 86),Z4771,(R Z7796 u118 118),(R u86 Z902 86)⟩,⟨(R Z1920 u102 102),(R (R Z5635 u56 56) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2912,(R Z6651 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z221 65),Z4046,Z7269,(R u65 Z221 65)⟩,⟨(R Z1048 u22 22),(R (R Z4918 u56 56) u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2146,Z5859,Z2146,Z2146⟩,⟨Z3112,(R (R Z6799 u88 88) u104 104),Z3112,Z3112⟩⟩,⟨⟨(R u65 Z441 65),Z4322,(R Z7488 u118 118),(R u65 Z441 65)⟩,⟨Z1363,Z5072,Z1363,Z1363⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6096 u118 118),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3291 127),Z6922,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u94 Z703 94),Z4636,Z7622,(R u94 Z703 94)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5262,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2621 113),(R Z6386 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3550,Z7050,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3848,Z7178,(R u65 Z62 65)⟩,⟨Z961,Z4809,(R (R Z7821 u104 104) u118 118),Z961⟩,⟨(R u38 Z1938 38),Z5728,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2968,Z6715,Z2968,Z2968⟩⟩,⟨⟨Z284,(R Z4104 u76 76),(R Z7307 u88 88),Z284⟩,⟨Z1154,(R (R Z4963 u56 56) u76 76),Z1154,Z1154⟩,⟨Z2231,(R Z5947 u118 118),Z2231,Z2231⟩,⟨(R u127 Z3162 127),Z6826,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4364,(R Z7523 u88 88),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1393,Z5144,Z1393,Z1393⟩,⟨(R Z2476 u44 44),Z6154,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3327,Z6968,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z728 15),Z4676,(R Z7658 u118 118),(R u15 Z728 15)⟩,⟨Z1631,Z5301,Z1631,Z1631⟩,⟨(R (R Z2673 u36 36) u56 56),(R Z6442 u118 118),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3613,(R Z7080 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R Z7211 u88 88),(R u65 Z116 65)⟩,⟨Z980,Z4848,(R Z7852 u118 118),Z980⟩,⟨Z2019,(R Z5751 u56 56),Z2019,Z2019⟩,⟨(R u63 Z3024 63),Z6736,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4164 u106 106),Z7342,(R u79 Z346 79)⟩,⟨(R (R Z1205 u22 22) u56 56),(R Z5008 u76 76),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2331,(R Z6003 u104 104),Z2331,Z2331⟩,⟨(R u94 Z3219 94),(R (R Z6867 u104 104) u118 118),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z568,Z4470,(R (R Z7549 u88 88) u104 104),Z568⟩,⟨(R u26 Z1410 26),Z5181,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2530 113),Z6199,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3445,(R Z7002 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z754 79),Z4718,Z7737,(R u79 Z754 79)⟩,⟨(R Z1736 u36 36),(R Z5451 u56 56),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2693 100),(R Z6543 u104 104),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3647,(R Z7100 u104 104),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3733,(R Z7135 u118 118),(R u1 Z9 1)⟩,⟨(R Z810 u76 76),Z4753,Z7765,(R Z810 u76 76)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5504,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u127 Z2846 127),Z6616,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u100 Z177 100),Z4018,Z7249,(R u100 Z177 100)⟩,⟨Z1016,(R Z4898 u56 56),Z1016,Z1016⟩,⟨Z2122,(R Z5843 u106 106),Z2122,Z2122⟩,⟨(R Z3096 u44 44),Z6766,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4228 u106 106),Z7422,(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 Z1298 26),(R (R Z5054 u56 56) u76 76),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2361,Z6066,Z2361,Z2361⟩,⟨(R u127 Z3257 127),Z6900,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4538,(R Z7598 u104 104),(R u79 Z658 79)⟩,⟨(R Z1471 u30 30),(R Z5244 u56 56),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2551 49),Z6310,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3506,(R Z7036 u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3773,(R Z7157 u104 104),(R u65 Z34 65)⟩,⟨Z922,(R Z4777 u106 106),(R (R Z7801 u104 104) u118 118),Z922⟩,⟨(R u38 Z1926 38),(R Z5647 u56 56),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2940 113),Z6691,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4064 u76 76),(R Z7274 u104 104),(R u65 Z232 65)⟩,⟨(R u86 Z1057 86),(R Z4924 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2156,(R Z5863 u56 56),Z2156,Z2156⟩,⟨(R u108 Z3116 108),(R Z6805 u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z450 65),Z4338,(R Z7498 u88 88),(R u65 Z450 65)⟩,⟨Z1370,(R Z5095 u106 106),Z1370,Z1370⟩,⟨(R (R Z2400 u102 102) u106 106),Z6106,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3295 127),(R Z6939 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u94 Z709 94),Z4644,(R Z7630 u118 118),(R u94 Z709 94)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5267,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2632 113),(R (R Z6395 u88 88) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3569,Z7055,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,Z7187,(R u65 Z66 65)⟩,⟨Z967,Z4827,(R Z7829 u104 104),Z967⟩,⟨(R u38 Z1942 38),(R Z5734 u106 106),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u26 Z2981 26),Z6721,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4112 u56 56) u76 76),(R Z7316 u88 88),(R Z295 u102 102)⟩,⟨Z1174,(R Z4983 u76 76),Z1174,Z1174⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5963,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3166 127),(R Z6841 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z512,Z4426,(R Z7528 u88 88),Z512⟩,⟨(R u26 Z1397 26),Z5166,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u108 Z2492 108),(R Z6163 u118 118),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3353,Z6974,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z734 15),Z4688,(R Z7669 u104 104),(R u15 Z734 15)⟩,⟨Z1659,Z5306,Z1659,Z1659⟩,⟨(R u100 Z2681 100),Z6458,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3617,(R Z7085 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3884,Z7215,(R u65 Z127 65)⟩,⟨Z984,Z4855,Z984,Z984⟩,⟨(R Z2027 u104 104),(R (R Z5820 u56 56) u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3037 63),Z6742,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z359,Z4176,Z7359,Z359⟩,⟨(R u26 Z1238 26),(R Z5032 u76 76),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2344,(R Z6022 u118 118),Z2344,Z2344⟩,⟨(R u63 Z3233 63),(R Z6879 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4492,(R Z7556 u88 88),(R Z588 u44 44)⟩,⟨Z1414,(R Z5187 u56 56),Z1414,Z1414⟩,⟨(R u113 Z2534 113),Z6210,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3456,Z7012,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z759 15),(R Z4726 u56 56),Z7742,(R u15 Z759 15)⟩,⟨Z1782,(R Z5457 u106 106),Z1782,Z1782⟩,⟨(R u49 Z2707 49),Z6559,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3682,(R Z7105 u118 118),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R Z7143 u118 118),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4760,Z7770,(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5600,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u127 Z2852 127),(R Z6624 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u100 Z186 100),Z4026,Z7254,(R u100 Z186 100)⟩,⟨Z1020,(R Z4902 u56 56),Z1020,Z1020⟩,⟨(R Z2131 u106 106),(R Z5849 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3101,Z6775,Z3101,Z3101⟩⟩,⟨⟨(R u1 Z411 1),Z4240,(R Z7432 u118 118),(R u1 Z411 1)⟩,⟨(R u26 Z1308 26),Z5060,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u38 Z2365 38),(R Z6076 u104 104),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3263 127),Z6907,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z671,Z4546,(R Z7605 u104 104),Z671⟩,⟨(R u94 Z1482 94),(R Z5251 u106 106),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2575 113),Z6346,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3524,Z7040,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,(R Z7168 u118 118),(R u1 Z38 1)⟩,⟨Z940,Z4782,Z7807,Z940⟩,⟨(R u38 Z1930 38),(R Z5660 u56 56),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2952 113),(R Z6702 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4078 u76 76),Z7282,(R u65 Z239 65)⟩,⟨(R u86 Z1108 86),(R Z4933 u76 76),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z2212 u44 44),(R Z5869 u56 56),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3125 63),Z6814,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4344 u106 106),(R Z7503 u88 88),(R u26 Z471 26)⟩,⟨Z1377,Z5100,Z1377,Z1377⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6123,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3299 127),(R Z6950 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4656 u106 106),Z7644,(R u94 Z713 94)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5292 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2636 113),Z6411,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3578,Z7062,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,Z7201,(R u65 Z70 65)⟩,⟨Z972,Z4836,(R Z7838 u118 118),Z972⟩,⟨Z1978,Z5739,Z1978,Z1978⟩,⟨Z3002,Z6727,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z328 79),Z4122,Z7320,(R u79 Z328 79)⟩,⟨(R Z1180 u88 88),(R Z4989 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2317,Z5978,Z2317,Z2317⟩,⟨Z3198,(R Z6846 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z529 15),Z4448,(R (R Z7537 u88 88) u118 118),(R u15 Z529 15)⟩,⟨Z1401,(R Z5173 u106 106),Z1401,Z1401⟩,⟨(R u49 Z2511 49),Z6174,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3393,(R Z6980 u118 118),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z742 79),(R Z4698 u56 56),Z7674,(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5310 u56 56),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2685 100),Z6482,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3632,(R Z7089 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z139,(R Z3974 u76 76),(R Z7220 u104 104),Z139⟩,⟨Z988,(R Z4876 u106 106),Z988,Z988⟩,⟨(R u38 Z2034 38),Z5826,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z3051 127),Z6748,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z372,Z4188,(R Z7368 u118 118),Z372⟩,⟨Z1277,(R (R Z5038 u76 76) u106 106),Z1277,Z1277⟩,⟨Z2349,Z6030,Z2349,Z2349⟩,⟨(R u63 Z3238 63),(R Z6883 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z618,(R Z4502 u56 56),(R (R Z7564 u88 88) u118 118),Z618⟩,⟨Z1438,Z5209,Z1438,Z1438⟩,⟨(R u113 Z2538 113),(R Z6226 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3463,(R Z7016 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z763 15),(R Z4734 u76 76),Z7747,(R u15 Z763 15)⟩,⟨(R Z1789 u36 36),Z5462,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2743 113),Z6567,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3690,(R Z7111 u104 104),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,Z7148,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4764,(R Z7781 u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,Z5606,Z1911,Z1911⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),(R Z6642 u104 104),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4038 u56 56),Z7261,(R u1 Z200 1)⟩,⟨Z1037,(R Z4910 u76 76),Z1037,Z1037⟩,⟨Z2142,(R Z5854 u56 56),Z2142,Z2142⟩,⟨Z3108,Z6780,Z3108,Z3108⟩⟩,⟨⟨(R u1 Z426 1),Z4250,(R (R Z7472 u104 104) u118 118),(R u1 Z426 1)⟩,⟨Z1341,Z5067,Z1341,Z1341⟩,⟨Z2377,Z6090,Z2377,Z2377⟩,⟨(R u63 Z3268 63),Z6914,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4622 u106 106),(R Z7614 u104 104),(R Z695 u30 30)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5256,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2594,(R Z6363 u88 88),Z2594,Z2594⟩,⟨Z3542,Z7045,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3817,(R Z7172 u118 118),(R u1 Z42 1)⟩,⟨Z950,Z4802,(R Z7815 u118 118),Z950⟩,⟨(R u38 Z1934 38),(R Z5702 u56 56),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2958 113),(R Z6710 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4095 u76 76) u106 106),(R Z7290 u118 118),(R Z268 u22 22)⟩,⟨Z1129,(R Z4954 u76 76),Z1129,Z1129⟩,⟨(R u108 Z2219 108),Z5883,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3140 63),Z6819,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u26 Z476 26),Z4356,(R Z7509 u88 88),(R u26 Z476 26)⟩,⟨Z1388,Z5140,Z1388,Z1388⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6139,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3320,(R (R Z6957 u88 88) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z4663 u56 56) u106 106),Z7649,(R u94 Z717 94)⟩,⟨Z1606,(R Z5296 u106 106),Z1606,Z1606⟩,⟨(R Z2669 u56 56),Z6426,(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3593,Z7069,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R Z7206 u88 88),(R u1 Z91 1)⟩,⟨Z976,Z4843,(R Z7842 u118 118),Z976⟩,⟨Z2001,Z5745,Z2001,Z2001⟩,⟨(R (R Z3015 u90 90) u106 106),Z6731,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z340 79),Z4140,Z7333,(R u79 Z340 79)⟩,⟨Z1190,(R Z5000 u76 76),Z1190,Z1190⟩,⟨Z2327,Z5994,Z2327,Z2327⟩,⟨(R u94 Z3210 94),(R Z6861 u118 118),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4458 u56 56),(R (R Z7544 u88 88) u118 118),(R u79 Z555 79)⟩,⟨(R u26 Z1406 26),(R Z5177 u106 106),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2526 113),Z6186,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3433,Z6997,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z747 79),(R Z4710 u56 56),Z7684,(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5436 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2689 100),Z6535,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3641,(R Z7094 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z158,Z3982,Z7226,Z158⟩,⟨Z999,(R Z4885 u106 106),Z999,Z999⟩,⟨Z2083,Z5833,Z2083,Z2083⟩,⟨(R u127 Z3062 127),Z6754,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z377,Z4206,(R Z7380 u104 104),Z377⟩,⟨(R Z1285 u90 90),(R Z5042 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u38 Z2353 38),Z6038,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3247 63),Z6891,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4512,(R Z7571 u104 104),(R u15 Z633 15)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5216,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2543 49),Z6242,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3489,(R Z7021 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z767 15),(R Z4740 u76 76),(R (R Z7752 u104 104) u118 118),(R u15 Z767 15)⟩,⟨Z1808,(R Z5485 u56 56),Z1808,Z1808⟩,⟨(R (R Z2775 u22 22) u56 56),Z6591,(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩,⟨Z3699,(R Z7116 u118 118),Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3718,Z7131,(R u1 Z6 1)⟩,⟨(R u79 Z792 79),(R Z4749 u76 76),Z7758,(R u79 Z792 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5493 u106 106),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u127 Z2837 127),(R Z6604 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z167 u36 36),Z4005,Z7235,(R Z167 u36 36)⟩,⟨Z1010,Z4892,Z1010,Z1010⟩,⟨Z2108,(R Z5839 u106 106),Z2108,Z2108⟩,⟨(R Z3092 u44 44),(R Z6762 u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z400 u88 88),Z4212,(R Z7395 u118 118),(R Z400 u88 88)⟩,⟨(R u26 Z1292 26),(R (R Z5048 u56 56) u76 76),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2358,Z6054,Z2358,Z2358⟩,⟨(R u127 Z3253 127),Z6897,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4532,(R Z7595 u118 118),(R u79 Z648 79)⟩,⟨(R Z1468 u30 30),Z5236,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2548 49),Z6290,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3500,Z7033,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3764,(R Z7154 u104 104),(R u65 Z30 65)⟩,⟨(R u86 Z903 86),Z4772,(R Z7797 u104 104),(R u86 Z903 86)⟩,⟨(R Z1922 u102 102),Z5639,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2920 49),Z6663,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4052 u76 76),(R Z7270 u118 118),(R u65 Z225 65)⟩,⟨(R u86 Z1051 86),(R Z4919 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2153,(R Z5860 u56 56),Z2153,Z2153⟩,⟨(R u108 Z3113 108),(R Z6802 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u65 Z446 65),Z4324,(R Z7489 u88 88),(R u65 Z446 65)⟩,⟨Z1364,Z5089,Z1364,Z1364⟩,⟨(R (R Z2396 u102 102) u106 106),Z6098,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3292 127),(R Z6925 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4638 u56 56),Z7627,(R u94 Z705 94)⟩,⟨(R u94 Z1542 94),Z5264,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2622 113),(R Z6387 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3563,(R Z7051 u118 118),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R Z7181 u104 104),(R u65 Z63 65)⟩,⟨Z964,(R Z4810 u56 56),(R Z7822 u104 104),Z964⟩,⟨(R u38 Z1939 38),(R Z5729 u56 56),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2977,(R Z6717 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u86 Z285 86),(R Z4106 u76 76),(R Z7308 u88 88),(R u86 Z285 86)⟩,⟨Z1155,(R Z4964 u76 76),Z1155,Z1155⟩,⟨Z2241,Z5954,Z2241,Z2241⟩,⟨(R u127 Z3163 127),(R Z6827 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4366,(R (R Z7524 u88 88) u104 104),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1394,(R Z5145 u56 56),Z1394,Z1394⟩,⟨(R Z2477 u44 44),Z6155,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3328,(R Z6969 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z730 15),Z4678,(R Z7660 u104 104),(R u15 Z730 15)⟩,⟨(R u94 Z1644 94),Z5302,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2678,Z6446,Z2678,Z2678⟩,⟨Z3614,Z7081,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R Z7212 u88 88),(R u65 Z117 65)⟩,⟨Z981,Z4851,Z981,Z981⟩,⟨Z2022,Z5752,Z2022,Z2022⟩,⟨(R u63 Z3025 63),Z6738,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z349,Z4168,Z7354,Z349⟩,⟨(R (R Z1208 u22 22) u56 56),(R (R Z5009 u56 56) u76 76),(R (R Z1208 u22 22) u56 56),(R (R Z1208 u22 22) u56 56)⟩,⟨Z2338,Z6006,Z2338,Z2338⟩,⟨(R u94 Z3222 94),(R Z6868 u104 104),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z579,Z4472,(R (R (R Z7550 u88 88) u104 104) u118 118),Z579⟩,⟨Z1411,Z5183,Z1411,Z1411⟩,⟨(R u113 Z2531 113),Z6202,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3451,Z7005,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z755 79),Z4720,(R Z7739 u118 118),(R u79 Z755 79)⟩,⟨(R u100 Z1754 100),Z5452,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2695,Z6547,Z2695,Z2695⟩,⟨Z3649,Z7101,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,Z7136,(R u1 Z18 1)⟩,⟨Z811,Z4755,(R Z7766 u118 118),Z811⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5506 u56 56),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u127 Z2847 127),Z6619,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z179,Z4020,(R Z7250 u104 104),Z179⟩,⟨(R Z1017 u88 88),Z4899,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2125,(R Z5846 u106 106),Z2125,Z2125⟩,⟨(R Z3097 u44 44),Z6767,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4232,Z7424,(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1302 26),(R (R Z5055 u56 56) u76 76),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u38 Z2362 38),Z6070,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3259 127),(R Z6903 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4540,Z7601,(R u79 Z659 79)⟩,⟨(R u94 Z1478 94),Z5245,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2569 113),Z6311,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3517,Z7037,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z35,Z3774,Z7159,Z35⟩,⟨Z935,Z4778,(R Z7802 u104 104),Z935⟩,⟨(R u38 Z1927 38),Z5648,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2943 113),(R Z6694 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4070 u76 76),(R Z7275 u104 104),(R u65 Z233 65)⟩,⟨(R u86 Z1058 86),(R Z4925 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2159 u44 44),Z5864,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u108 Z3117 108),Z6806,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u65 Z452 65),Z4340,(R (R Z7499 u88 88) u118 118),(R u65 Z452 65)⟩,⟨Z1371,Z5096,Z1371,Z1371⟩,⟨Z2401,(R Z6114 u88 88),Z2401,Z2401⟩,⟨(R u127 Z3296 127),(R Z6946 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z710,Z4648,Z7631,Z710⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5288,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2633 113),(R Z6398 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3572,Z7056,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R Z7188 u88 88),(R u65 Z67 65)⟩,⟨Z969,(R Z4831 u106 106),(R (R Z7830 u104 104) u118 118),Z969⟩,⟨(R u38 Z1943 38),(R (R Z5735 u56 56) u106 106),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u26 Z2984 26),Z6722,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4114 u76 76),(R Z7317 u88 88),(R u15 Z308 15)⟩,⟨(R Z1176 u88 88),(R (R Z4984 u76 76) u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5970,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3175,Z6842,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z518 15),Z4428,(R (R Z7529 u88 88) u118 118),(R u15 Z518 15)⟩,⟨(R u26 Z1398 26),Z5168,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u108 Z2493 108),Z6166,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3357,(R Z6975 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z735 15),Z4692,(R Z7670 u104 104),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5307 u56 56),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2682,Z6462,Z2682,Z2682⟩,⟨Z3618,(R Z7086 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3885,Z7217,(R u65 Z128 65)⟩,⟨Z985,(R Z4856 u56 56),Z985,Z985⟩,⟨(R Z2028 u104 104),Z5823,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3045 127),Z6745,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z365,(R Z4178 u56 56),(R Z7360 u118 118),Z365⟩,⟨Z1254,(R (R Z5033 u56 56) u76 76),Z1254,Z1254⟩,⟨Z2345,(R Z6023 u118 118),Z2345,Z2345⟩,⟨(R u63 Z3234 63),Z6880,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4496,(R Z7561 u88 88),(R Z589 u44 44)⟩,⟨Z1425,Z5189,Z1425,Z1425⟩,⟨(R u113 Z2535 113),Z6218,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3458,Z7013,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z760 15),(R Z4728 u56 56),Z7744,(R u15 Z760 15)⟩,⟨(R Z1786 u36 36),Z5458,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2719 49),(R Z6562 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3684,Z7106,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,Z7144,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4761 u106 106),(R Z7776 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1871,(R Z5601 u106 106),Z1871,Z1871⟩,⟨Z2855,(R Z6631 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R Z188 u76 76),Z4030,(R Z7255 u118 118),(R Z188 u76 76)⟩,⟨(R Z1021 u88 88),Z4903,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2133 u106 106),(R (R Z5850 u56 56) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u108 Z3105 108),Z6776,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4242 u56 56),(R Z7446 u104 104),(R u1 Z414 1)⟩,⟨(R (R u26 Z1309 26) u30 30),Z5061,(R (R u26 Z1309 26) u30 30),(R (R u26 Z1309 26) u30 30)⟩,⟨(R u38 Z2366 38),Z6086,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3264,Z6908,Z3264,Z3264⟩⟩,⟨⟨(R Z692 u30 30),Z4548,Z7609,(R Z692 u30 30)⟩,⟨Z1499,Z5253,Z1499,Z1499⟩,⟨(R u113 Z2576 113),(R Z6350 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3525,Z7041,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,Z7169,(R u1 Z39 1)⟩,⟨Z941,Z4783,Z7812,Z941⟩,⟨(R u38 Z1931 38),(R (R Z5690 u56 56) u106 106),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2953 113),(R Z6703 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z247,(R Z4080 u76 76),Z7287,Z247⟩,⟨(R u94 (R u86 Z1110 86) 94),(R (R Z4934 u56 56) u76 76),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨(R Z2214 u44 44),(R Z5870 u56 56),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3126 63),Z6815,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z472,Z4346,(R Z7504 u88 88),Z472⟩,⟨Z1381,Z5101,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6130,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3300 127),(R (R Z6952 u88 88) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4658 u106 106),(R Z7645 u104 104),(R u94 Z714 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5293 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2645,Z6414,Z2645,Z2645⟩,⟨Z3579,(R Z7066 u118 118),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R Z7202 u88 88),(R u65 Z71 65)⟩,⟨Z973,Z4837,Z7839,Z973⟩,⟨Z1983,(R Z5740 u56 56),Z1983,Z1983⟩,⟨(R Z3012 u106 106),Z6728,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z331 79),Z4124,Z7324,(R u79 Z331 79)⟩,⟨Z1181,(R Z4991 u76 76),Z1181,Z1181⟩,⟨Z2318,Z5982,Z2318,Z2318⟩,⟨(R Z3200 u30 30),Z6847,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z531 15),Z4452,(R Z7538 u88 88),(R u15 Z531 15)⟩,⟨Z1402,(R Z5174 u106 106),Z1402,Z1402⟩,⟨(R u49 Z2515 49),(R Z6178 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3395,Z6993,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z743 79),(R Z4700 u56 56),Z7677,(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5311 u56 56),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2686,(R Z6486 u118 118),Z2686,Z2686⟩,⟨Z3633,(R Z7091 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,(R Z3976 u76 76),Z7223,Z141⟩,⟨Z989,(R Z4880 u56 56),Z989,Z989⟩,⟨Z2039,Z5827,Z2039,Z2039⟩,⟨(R u127 Z3056 127),(R Z6750 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z374,Z4194,(R Z7370 u104 104),Z374⟩,⟨Z1280,(R (R (R Z5039 u56 56) u76 76) u106 106),Z1280,Z1280⟩,⟨(R u38 Z2350 38),Z6031,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3239 63),Z6884,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4503 u56 56),(R Z7565 u88 88),(R u15 Z619 15)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5210,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2540 113),(R Z6227 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3465,(R Z7018 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z764 15),(R Z4736 u76 76),(R Z7748 u104 104),(R u15 Z764 15)⟩,⟨(R u100 Z1796 100),Z5463,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2744 113),Z6571,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3691,Z7112,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,Z7149,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4765 u56 56),(R Z7792 u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1912,Z5628,Z1912,Z1912⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),(R Z6643 u104 104),(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4040 u56 56),Z7264,(R u1 Z201 1)⟩,⟨Z1038,(R (R Z4914 u76 76) u106 106),Z1038,Z1038⟩,⟨Z2143,Z5855,Z2143,Z2143⟩,⟨(R u108 Z3109 108),(R Z6793 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u65 Z434 65),Z4252,(R Z7473 u104 104),(R u65 Z434 65)⟩,⟨Z1343,Z5069,Z1343,Z1343⟩,⟨Z2378,Z6091,Z2378,Z2378⟩,⟨(R u63 Z3270 63),(R Z6915 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4624 u106 106),(R Z7615 u104 104),(R Z696 u30 30)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5257,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u49 Z2597 49),(R Z6366 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3545,(R Z7046 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R Z7174 u88 88),(R u1 Z43 1)⟩,⟨Z951,Z4805,Z7816,Z951⟩,⟨(R u38 Z1935 38),(R Z5705 u56 56),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2961,(R Z6711 u118 118),Z2961,Z2961⟩⟩,⟨⟨Z275,(R (R Z4096 u76 76) u106 106),Z7291,Z275⟩,⟨Z1130,(R Z4955 u76 76),Z1130,Z1130⟩,⟨(R u108 Z2223 108),Z5903,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3151 127),Z6821,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4358 u56 56),(R (R Z7510 u88 88) u118 118),(R u26 Z478 26)⟩,⟨Z1389,(R Z5141 u106 106),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6142 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3321,(R Z6958 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z719,(R (R Z4664 u56 56) u106 106),(R Z7650 u118 118),Z719⟩,⟨(R Z1627 u30 30),(R Z5297 u106 106),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6434,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3594,Z7070,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3876,(R Z7207 u88 88),(R u1 Z92 1)⟩,⟨Z977,Z4845,(R Z7849 u118 118),Z977⟩,⟨Z2002,(R Z5747 u56 56),Z2002,Z2002⟩,⟨(R (R Z3016 u90 90) u106 106),Z6732,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z341 79),Z4144,(R Z7336 u104 104),(R u79 Z341 79)⟩,⟨Z1199,(R Z5004 u76 76),Z1199,Z1199⟩,⟨Z2328,Z5995,Z2328,Z2328⟩,⟨(R u94 Z3213 94),(R Z6863 u104 104),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4460 u56 56),(R Z7545 u88 88),(R u79 Z556 79)⟩,⟨(R u26 Z1407 26),Z5178,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2527 113),Z6194,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3434,Z6998,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z748 79),(R Z4712 u56 56),(R Z7685 u118 118),(R u79 Z748 79)⟩,⟨Z1712,(R Z5440 u56 56),Z1712,Z1712⟩,⟨(R u100 Z2690 100),Z6538,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3642,Z7095,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z162,Z3997,Z7228,Z162⟩,⟨Z1000,(R (R Z4886 u56 56) u106 106),Z1000,Z1000⟩,⟨Z2084,Z5834,Z2084,Z2084⟩,⟨(R u127 Z3063 127),Z6755,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z378,Z4208,(R (R Z7381 u104 104) u118 118),Z378⟩,⟨(R Z1286 u90 90),(R Z5043 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2354,Z6042,Z2354,Z2354⟩,⟨(R u127 Z3248 127),Z6892,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4522,Z7574,(R u15 Z634 15)⟩,⟨(R Z1445 u76 76),Z5218,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2544 49),Z6246,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3491,Z7023,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4744 u76 76) u106 106),(R Z7753 u104 104),(R u15 Z768 15)⟩,⟨Z1817,(R Z5488 u106 106),Z1817,Z1817⟩,⟨Z2806,(R Z6595 u118 118),Z2806,Z2806⟩,⟨Z3703,Z7117,Z3703,Z3703⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36991 ok36991)

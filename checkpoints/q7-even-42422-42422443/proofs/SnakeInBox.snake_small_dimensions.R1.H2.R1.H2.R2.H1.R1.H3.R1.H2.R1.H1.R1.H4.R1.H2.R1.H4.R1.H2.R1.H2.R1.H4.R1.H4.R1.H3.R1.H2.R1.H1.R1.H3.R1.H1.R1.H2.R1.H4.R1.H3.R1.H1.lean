import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s33207 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490065) (lf 120956211920916) (lf 155653)) (node (lf 188431) (lf 107214866546746) (lf 188431) (lf 188431)) (node (lf 68723570745373) (lf 837765192095268910) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443547813) (lf 14966882372) (lf 16443547813) (lf 16443547813))) (node (node (lf 40133852274697) (lf 3375433) (lf 9002920925262728740900) (lf 40133852274697)) (node (lf 127005875314855) (lf 92362466721816) (lf 127005875314855) (lf 127005875314855)) (node (lf 1053962173398212802) (lf 119853210615880) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16913350884) (lf 1004423675799896124) (lf 16913350884) (lf 16913350884))) (node (node (lf 11745222791) (lf 3441021) (lf 127556503011396) (lf 11745222791)) (node (lf 96218744414351) (lf 927827290380140572) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510330785941) (lf 1004393985764278284) (lf 121510330785941) (lf 121510330785941)) (node (lf 1117027414004498644) (lf 6272559592575707807752) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 31337759285257) (lf 92369916067880) (lf 8560199086184591867974) (lf 31337759285257)) (node (lf 1515577) (lf 1080956277062434856) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 11006631972) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245789) (lf 7231862344203410636812) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1597579) (lf 3359007) (lf 8117459186528457113620) (lf 1597579)) (node (lf 1826959) (lf 116554675683363) (lf 1826959) (lf 1826959)) (node (lf 1597507) (lf 102259413696564) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 16375513183) (lf 16577781927) (lf 16577781927))) (node (node (lf 1006739467) (lf 3342675) (lf 7305739406784581795878) (lf 1006739467)) (node (lf 57727112241161) (lf 6442811416) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893197967) (lf 127556167467103) (lf 13893197967) (lf 13893197967)) (node (lf 1974385) (lf 1044957722250641476) (lf 1974385) (lf 1974385))) (node (node (lf 720655664502898824) (lf 783715955024183312) (lf 6936804531906789441586) (lf 720655664502898824)) (node (lf 102816619585683) (lf 8855274910680699322396) (lf 102816619585683) (lf 102816619585683)) (node (lf 12618104422856248573974) (lf 909832137485139980) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577650871) (lf 8117306057544056471560) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550643867) (lf 107214597963820) (lf 12550643867) (lf 12550643867)) (node (lf 8120639529) (lf 95661001654316) (lf 8120639529) (lf 8120639529)) (node (lf 778331) (lf 1004413778584485924) (lf 778331) (lf 778331)) (node (lf 1056863) (lf 108861046964236) (lf 1056863) (lf 1056863)))) (node (node (node (lf 10000343173) (lf 3391789) (lf 107763145932836) (lf 10000343173)) (node (lf 319523) (lf 79171279847440) (lf 319523) (lf 319523)) (node (lf 1026937276495052932) (lf 116554675683380) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751488355205487591464) (lf 1004423675128807474) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 7453250302387237781643) (lf 3539297) (lf 108863060230186) (lf 7453250302387237781643)) (node (lf 828755251310133384) (lf 1080963973643681816) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 102158438002440724053245970) (lf 860285394489851912) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7718199347) (lf 1099000917913403462) (lf 7718199347) (lf 7718199347))) (node (node (lf 1220629) (lf 13086654488) (lf 7748515317645549535288) (lf 1220629)) (node (lf 64324987412501) (lf 963862685005742120) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398278219) (lf 765693306889125908) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283625) (lf 101164197019656) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51131384569869) (lf 107214061076526) (lf 51131384569869) (lf 51131384569869)) (node (lf 11585104750433446215706) (lf 100060390408236) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 106994141370981130044981282) (lf 1004406082137194534) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023647) (lf 7453331359479384997900) (lf 2023647) (lf 2023647)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 9002839860469435924516) (lf 10134560903)) (node (lf 1026913085091496068) (lf 79169669398544) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1035945575395639430) (lf 1116992771199664182) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7181262891) (lf 1004413779926663224) (lf 7181262891) (lf 7181262891))) (node (node (lf 85771370446980) (lf 3506545) (lf 108863999754296) (lf 85771370446980)) (node (lf 1053944579064422562) (lf 756690502795198492) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132995625029) (lf 945860934235734024) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676557187077582389332) (lf 1044957723861254236) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 116558232961156) (lf 107212853051420) (lf 9002893916859104002108) (lf 116558232961156)) (node (lf 11437512781245968695318) (lf 1080956277062271016) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 9224371956382669815962) (lf 1004411578487455764) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599019) (lf 9002839845076273135624) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914386137229) (lf 117660831105076) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548349) (lf 136347495497772) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 1004411579963850794) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018097) (lf 7231862348601457147924) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277077) (lf 6936777493816350752788) (lf 77978150488493595035746308)) (node (lf 1319063) (lf 1080966176089964602) (lf 1319063) (lf 1319063)) (node (lf 138551150198940) (lf 7822239238048180518958) (lf 138551150198940) (lf 138551150198940)) (node (lf 7986815079) (lf 13557555274) (lf 7986815079) (lf 7986815079))) (node (node (lf 79791760605864921497911300) (lf 3260747) (lf 9003001990056021557284) (lf 79791760605864921497911300)) (node (lf 127005875298439) (lf 92365419511832) (lf 127005875298439) (lf 127005875298439)) (node (lf 8634058124478159274122) (lf 1135043453861691464) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 891820491177246788) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 3383707) (lf 127556637229126) (lf 1187857)) (node (lf 855780147877691534) (lf 1116978477548273692) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443482325) (lf 9396019212) (lf 16443482325) (lf 16443482325)) (node (lf 8121147479) (lf 6936642379230459625480) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330428900450345582600) (lf 963877533915988008) (lf 8560280157574954451026) (lf 10330428900450345582600)) (node (lf 66524279136309) (lf 927833888658145320) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103053766869) (lf 828752497765449764) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249050869) (lf 8117306059743079727116) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 1089541) (lf 3178789) (lf 8560280123490093989908) (lf 1089541)) (node (lf 2214830097) (lf 1135024766928781398) (lf 2214830097) (lf 2214830097)) (node (lf 680003) (lf 1116994970222805044) (lf 680003) (lf 680003)) (node (lf 66527500755017) (lf 860290894866645042) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5033287691) (lf 3539287) (lf 8560172046994641551398) (lf 5033287691)) (node (lf 57728185999369) (lf 100059182432280) (lf 57728185999369) (lf 57728185999369)) (node (lf 16174932113) (lf 1004379691844468744) (lf 16174932113) (lf 16174932113)) (node (lf 202318730371182) (lf 909835982755938374) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 3422724115) (lf 107212047974416) (lf 9002857882564526833714) (lf 3422724115)) (node (lf 1089971177395601554) (lf 85768350007324) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16577650887) (lf 990896930777956364) (lf 16577650887) (lf 16577650887)) (node (lf 66528306077753) (lf 6789149491433807593480) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627467) (lf 13086818348) (lf 12550627467) (lf 12550627467)) (node (lf 136901614297257) (lf 95663954444332) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827031) (lf 990882084351082532) (lf 1827031) (lf 1827031)) (node (lf 909407) (lf 127552744914956) (lf 909407) (lf 909407)))) (node (node (node (lf 11074117765) (lf 3359023) (lf 120957285662756) (lf 11074117765)) (node (lf 1368227) (lf 702640710196887568) (lf 1368227) (lf 1368227)) (node (lf 56630687899719) (lf 117654187327540) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835915945) (lf 1098983324385181746) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1946263563) (lf 3309923) (lf 8117414162626811232298) (lf 1946263563)) (node (lf 1044936279962468488) (lf 6443040792) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605092925651) (lf 1004403881100640264) (lf 133605092925651) (lf 133605092925651)) (node (lf 16443662515) (lf 1044946171204460618) (lf 16443662515) (lf 16443662515))) (node (node (lf 46731190542357) (lf 13086818328) (lf 7748524324844804292664) (lf 46731190542357)) (node (lf 31339638464533) (lf 1134999473395957800) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733439179) (lf 860285395295158292) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905641238713) (lf 115457848393736) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 86322065875085) (lf 981880387217866798) (lf 86322065875085) (lf 86322065875085)) (node (lf 103916399583387) (lf 1116992771199516716) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876163) (lf 1004413778718703654) (lf 1876163) (lf 1876163)) (node (lf 9445859000902036996286) (lf 7305793435686459179020) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 8560136017098110894116) (lf 13355835527)) (node (lf 30239321546759) (lf 1134986279256424464) (lf 30239321546759) (lf 30239321546759)) (node (lf 57729259986953) (lf 9150666024534118629430) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925291) (lf 1004423675531460664) (lf 1925291) (lf 1925291))) (node (node (lf 3154255887) (lf 3309941) (lf 127555697705016) (lf 3154255887)) (node (lf 33538124898341) (lf 7822176177757792567324) (lf 33538124898341) (lf 33538124898341)) (node (lf 46734814781461) (lf 1004423672310235144) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676543674628493180980) (lf 5460866824533992112136) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1677910023) (lf 837759151358033948) (lf 9002920938456868274236) (lf 1677910023)) (node (lf 101717107957911) (lf 819747495990444072) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057755) (lf 945860935041040404) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315707) (lf 8560136001704948105224) (lf 16846315707) (lf 16846315707))) (node (node (lf 6936696433977169445004) (lf 131954482479156) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8389107771) (lf 981901273039798316) (lf 8389107771) (lf 8389107771)) (node (lf 7047258149) (lf 1044940128319766570) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 8117306064141126238228) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3424537) (lf 9002812830075578630164) (lf 1335429)) (node (lf 1269911) (lf 117658683621448) (lf 1269911) (lf 1269911)) (node (lf 1564859) (lf 837769590141796404) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 14093639762) (lf 6912794663) (lf 6912794663))) (node (node (lf 92918464454789) (lf 3408207) (lf 103365233573926) (lf 92918464454789)) (node (lf 8486322021408760414342) (lf 3490021400) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6241689613) (lf 9150548947436481200212) (lf 6241689613) (lf 6241689613)) (node (lf 16175194319) (lf 1004413780731969604) (lf 16175194319) (lf 16175194319))) (node (node (lf 1224996691971768328) (lf 13086654499) (lf 127556905664586) (lf 1224996691971768328)) (node (lf 1466419) (lf 85766739230748) (lf 1466419) (lf 1466419)) (node (lf 16443416725) (lf 1004403881369075724) (lf 16443416725) (lf 16443416725)) (node (lf 16712130803) (lf 9002677715489687502856) (lf 16712130803) (lf 16712130803))) (node (node (lf 6107144219) (lf 1080971124227833896) (lf 6107144219) (lf 6107144219)) (node (lf 31339772715033) (lf 963862685677174824) (lf 31339772715033) (lf 31339772715033)) (node (lf 138553297944788) (lf 882810541331480612) (lf 138553297944788) (lf 138553297944788)) (node (lf 16980549853) (lf 93467883945996) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 4630585349) (lf 3326245) (lf 6936723459416915230756) (lf 4630585349)) (node (lf 270361) (lf 131954482479200) (lf 270361) (lf 270361)) (node (lf 1728707) (lf 119852807815220) (lf 1728707) (lf 1728707)) (node (lf 66528037642313) (lf 1004410480989077554) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403029131) (lf 3539291) (lf 9002920926362240368678) (lf 10403029131)) (node (lf 128104447402149) (lf 6442876952) (lf 128104447402149) (lf 128104447402149)) (node (lf 16107815056) (lf 860277697908342792) (lf 16107815056) (lf 16107815056)) (node (lf 1974511) (lf 1004418178912763974) (lf 1974511) (lf 1974511))) (node (node (lf 10403094675) (lf 107212048171024) (lf 9003001997752602951730) (lf 10403094675)) (node (lf 31339638579237) (lf 9150666010240467468316) (lf 31339638579237) (lf 31339638579237)) (node (lf 16711868629) (lf 1098983321835044876) (lf 16711868629) (lf 16711868629)) (node (lf 13872528070710259417144) (lf 6567806576947399835656) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1286173) (lf 119857706909740) (lf 1286173) (lf 1286173)) (node (lf 136351858475176) (lf 4832264236) (lf 136351858475176) (lf 136351858475176)) (node (lf 12987084341976450695200) (lf 1044957720103157796) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105583) (lf 6936804511016068513804) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13221798021) (lf 3162419) (lf 6936777502612443775012) (lf 13221798021)) (node (lf 29140078370853) (lf 9297861653864642740240) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217785703672605851654) (lf 131948912312372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803241) (lf 882810542673657912) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3020136461) (lf 3260777) (lf 101167015591986) (lf 3020136461)) (node (lf 32438613270539) (lf 981901273039798296) (lf 32438613270539) (lf 32438613270539)) (node (lf 120410953375891) (lf 882780300131205128) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315699) (lf 990907373118521426) (lf 16846315699) (lf 16846315699))) (node (node (lf 83418980840614172431630340) (lf 10939531288) (lf 8117477220718175928376) (lf 83418980840614172431630340)) (node (lf 64325524299813) (lf 819747494782468136) (lf 64325524299813) (lf 64325524299813)) (node (lf 138003407855819) (lf 1004403881905946644) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249018041) (lf 8117369107938839773192) (lf 17249018041) (lf 17249018041))) (node (node (lf 121506572230797) (lf 1135002774548742190) (lf 121506572230797) (lf 121506572230797)) (node (lf 138001260109995) (lf 954865381221548076) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892547) (lf 1044957720237375526) (lf 1892547) (lf 1892547)) (node (lf 8658034801) (lf 8117477196528920117260) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1122313) (lf 3178821) (lf 8117450188125295378468) (lf 1122313)) (node (lf 56628540203047) (lf 1116971880478572560) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107553867) (lf 954876376337989704) (lf 6107553867) (lf 6107553867)) (node (lf 16846250155) (lf 1099000916973879352) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301723143) (lf 3449251) (lf 111063291478076) (lf 5301723143)) (node (lf 1351112876580225060) (lf 8855193845887406506012) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 64327672045589) (lf 1098983321566609416) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664576213) (lf 6936606350433440595976) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282159251) (lf 92361929850915) (lf 7748524331441874059332) (lf 12282159251)) (node (lf 100617327796375) (lf 9150404808059149271080) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369947) (lf 1044940126843371540) (lf 8389369947) (lf 8389369947)) (node (lf 9298289549712696230074) (lf 8117513223126915891208) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8117414155484147122316) (lf 878304194132918326) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723570860061) (lf 117654187327532) (lf 68723570860061) (lf 68723570860061)) (node (lf 1908965) (lf 12819251250) (lf 1908965) (lf 1908965)) (node (lf 3482023) (lf 93468420816916) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335431) (lf 3391773) (lf 9002857866071852417044) (lf 1335431)) (node (lf 1237135) (lf 131954482479176) (lf 1237135) (lf 1237135)) (node (lf 175930450870328) (lf 100062001020980) (lf 175930450870328) (lf 175930450870328)) (node (lf 15638257831) (lf 14967079004) (lf 15638257831) (lf 15638257831))) (node (node (lf 92368171745412) (lf 3162451) (lf 127554489745446) (lf 92368171745412)) (node (lf 22542605918217) (lf 113254932512792) (lf 22542605918217) (lf 22542605918217)) (node (lf 12322920488879339945998) (lf 1135024762163822678) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040911055) (lf 990899676537126980) (lf 16040911055) (lf 16040911055))) (node (node (lf 88520417976457) (lf 878287698908119056) (lf 134154512400466) (lf 88520417976457)) (node (lf 92484965266054652776169490) (lf 1116978477548339228) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 134704470204565) (lf 1004410478438940684) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880279) (lf 6789140484234552836104) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107127819) (lf 107214061027372) (lf 6107127819) (lf 6107127819)) (node (lf 8120639541) (lf 1134999473396383784) (lf 8120639541) (lf 8120639541)) (node (lf 1135028616763703452) (lf 891802892548751396) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445872513900345000124) (lf 97865930522636) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2483200005) (lf 3162411) (lf 8117333094534983532580) (lf 2483200005)) (node (lf 794657) (lf 1135039060579942512) (lf 794657) (lf 794657)) (node (lf 97926681115941660810297348) (lf 138546787188788) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751488355205487820872) (lf 945860937054306354) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13624270987) (lf 3440993) (lf 97867943788586) (lf 13624270987)) (node (lf 101716168319113) (lf 837769590141796376) (lf 101716168319113) (lf 101716168319113)) (node (lf 63228026216531) (lf 860280996443275272) (lf 63228026216531) (lf 63228026216531)) (node (lf 2105585) (lf 1044943978019749958) (lf 2105585) (lf 2105585))) (node (node (lf 14161207443) (lf 107213658325016) (lf 8560136028093227171896) (lf 14161207443)) (node (lf 33538661834773) (lf 837761893560320040) (lf 33538661834773) (lf 33538661834773)) (node (lf 16644751572) (lf 1004392886789505044) (lf 16644751572) (lf 16644751572)) (node (lf 136905775554745) (lf 7305676339897124077576) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 33537319477269) (lf 136350381572140) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064487979) (lf 131948911951916) (lf 33539064487979) (lf 33539064487979)) (node (lf 942183) (lf 12819152934) (lf 942183) (lf 942183)) (node (lf 2056431) (lf 8117396131735627300876) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2617319431) (lf 3522871) (lf 8560090981101837107236) (lf 2617319431)) (node (lf 88255274414894044026257412) (lf 756683908678221840) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 118211393151111) (lf 1135043453861691444) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117020816129425576) (lf 891813887665029176) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 702640716170477700) (lf 3375473) (lf 127555295051826) (lf 702640716170477700)) (node (lf 90068884532266470469812234) (lf 117654187327512) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929188018558074372242) (lf 1004411577682149384) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867093) (lf 1098993770618060882) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 117108525670533) (lf 136352529055768) (lf 7305793462074738245692) (lf 117108525670533)) (node (lf 31339772796967) (lf 954855485616848936) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675210) (lf 882786897200971796) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615675) (lf 7305739390291907379208) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506840682645) (lf 13086818356) (lf 121506840682645) (lf 121506840682645)) (node (lf 9224227824150620029098) (lf 116553870278700) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925283) (lf 860285396771553322) (lf 1925283) (lf 1925283)) (node (lf 1056881) (lf 90169885884436) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13745036271621) (lf 3342661) (lf 7748524313849688014884) (lf 13745036271621)) (node (lf 100617059377319) (lf 756690501989793816) (lf 100617059377319) (lf 100617059377319)) (node (lf 6107521035) (lf 1080980466318344264) (lf 6107521035) (lf 6107521035)) (node (lf 138554573144292) (lf 891816086688284732) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 11745239183) (lf 3219847) (lf 108864805060676) (lf 11745239183)) (node (lf 25841409253391) (lf 85765396987932) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443416787) (lf 1004384090159480844) (lf 16443416787) (lf 16443416787)) (node (lf 139104664461525) (lf 8559919828922833928200) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14429905047) (lf 878297596123529256) (lf 8560235113882099269700) (lf 14429905047)) (node (lf 9076653869361651925158) (lf 927833887450136616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057749) (lf 1099000914557960212) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658288700) (lf 8559955859918876213260) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270351) (lf 107214598307894) (lf 270351) (lf 270351)) (node (lf 4094009373) (lf 136347495694380) (lf 4094009373) (lf 4094009373)) (node (lf 2007269) (lf 12819333180) (lf 2007269) (lf 2007269)) (node (lf 3326217) (lf 107762072190996) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 286725) (lf 3522833) (lf 127553281785876) (lf 286725)) (node (lf 778255) (lf 981886984287633466) (lf 778255) (lf 778255)) (node (lf 139100906021021) (lf 954858784151732270) (lf 139100906021021) (lf 139100906021021)) (node (lf 15369543845) (lf 13289119814) (lf 15369543845) (lf 15369543845))) (node (node (lf 40134926016521) (lf 3424585) (lf 8117513238520078680100) (lf 40134926016521)) (node (lf 127004935774343) (lf 819747494782369816) (lf 127004935774343) (lf 127004935774343)) (node (lf 981897982089117834) (lf 131948912312392) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16913400036) (lf 1044940129527726140) (lf 16913400036) (lf 16913400036))) (node (node (lf 13892706439) (lf 3506557) (lf 134153572876356) (lf 13892706439)) (node (lf 131403384971431) (lf 954848888547016732) (lf 131403384971431) (lf 131403384971431)) (node (lf 117112149942421) (lf 860280996711710732) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135041812513980628) (lf 81372987424776) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10330428900450345598996) (lf 107213658587176) (lf 8117513257211776352326) (lf 10330428900450345598996)) (node (lf 3825655861) (lf 1116985074618269736) (lf 3825655861) (lf 3825655861)) (node (lf 8389369941) (lf 860285396368900132) (lf 8389369941) (lf 8389369941)) (node (lf 139105067245757) (lf 7305649320498383061004) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1335443) (lf 3440927) (lf 9002902902068126203924) (lf 1335443)) (node (lf 8191210140627507527822) (lf 116559172075604) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 565315) (lf 954865381221548084) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 16376389748) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885787659) (lf 3359063) (lf 8560118003799113007142) (lf 2885787659)) (node (lf 31338833158153) (lf 131948911886360) (lf 31338833158153) (lf 31338833158153)) (node (lf 16040714439) (lf 134153237332063) (lf 16040714439) (lf 16040714439)) (node (lf 1657395039200723048) (lf 1098986074036666436) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1204243) (lf 89619861766160) (lf 9002839868166017318962) (lf 1204243)) (node (lf 133603213631667) (lf 9150422815860589019164) (lf 133603213631667) (lf 133603213631667)) (node (lf 14430134471) (lf 909804096918732812) (lf 14430134471) (lf 14430134471)) (node (lf 9150697582724241866934) (lf 9002749773083725561864) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698127515) (lf 102265520603180) (lf 14698127515) (lf 14698127515)) (node (lf 8120639513) (lf 837765192095219756) (lf 8120639513) (lf 8120639513)) (node (lf 778327) (lf 945846088077295652) (lf 778327) (lf 778327)) (node (lf 1007735) (lf 111060070252556) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11074084997) (lf 3440941) (lf 108862657576996) (lf 11074084997)) (node (lf 352291) (lf 1116971880478343184) (lf 352291) (lf 352291)) (node (lf 1026937276495052932) (lf 1080980466318344244) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751488355205353373736) (lf 1044940128856637490) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1155085) (lf 3162467) (lf 120957688315946) (lf 1155085)) (node (lf 1044936279962468516) (lf 1116992771199516696) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 102158438020455122562727954) (lf 1004400582565707784) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577896691) (lf 945866978798223434) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944596496403) (lf 107214597963800) (lf 8117450199120411656248) (lf 15944596496403)) (node (lf 33538930286629) (lf 981877083783659560) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133398278171) (lf 12819005460) (lf 51133398278171) (lf 51133398278171)) (node (lf 17249018101) (lf 103363220307976) (lf 17249018101) (lf 17249018101))) (node (node (lf 85835946946058649289785356) (lf 878301994572759086) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 103916399648939) (lf 954863182198259756) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892581) (lf 882796792805621798) (lf 1892581) (lf 1892581)) (node (lf 2023615) (lf 8117414146134136815628) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11208302727) (lf 3375425) (lf 7231970443788607258660) (lf 11208302727)) (node (lf 125355399856260) (lf 954842291477250064) (lf 125355399856260) (lf 125355399856260)) (node (lf 8486466157489704943750) (lf 1135007169977581622) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958123) (lf 945860937456959544) (lf 1958123) (lf 1958123))) (node (node (lf 85771571798148) (lf 3539313) (lf 111063023042616) (lf 85771571798148)) (node (lf 1053937981793255562) (lf 6715371533333206204444) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327672045651) (lf 1004418174752014344) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676557187077582389300) (lf 1098999268176199772) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 954848892909928580) (lf 783715955829489692) (lf 8117459208518689669180) (lf 954848892909928580)) (node (lf 11437512781245968597014) (lf 1116985074618105896) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1810525) (lf 909832138022010900) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 7231970428395444469768) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572181645) (lf 119859854393396) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094124085) (lf 138546787188780) (lf 4094124085) (lf 4094124085)) (node (lf 1876069) (lf 909832139498405930) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 7305649324896429572116) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1106053) (lf 3293461) (lf 7231925398996240449556) (lf 1106053)) (node (lf 1319055) (lf 1080971125435793466) (lf 1319055) (lf 1319055)) (node (lf 138551150198940) (lf 7822257252446690033710) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047274567) (lf 13556768842) (lf 7047274567) (lf 7047274567))) (node (node (lf 79791760605869319544422404) (lf 3342667) (lf 9003056033251550101540) (lf 79791760605869319544422404)) (node (lf 6715398561535624495238) (lf 1080956277062172696) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6241738821) (lf 954876377143345230) (lf 6241738821) (lf 6241738821)) (node (lf 7449731119) (lf 891820484734795844) (lf 7449731119) (lf 7449731119))) (node (node (lf 1224988445433233416) (lf 3441023) (lf 134153707094086) (lf 1224988445433233416)) (node (lf 1071961176664260774) (lf 1134992876326191132) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14832803989) (lf 14966423564) (lf 14832803989) (lf 14832803989)) (node (lf 8121147447) (lf 7305577260705321746440) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 981877088682983464) (lf 9003002015344788996178) (lf 1269787)) (node (lf 3825655849) (lf 954855486422417448) (lf 3825655849) (lf 3825655849)) (node (lf 121510733455517) (lf 1004403882979688484) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224719069) (lf 8560027917512914272268) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 872488965) (lf 3195173) (lf 9003001981259928535060) (lf 872488965)) (node (lf 270365) (lf 119859854442586) (lf 270365) (lf 270365)) (node (lf 1614019) (lf 1135009369000722484) (lf 1614019) (lf 1614019)) (node (lf 66527500754985) (lf 1004406082942500914) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5033385995) (lf 3359067) (lf 9002893904764476096550) (lf 5033385995)) (node (lf 10920940896786378424328) (lf 4832264216) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1966286) (lf 860268901815189512) (lf 1966286) (lf 1966286)) (node (lf 1657395039200723048) (lf 1004413780866187334) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5570207763) (lf 954870333050617872) (lf 9002893911361545863218) (lf 5570207763)) (node (lf 1089973376418857106) (lf 1134992876326420508) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14430036119) (lf 1004423672578670604) (lf 14430036119) (lf 14430036119)) (node (lf 113643749955258445950943288) (lf 6936723444023752441864) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14698111115) (lf 113260637044780) (lf 14698111115) (lf 14698111115)) (node (lf 12416630952) (lf 1135002771930857516) (lf 12416630952) (lf 12416630952)) (node (lf 1827023) (lf 1004423674189283364) (lf 1827023) (lf 1827023)) (node (lf 14093889000144529899614) (lf 134149814779916) (lf 14093889000144529899614) (lf 14093889000144529899614)))) (node (node (node (lf 13221601413) (lf 3408175) (lf 127554355527716) (lf 13221601413)) (node (lf 1400995) (lf 702640711539064848) (lf 1400995) (lf 1400995)) (node (lf 56630687883271) (lf 119853210615860) (lf 56630687883271) (lf 56630687883271)) (node (lf 136905372803301) (lf 1099000916571226162) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 24740957921293) (lf 3342691) (lf 7305793452179133595690) (lf 24740957921293)) (node (lf 1044936279962452104) (lf 136347495497752) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 118211795902611) (lf 860290892048072712) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880275) (lf 1044957722653294666) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801155093) (lf 117658683621400) (lf 8117459206319666413624) (lf 46732801155093)) (node (lf 64325255864357) (lf 783718697629237288) (lf 64325255864357) (lf 64325255864357)) (node (lf 138003542139091) (lf 801722103908155412) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712114361) (lf 120955406614536) (lf 16712114361) (lf 16712114361))) (node (node (lf 103914386186389) (lf 981891932828155950) (lf 103914386186389) (lf 103914386186389)) (node (lf 138001394393259) (lf 1135007169977434156) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876131) (lf 1004418176765280294) (lf 1876131) (lf 1876131)) (node (lf 8658067577) (lf 8560172032700990390284) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208417415) (lf 3506497) (lf 9002857874867945439268) (lf 11208417415)) (node (lf 56628540153895) (lf 79169669464080) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729259970569) (lf 102261024423994) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 1044940129259290680) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301739535) (lf 3342709) (lf 134152767569976) (lf 5301739535)) (node (lf 24741897609229) (lf 7895963154052764991516) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327135158293) (lf 1044940126038065160) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676557187076642734132) (lf 6051162634893771505672) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 3691192343) (lf 107212853477404) (lf 8560280145480326545468) (lf 3691192343)) (node (lf 135802102669491) (lf 7822239234749645635624) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555816989) (lf 1004418175557320724) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250203) (lf 7453376393276635529224) (lf 16846250203) (lf 16846250203))) (node (node (lf 8117288054694580748428) (lf 136350381572148) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 33539064504365) (lf 116554675683372) (lf 33539064504365) (lf 33539064504365)) (node (lf 7852564549) (lf 1044928579018416170) (lf 7852564549) (lf 7852564549)) (node (lf 3285391) (lf 8560027921910960783380) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3473689) (lf 6936804515414115024916) (lf 1597573)) (node (lf 1269903) (lf 117660831105096) (lf 1269903) (lf 1269903)) (node (lf 1564855) (lf 100060390408244) (lf 1564855) (lf 1564855)) (node (lf 16040927463) (lf 14966997074) (lf 16040927463) (lf 16040927463))) (node (node (lf 756683911430455428) (lf 3440975) (lf 107763280150566) (lf 756683911430455428)) (node (lf 8486322024707295297670) (lf 100059182366744) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 182525104832524) (lf 981901273442500692) (lf 182525104832524) (lf 182525104832524)) (node (lf 16175194287) (lf 945863686705791044) (lf 16175194287) (lf 16175194287))) (node (node (lf 79724190736521) (lf 13086818339) (lf 134153975529546) (lf 79724190736521)) (node (lf 32439284441139) (lf 954848888547082268) (lf 32439284441139) (lf 32439284441139)) (node (lf 134705007206597) (lf 860290892316508172) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130791) (lf 6272631650169745866760) (lf 16712130791) (lf 16712130791))) (node (node (lf 3959644179) (lf 1116985074618228776) (lf 3959644179) (lf 3959644179)) (node (lf 66524279136281) (lf 981877084186689576) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510666338460) (lf 882795693293994020) (lf 121510666338460) (lf 121510666338460)) (node (lf 16980549821) (lf 7231889365801174908940) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1409392645) (lf 3162407) (lf 8117315080136474017828) (lf 1409392645)) (node (lf 6509830169) (lf 136352529055840) (lf 6509830169) (lf 6509830169)) (node (lf 1613893) (lf 6443040820) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 891817741525762098) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476770955) (lf 3318163) (lf 8560235097389424853030) (lf 11476770955)) (node (lf 101716168335497) (lf 131948911951896) (lf 101716168335497) (lf 101716168335497)) (node (lf 16107815056) (lf 738665112055087112) (lf 16107815056) (lf 16107815056)) (node (lf 16175194345) (lf 990900782491205702) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013707411) (lf 1116982327450206224) (lf 9003056040948131495986) (lf 12013707411)) (node (lf 31339638579221) (lf 783718697226567720) (lf 31339638579221) (lf 31339638579221)) (node (lf 16644751572) (lf 1099000914021089292) (lf 16644751572) (lf 16644751572)) (node (lf 13872528070710125199416) (lf 6789167505832317108232) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 15944730714125) (lf 10939531308) (lf 15944730714125) (lf 15944730714125)) (node (lf 136351858475176) (lf 116553870114860) (lf 136351858475176) (lf 136351858475176)) (node (lf 1585337444088922144) (lf 1098983323445657636) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105567) (lf 7231952416195958210572) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1105927) (lf 3309875) (lf 7231925407792333471780) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 756683905188560912) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821732469624815622) (lf 136347495694388) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117024664621465828) (lf 882806688410271800) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 80999653353768227677749252) (lf 3309929) (lf 103366038880306) (lf 80999653353768227677749252)) (node (lf 58827831877675) (lf 116554675683352) (lf 58827831877675) (lf 58827831877675)) (node (lf 133605092909203) (lf 1004410478170505224) (lf 133605092909203) (lf 133605092909203)) (node (lf 16309182643) (lf 1044950575089516626) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980840616371454885892) (lf 13087014936) (lf 8117513249515194957880) (lf 83418980840616371454885892)) (node (lf 64325524299797) (lf 837761893560385576) (lf 64325524299797) (lf 64325524299797)) (node (lf 120410684874907) (lf 860290892853379092) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712016057) (lf 9002812823478508863496) (lf 16712016057) (lf 16712016057))) (node (node (lf 121508719730843) (lf 107214597963828) (lf 121508719730843) (lf 121508719730843)) (node (lf 138001260109979) (lf 102261024309292) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892515) (lf 1099000915765919782) (lf 1892515) (lf 1892515)) (node (lf 8658034785) (lf 8560280119092047478796) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13745036271623) (lf 3195205) (lf 8560172045895129923620) (lf 13745036271623)) (node (lf 88859811120685952419553314) (lf 79171280240656) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7181295691) (lf 963886874261880904) (lf 7181295691) (lf 7181295691)) (node (lf 15772246187) (lf 882810542942093372) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301985295) (lf 3506553) (lf 120958896275516) (lf 5301985295)) (node (lf 1351112876580225036) (lf 9150341751067296202780) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 64327135043605) (lf 1099000913752653832) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028069) (lf 7231754255613330292744) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429642899) (lf 92369915838504) (lf 8560181070686570725444) (lf 14429642899)) (node (lf 135801968418983) (lf 837761894499958824) (lf 135801968418983) (lf 135801968418983)) (node (lf 6241869853) (lf 1044916484390510612) (lf 6241869853) (lf 6241869853)) (node (lf 2072701) (lf 8560235080896750436360) (lf 2072701) (lf 2072701))) (node (node (lf 8117414157133615890572) (lf 107214598111286) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4094074925) (lf 1135024762163740716) (lf 4094074925) (lf 4094074925)) (node (lf 16443580645) (lf 14966734898) (lf 16443580645) (lf 16443580645)) (node (lf 3178761) (lf 97866467393556) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597575) (lf 3440925) (lf 7748515297854340235284) (lf 1597575)) (node (lf 1564823) (lf 136350381572168) (lf 1564823) (lf 1564823)) (node (lf 1441222253529727008) (lf 1080963973643681844) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 16040911047) (lf 15570821224) (lf 16040911047) (lf 16040911047))) (node (node (lf 92368641532038) (lf 3195219) (lf 134151559610406) (lf 92368641532038)) (node (lf 57727112241189) (lf 116553870049304) (lf 57727112241189) (lf 57727112241189)) (node (lf 12322920488879339913230) (lf 1117024657037197408) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040911023) (lf 1004423676336767044) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731940489) (lf 756694357259911184) (lf 127558113624156) (lf 9731940489)) (node (lf 92487031319406406334308386) (lf 1134992876326256668) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9003002017000365523092) (lf 891817738975625228) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880247) (lf 6936714436824497684488) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107389979) (lf 10939170860) (lf 6107389979) (lf 6107389979)) (node (lf 31339638497305) (lf 9150666016837537234984) (lf 31339638497305) (lf 31339638497305)) (node (lf 138553297895580) (lf 1004411579561197604) (lf 138553297895580) (lf 138553297895580)) (node (lf 1056891) (lf 101164465455116) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4630683653) (lf 3309867) (lf 97867541135396) (lf 4630683653)) (node (lf 10805813393) (lf 1135043458626453624) (lf 10805813393) (lf 10805813393)) (node (lf 125358554259650) (lf 113256140750900) (lf 125358554259650) (lf 125358554259650)) (node (lf 108807751488355205487820840) (lf 1004418177570586674) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11476885643) (lf 3473761) (lf 101166478721066) (lf 11476885643)) (node (lf 128105521160357) (lf 100060390408216) (lf 128105521160357) (lf 128105521160357)) (node (lf 63227757748243) (lf 12818907144) (lf 63227757748243) (lf 63227757748243)) (node (lf 1990771) (lf 1044943972181205062) (lf 1990771) (lf 1990771))) (node (node (lf 12013756563) (lf 10939105304) (lf 9002857885863061717048) (lf 12013756563)) (node (lf 64325524299827) (lf 92363808931880) (lf 64325524299827) (lf 64325524299827)) (node (lf 2031830) (lf 747678908379611156) (lf 2031830) (lf 2031830)) (node (lf 16712130793) (lf 8117333079141820743688) (lf 16712130793) (lf 16712130793))) (node (node (lf 33537050976269) (lf 136352529055788) (lf 33537050976269) (lf 33537050976269)) (node (lf 32439015923739) (lf 136347495333932) (lf 32439015923739) (lf 32439015923739)) (node (lf 843843) (lf 14966636582) (lf 843843) (lf 843843)) (node (lf 2056415) (lf 8560117989505461846028) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4764803079) (lf 3277113) (lf 9002812838871671652388) (lf 4764803079)) (node (lf 92370051022980) (lf 9150341744470226436112) (lf 92370051022980) (lf 92370051022980)) (node (lf 1035945575865442498) (lf 7822257256844736544822) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1117024664621465768) (lf 1004411580903374904) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 702640716170477700) (lf 3441009) (lf 134152364916786) (lf 702640716170477700)) (node (lf 102816082649227) (lf 136347495694360) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206032956583854226) (lf 909832137216704520) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727597867061) (lf 1099000918718709842) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 85771907383428) (lf 138551552344088) (lf 7453367414664683094076) (lf 85771907383428)) (node (lf 30239992635415) (lf 963862685005807656) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191345281055680184474) (lf 1004410478975811604) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255332411) (lf 7748461248061741924360) (lf 8255332411) (lf 8255332411))) (node (node (lf 103914654638221) (lf 113260637044788) (lf 103914654638221) (lf 103914654638221)) (node (lf 9224227824150620029082) (lf 119852807815212) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990851) (lf 1004406082405629994) (lf 1990851) (lf 1990851)) (node (lf 1056865) (lf 6567779561946705330196) (lf 1056865) (lf 1056865)))) (node (node (node (lf 22541666164741) (lf 3162439) (lf 9002902910864219226148) (lf 22541666164741)) (node (lf 96218610196615) (lf 85764859985944) (lf 96218610196615) (lf 96218610196615)) (node (lf 58829979607051) (lf 1117009263874179144) (lf 58829979607051) (lf 58829979607051)) (node (lf 138554573144292) (lf 1004411581171810364) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 13892722831) (lf 3375485) (lf 111063828348996) (lf 13892722831)) (node (lf 61026049810471) (lf 819740897712635932) (lf 61026049810471) (lf 61026049810471)) (node (lf 14295916693) (lf 860277698176778252) (lf 14295916693) (lf 14295916693)) (node (lf 9298276040563618513108) (lf 9002641686692668473352) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 963870385950048390) (lf 107213658423336) (lf 9002956971651933814852) (lf 963870385950048390)) (node (lf 9076653869361651925142) (lf 963862685005971496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555767837) (lf 1004393987374891044) (lf 53332555767837) (lf 53332555767837)) (node (lf 14020102025499227422780) (lf 90169349013516) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 778273) (lf 1080971125167358006) (lf 778273) (lf 778273)) (node (lf 8389107757) (lf 138546787385388) (lf 8389107757) (lf 8389107757)) (node (lf 1876165) (lf 12617244732) (lf 1876165) (lf 1876165)) (node (lf 3178765) (lf 108861583835156) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 155655) (lf 3178773) (lf 134150351650836) (lf 155655)) (node (lf 10551960966120767406094) (lf 102265520914490) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 12685099164) (lf 95663954493486) (lf 12685099164) (lf 12685099164)) (node (lf 1892455) (lf 13288333382) (lf 1892455) (lf 1892455))) (node (node (lf 40134926082057) (lf 3457353) (lf 8560235096289913225252) (lf 40134926082057)) (node (lf 100617059360903) (lf 92363808899096) (lf 100617059360903) (lf 100617059360903)) (node (lf 1053955576127045770) (lf 136347495694408) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1957999) (lf 1098983325056270396) (lf 1957999) (lf 1957999))) (node (node (lf 13892968591) (lf 3539325) (lf 111063962566726) (lf 13892968591)) (node (lf 131403384971407) (lf 85768349777948) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704470319253) (lf 765688908842614796) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135043461982748884) (lf 6567707497755597504520) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10330428896601853558792) (lf 927848736896958504) (lf 9003002008747719229510) (lf 10330428896601853558792)) (node (lf 31339772813353) (lf 1134999473396187176) (lf 31339772813353) (lf 31339772813353)) (node (lf 6241820701) (lf 1004400584444756004) (lf 6241820701) (lf 6241820701)) (node (lf 16980599005) (lf 7453223273088327909388) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1597587) (lf 3490079) (lf 8117513229723985657876) (lf 1597587)) (node (lf 1318945) (lf 981902379597906006) (lf 1318945) (lf 1318945)) (node (lf 581699) (lf 102261024309300) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 860288695843356722) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033271307) (lf 3408215) (lf 8560136018197622521894) (lf 5033271307)) (node (lf 57728185999397) (lf 136347495268376) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893165199) (lf 860264503768612872) (lf 13893165199) (lf 13893165199)) (node (lf 1657395039200723048) (lf 1099000917779185732) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1543675923) (lf 107212047810576) (lf 7231970451485188653106) (lf 1543675923)) (node (lf 837769598262853778) (lf 9297996768450533867548) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16577650899) (lf 1004413776973873164) (lf 16577650899) (lf 16577650899)) (node (lf 2039929) (lf 6272640657369000624136) (lf 2039929) (lf 2039929))) (node (node (lf 12550627475) (lf 107214866432044) (lf 12550627475) (lf 12550627475)) (node (lf 66524279021593) (lf 95662343831596) (lf 66524279021593) (lf 66524279021593)) (node (lf 778319) (lf 1004418176631062564) (lf 778319) (lf 778319)) (node (lf 1007711) (lf 115458116829196) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13221568645) (lf 3457325) (lf 111061680865316) (lf 13221568645)) (node (lf 417827) (lf 6198808649475800924176) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 1117009263874179124) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 1044932977064927282) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 24740152582155) (lf 3195235) (lf 127554758180906) (lf 24740152582155)) (node (lf 1044928033423917192) (lf 102259413696536) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 102158438020456222074355730) (lf 860288693024784392) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846332147) (lf 990902975072010314) (lf 16846332147) (lf 16846332147))) (node (node (lf 29138736029715) (lf 107214866432024) (lf 8560172056890246201400) (lf 29138736029715)) (node (lf 33538930286613) (lf 92365419544616) (lf 33538930286613) (lf 33538930286613)) (node (lf 50033349713947) (lf 9932890132) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303956283577) (lf 107761266884616) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 85837127663781805736280084) (lf 107214061240366) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916399648923) (lf 963870381587218476) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925349) (lf 1004410480183771174) (lf 1925349) (lf 1925349)) (node (lf 1958111) (lf 8560136003903971360780) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13355786375) (lf 3408193) (lf 7453331372673524531236) (lf 13355786375)) (node (lf 1368103) (lf 981863889644126224) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 954863183003811894) (lf 57729259987013) (lf 57729259987013)) (node (lf 2056427) (lf 1004418177973239864) (lf 2056427) (lf 2056427))) (node (node (lf 1171471) (lf 3178869) (lf 115461069619256) (lf 1171471)) (node (lf 1053944578863022218) (lf 6862945485923151052828) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132995624981) (lf 990896930509520904) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187077582258228) (lf 1099005865245966440) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 116558702747780) (lf 107212853116956) (lf 8560181066288524214332) (lf 116558702747780)) (node (lf 11437512780695877238806) (lf 1134999473396023336) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332555817045) (lf 909808494965243924) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980598971) (lf 7305757404690416893960) (lf 16980598971) (lf 16980598971))) (node (node (lf 121508719730837) (lf 10939531316) (lf 121508719730837) (lf 121508719730837)) (node (lf 4094124077) (lf 113256140750892) (lf 4094124077) (lf 4094124077)) (node (lf 7852597349) (lf 945860936517435434) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 7453223277486374420500) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 3326229) (lf 7305712375291212873748) (lf 1138821)) (node (lf 1564833) (lf 113262784528456) (lf 1564833) (lf 1564833)) (node (lf 138551150198940) (lf 1135002771931070510) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047274535) (lf 14966931530) (lf 7047274535) (lf 7047274535))) (node (node (lf 79791760605869320014209028) (lf 3391821) (lf 93469628776486) (lf 79791760605869320014209028)) (node (lf 8486322024707362447522) (lf 1116985074618007576) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5033730061) (lf 963883576398102606) (lf 5033730061) (lf 5033730061)) (node (lf 16175194347) (lf 1004411581708681284) (lf 16175194347) (lf 16175194347))) (node (node (lf 1224996691971784716) (lf 3506559) (lf 115462277578826) (lf 1224996691971784716)) (node (lf 1071961176664260750) (lf 819740897712701468) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443416773) (lf 860285394758287372) (lf 16443416773) (lf 16443416773)) (node (lf 7986798679) (lf 7453151213295266594824) (lf 7986798679) (lf 7986798679))) (node (node (lf 1946378251) (lf 92369916264488) (lf 9003056058540317540434) (lf 1946378251)) (node (lf 3825655833) (lf 8855392010868080934952) (lf 3825655833) (lf 3825655833)) (node (lf 139103053766813) (lf 860290893927120932) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050845) (lf 9002749775282748817420) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1409359877) (lf 3260709) (lf 9003056024455457079316) (lf 1409359877)) (node (lf 6509830173) (lf 1117012567442522202) (lf 6509830173) (lf 6509830173)) (node (lf 1630403) (lf 113254932742196) (lf 1630403) (lf 1630403)) (node (lf 57731273269289) (lf 882810542271004722) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 5033517067) (lf 3391835) (lf 8560181054193896308774) (lf 5033517067)) (node (lf 101716168335525) (lf 116553870114840) (lf 101716168335525) (lf 101716168335525)) (node (lf 1687696) (lf 666607518017028104) (lf 1687696) (lf 1687696)) (node (lf 202318730371176) (lf 945864786217418822) (lf 202318730371176) (lf 202318730371176))) (node (node (lf 5570453523) (lf 963859940119330832) (lf 9002902918560800620594) (lf 5570453523)) (node (lf 8929061901273685835922) (lf 954848889352650780) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16577650839) (lf 1044940126306500620) (lf 16577650839) (lf 16577650839)) (node (lf 13872528070710259515448) (lf 8560036922513145774088) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14698373275) (lf 113262784528428) (lf 14698373275) (lf 14698373275)) (node (lf 136351858475176) (lf 100059182432300) (lf 136351858475176) (lf 136351858475176)) (node (lf 1585337444088922204) (lf 1044940127917113380) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105595) (lf 6936777489418304241676) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11074183301) (lf 3440943) (lf 134151425392676) (lf 11074183301)) (node (lf 1466531) (lf 7822122127965194256400) (lf 1466531) (lf 1466531)) (node (lf 98531217821735768226848834) (lf 1117012562409111604) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 132506789388457) (lf 860290895269298232) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1946296333) (lf 3178857) (lf 8560172049193664806954) (lf 1946296333)) (node (lf 1400875) (lf 138546787188760) (lf 1400875) (lf 1400875)) (node (lf 133605361361107) (lf 1004406080123928584) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880243) (lf 1098989372571549770) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980732527781374738436) (lf 117660831105048) (lf 8560181064089500958776) (lf 83418980732527781374738436)) (node (lf 64325255864341) (lf 783718698971414568) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003542139083) (lf 1004400583371014164) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249018089) (lf 127552476479496) (lf 17249018089) (lf 17249018089))) (node (node (lf 121506572230805) (lf 95668451147822) (lf 121506572230805) (lf 121506572230805)) (node (lf 138001394393243) (lf 102259413696556) (lf 138001394393243) (lf 138001394393243)) (node (lf 1925351) (lf 1004423674323501094) (lf 1925351) (lf 1925351)) (node (lf 8658067553) (lf 8117459182130410602508) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13355901063) (lf 3522881) (lf 7305793448880598712356) (lf 13355901063)) (node (lf 56627600613383) (lf 79171280076816) (lf 56627600613383) (lf 56627600613383)) (node (lf 1477237857281687560) (lf 1116994970222919738) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16040943787) (lf 1044936275599810616) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154239499) (lf 3375481) (lf 107764756545596) (lf 3154239499)) (node (lf 33538124898317) (lf 8043537106642709839900) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327672045637) (lf 1044909887320743944) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028083) (lf 76974940848136) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838675991) (lf 1080971123422527516) (lf 9003002003250161090620) (lf 5838675991)) (node (lf 101717107859607) (lf 7896026211044618059816) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241869909) (lf 990873288258060308) (lf 6241869909) (lf 6241869909)) (node (lf 16846250171) (lf 8117459179931387346952) (lf 16846250171) (lf 16846250171))) (node (node (lf 8117414157133615939732) (lf 136352529055796) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 33539064504349) (lf 1080980466318344236) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852564517) (lf 1098983323848310826) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 9002749779680795328532) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138823) (lf 3490073) (lf 9002839851673342902292) (lf 1138823)) (node (lf 1564827) (lf 119859854393416) (lf 1564827) (lf 1564827)) (node (lf 1564847) (lf 954863182198259764) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 14765514844) (lf 16577798375) (lf 16577798375))) (node (node (lf 79174032212100) (lf 3457359) (lf 108862791794726) (lf 79174032212100)) (node (lf 1384489) (lf 102258474057752) (lf 1384489) (lf 1384489)) (node (lf 182525104783372) (lf 9150566961834990714964) (lf 182525104783372) (lf 182525104783372)) (node (lf 16040943823) (lf 945863680263340100) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956877) (lf 89619861536784) (lf 120960372670546) (lf 9731956877)) (node (lf 63225878470707) (lf 85768349843484) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510330671253) (lf 1004406080392364044) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130775) (lf 90169080578056) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107127827) (lf 1134999476013858856) (lf 6107127827) (lf 6107127827)) (node (lf 3825639465) (lf 1080956277062631464) (lf 3825639465) (lf 3825639465)) (node (lf 1135028616763703452) (lf 1004410480049553444) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139104664395965) (lf 7453250294686092181516) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2483134469) (lf 3211559) (lf 93469494558756) (lf 2483134469)) (node (lf 270353) (lf 138551552344160) (lf 270353) (lf 270353)) (node (lf 5704851525) (lf 131948912115764) (lf 5704851525) (lf 5704851525)) (node (lf 62129453998121) (lf 1004411580500721714) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624254603) (lf 3375457) (lf 9002956955159259398182) (lf 13624254603)) (node (lf 128105521160359) (lf 136347495333912) (lf 128105521160359) (lf 128105521160359)) (node (lf 1966224) (lf 1004392885984198664) (lf 1966224) (lf 1966224)) (node (lf 17248952553) (lf 990900776048754758) (lf 17248952553) (lf 17248952553))) (node (node (lf 14161191059) (lf 1135014318145765392) (lf 7231970454783723536440) (lf 14161191059)) (node (lf 64325255864371) (lf 92362466754600) (lf 64325255864371) (lf 64325255864371)) (node (lf 1753300) (lf 860277698713649172) (lf 1753300) (lf 1753300)) (node (lf 136905775554793) (lf 6936741458422261956616) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 33537051025429) (lf 13087014956) (lf 33537051025429) (lf 33537051025429)) (node (lf 16644513960) (lf 119852807651372) (lf 16644513960) (lf 16644513960)) (node (lf 843877) (lf 1099000915631702052) (lf 843877) (lf 843877)) (node (lf 2105535) (lf 7453313345080875483148) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1006706695) (lf 3359031) (lf 7305712384087305895972) (lf 1006706695)) (node (lf 88255274378863047984037892) (lf 756683905725431824) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768159698950) (lf 138546787385396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9150666052579048063144) (lf 1004410481391730744) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 86321394720907) (lf 3342697) (lf 107764085456946) (lf 86321394720907)) (node (lf 32438747488267) (lf 1080980466318344216) (lf 32438747488267) (lf 32438747488267)) (node (lf 8929206034056162730178) (lf 891817738707189768) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9224480056519836713138) (lf 1044950569250971730) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83418980840616371656237060) (lf 131954482479128) (lf 8560280143281303289912) (lf 83418980840616371656237060)) (node (lf 64324987297813) (lf 92363808997416) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003407855771) (lf 1004406080929234964) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445854497302812360888) (lf 6936804508817045258248) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88521223348365) (lf 102265520603188) (lf 88521223348365) (lf 88521223348365)) (node (lf 138001260044443) (lf 1116994970222805036) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990891) (lf 12819185706) (lf 1990891) (lf 1990891)) (node (lf 1056889) (lf 9003001976861882023948) (lf 1056889) (lf 1056889)))) (node (node (node (lf 22541666164743) (lf 3260741) (lf 9002893903664964468772) (lf 22541666164743)) (node (lf 88859811084653856798556166) (lf 1134986279256653840) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214667) (lf 981901273039798344) (lf 5302214667) (lf 5302214667)) (node (lf 16980517099) (lf 1004410481660166204) (lf 16980517099) (lf 16980517099))) (node (node (lf 9731956875) (lf 3539321) (lf 127555966140476) (lf 9731956875)) (node (lf 1351112876580175884) (lf 9297915703657241051164) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 14832804051) (lf 860268902083624972) (lf 14832804051) (lf 14832804051)) (node (lf 139104933028053) (lf 7305541231908302716936) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12282159239) (lf 92363473387560) (lf 9002902928456405270596) (lf 12282159239)) (node (lf 135801968320663) (lf 837761896110571560) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718605853) (lf 1044957719029415956) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329235005) (lf 6051198665889813790732) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 270363) (lf 927848737836482614) (lf 270363) (lf 270363)) (node (lf 4094074909) (lf 119853210615852) (lf 4094074909) (lf 4094074909)) (node (lf 15638241477) (lf 12819300408) (lf 15638241477) (lf 15638241477)) (node (lf 3211529) (lf 101165002326036) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204363) (lf 3490077) (lf 8117450179329202356244) (lf 1204363)) (node (lf 1826967) (lf 113260637192270) (lf 1826967) (lf 1826967)) (node (lf 175930450870304) (lf 1116992771199516724) (lf 175930450870304) (lf 175930450870304)) (node (lf 16040911015) (lf 15570108511) (lf 16040911015) (lf 16040911015))) (node (node (lf 92368641532036) (lf 3277139) (lf 8560090982201348735014) (lf 92368641532036)) (node (lf 31338833174537) (lf 117653515894808) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893198023) (lf 1564767) (lf 13893198023) (lf 13893198023)) (node (lf 16040714415) (lf 1044942878508122180) (lf 16040714415) (lf 16040714415))) (node (node (lf 10805715085) (lf 878294295977984016) (lf 134155183489116) (lf 10805715085)) (node (lf 92487031301390908245950482) (lf 837755297430192156) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1761367) (lf 891789698409218060) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 7453223270889304653832) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361555) (lf 13086654508) (lf 10537361555) (lf 10537361555)) (node (lf 66524279119897) (lf 9298239969427482083368) (lf 66524279119897) (lf 66524279119897)) (node (lf 1826911) (lf 909832139095752740) (lf 1826911) (lf 1826911)) (node (lf 1056887) (lf 103363488743436) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4630814725) (lf 3326251) (lf 101166076067876) (lf 4630814725)) (node (lf 10805805200) (lf 79167790186512) (lf 10805805200) (lf 10805805200)) (node (lf 116561454579844) (lf 1117005965339246644) (lf 116561454579844) (lf 116561454579844)) (node (lf 108807456308923179341512744) (lf 990896933328093234) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624369291) (lf 3490145) (lf 103365502009386) (lf 13624369291)) (node (lf 128104447385737) (lf 954863182198259736) (lf 128104447385737) (lf 128104447385737)) (node (lf 102158438020456222141603906) (lf 9127583752) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679251) (lf 1044957722384859206) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161240211) (lf 13086588952) (lf 7305793459875714990136) (lf 14161240211)) (node (lf 29140480991253) (lf 927833887449907240) (lf 29140480991253) (lf 29140480991253)) (node (lf 2031828) (lf 1004393986301149204) (lf 2031828) (lf 2031828)) (node (lf 136905775456441) (lf 8560054936911655288840) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 51129237020685) (lf 138551552344108) (lf 51129237020685) (lf 51129237020685)) (node (lf 67623924949035) (lf 138546787024940) (lf 67623924949035) (lf 67623924949035)) (node (lf 843811) (lf 1004400584578973734) (lf 843811) (lf 843811)) (node (lf 2056383) (lf 9002839847275296391180) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4765048839) (lf 3359035) (lf 6936804524210208047140) (lf 4765048839)) (node (lf 125355601207458) (lf 79168327221264) (lf 125355601207458) (lf 125355601207458)) (node (lf 963883583311200390) (lf 954863182198407222) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1117024664621449384) (lf 909832140437930040) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 79174300680324) (lf 3457393) (lf 103366441533496) (lf 79174300680324)) (node (lf 129205167055019) (lf 1117024657037197336) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929206034056095482002) (lf 909801897895477256) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528305913909) (lf 1044956072647655516) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 954848892909928580) (lf 756694358065217564) (lf 8117450201319434911804) (lf 954848892909928580)) (node (lf 65424633258023) (lf 981877083783725096) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675162) (lf 891817739512496148) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255135803) (lf 8117396129536604045320) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506840682637) (lf 113262784528436) (lf 121506840682637) (lf 121506840682637)) (node (lf 9224227824150619963546) (lf 6443040812) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990819) (lf 882810541734133802) (lf 1990819) (lf 1990819)) (node (lf 17249050873) (lf 6789140490831622602772) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 40133852209157) (lf 3211591) (lf 8117477209723059650596) (lf 40133852209157)) (node (lf 127005338443943) (lf 85768349646872) (lf 127005338443943) (lf 127005338443943)) (node (lf 99740291233317385788735498) (lf 1135023662652096584) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16108044516) (lf 1004413780195098684) (lf 16108044516) (lf 16108044516))) (node (node (lf 11745222795) (lf 3391869) (lf 115461874925636) (lf 11745222795)) (node (lf 1360147563759878158) (lf 837755296490553372) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 121510330785989) (lf 738667311078342668) (lf 121510330785989) (lf 121510330785989)) (node (lf 1135043461982863588) (lf 6051198663690790535176) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13745439023113) (lf 878301994170105896) (lf 9003002007648207601732) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 981877083783888936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389402717) (lf 1004396186398179364) (lf 8389402717) (lf 8389402717)) (node (lf 14020102025498824769596) (lf 6789140486433576091660) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 221207) (lf 1116999922186387510) (lf 221207) (lf 221207)) (node (lf 8389107741) (lf 1135039055815114796) (lf 8389107741) (lf 8389107741)) (node (lf 1876133) (lf 13154902084) (lf 1876133) (lf 1876133)) (node (lf 3375377) (lf 111060607123476) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 155659) (lf 3195157) (lf 6789203541226405904404) (lf 155659)) (node (lf 1319067) (lf 107214866743354) (lf 1319067) (lf 1319067)) (node (lf 16912982202) (lf 1116988373152989230) (lf 16912982202) (lf 16912982202)) (node (lf 7449944167) (lf 14966898758) (lf 7449944167) (lf 7449944167))) (node (node (lf 79790579942186610048679940) (lf 3162443) (lf 8560280132286187012132) (lf 79790579942186610048679940)) (node (lf 127005875364007) (lf 954855485616750616) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053962173196812426) (lf 138546787385416) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211023) (lf 1099000917242314812) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600842263877932630150) (lf 3359103) (lf 120959567364166) (lf 7600842263877932630150)) (node (lf 131403384938639) (lf 1080949679992438812) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832804037) (lf 12818939916) (lf 14832804037) (lf 14832804037)) (node (lf 2023543) (lf 6789068426640514777096) (lf 2023543) (lf 2023543))) (node (node (lf 10330428900450345598984) (lf 954870334661230632) (lf 9003056054142271029322) (lf 10330428900450345598984)) (node (lf 31339772813337) (lf 7822347321140702724136) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389369885) (lf 860288694903832612) (lf 8389369885) (lf 8389369885)) (node (lf 16980598973) (lf 7748371178268217606156) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 9002956945263654748180) (lf 7158066364012550996100)) (node (lf 2214830105) (lf 117660831187030) (lf 2214830105) (lf 2214830105)) (node (lf 614467) (lf 1080966172666970164) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 1004403883919212594) (lf 1908841) (lf 1908841))) (node (node (lf 2885804043) (lf 3424599) (lf 7305793449980110340134) (lf 2885804043)) (node (lf 57727112224777) (lf 138546786959384) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092016033906830) (lf 630578720997998600) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 202317723713640) (lf 909835989198389318) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 1812111379) (lf 878301992559493136) (lf 7453331380370105925682) (lf 1812111379)) (node (lf 1089973376620322978) (lf 954848888547246108) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14430134423) (lf 945860934504169484) (lf 14430134423) (lf 14430134423)) (node (lf 70926621122665) (lf 91268592222216) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14698111123) (lf 10939334700) (lf 14698111123) (lf 14698111123)) (node (lf 94300641405253634983526424) (lf 954858784151683116) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1827035) (lf 990896932388569124) (lf 1827035) (lf 1827035)) (node (lf 974959) (lf 120955675049996) (lf 974959) (lf 974959)))) (node (node (node (lf 10000375941) (lf 3506477) (lf 115459727441956) (lf 10000375941)) (node (lf 1351843) (lf 702640709660016656) (lf 1351843) (lf 1351843)) (node (lf 47834058006599) (lf 1135023662652096564) (lf 47834058006599) (lf 47834058006599)) (node (lf 132506789404841) (lf 1044957721042681906) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 24740957888523) (lf 3260771) (lf 134151828045866) (lf 24740957888523)) (node (lf 8560118005452542083208) (lf 116553870278680) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 120410953392339) (lf 828737104602660872) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662547) (lf 1004423676739420234) (lf 16443662547) (lf 16443662547))) (node (node (lf 29139004497941) (lf 10939334680) (lf 9002893914660080746552) (lf 29139004497941)) (node (lf 64325524332597) (lf 1116985074618040360) (lf 64325524332597) (lf 64325524332597)) (node (lf 104576584825608357357895706) (lf 14966489108) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712114409) (lf 108860778528776) (lf 16712114409) (lf 16712114409))) (node (node (lf 85837127663781805736280076) (lf 927848737299611694) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001394393267) (lf 100062001020972) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990885) (lf 1004411579695415334) (lf 1990885) (lf 1990885)) (node (lf 1958079) (lf 9002857861673805905932) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 8117414159328276348964) (lf 11208351879)) (node (lf 30239724216359) (lf 79171280011280) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 9150539923744552026166) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925323) (lf 990896933730746424) (lf 1925323) (lf 1925323))) (node (node (lf 1140973579) (lf 3277173) (lf 120958627840056) (lf 1140973579)) (node (lf 8633913991695749628042) (lf 756690504137375772) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135158341) (lf 990866691188293640) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434528969722038816768052) (lf 1099005867393450088) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1237015) (lf 878301993364799516) (lf 8117477222917199183932) (lf 1237015)) (node (lf 101717107957927) (lf 6863008542915004121128) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321755) (lf 1004413777510744084) (lf 6510321755) (lf 6510321755)) (node (lf 16846315739) (lf 8117414143935113560072) (lf 16846315739) (lf 16846315739))) (node (node (lf 121508719730829) (lf 13087014964) (lf 121508719730829) (lf 121508719730829)) (node (lf 4094124061) (lf 1135020364117164076) (lf 4094124061) (lf 4094124061)) (node (lf 7047258181) (lf 990896932791222314) (lf 7047258181) (lf 7047258181)) (node (lf 3195139) (lf 7748371182666264117268) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3375385) (lf 8560090972305744085012) (lf 1204357)) (node (lf 1826977) (lf 116559171977288) (lf 1826977) (lf 1826977)) (node (lf 16912982172) (lf 954858784957300782) (lf 16912982172) (lf 16912982172)) (node (lf 7449927719) (lf 14094426194) (lf 7449927719) (lf 7449927719))) (node (node (lf 92918464454791) (lf 3359055) (lf 101166210285606) (lf 92918464454791)) (node (lf 8486285992611741450374) (lf 95660598984728) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6241738765) (lf 963886874932985940) (lf 6241738765) (lf 6241738765)) (node (lf 16175194343) (lf 909834889686761540) (lf 16175194343) (lf 16175194343))) (node (node (lf 1224996691971784712) (lf 3539327) (lf 120959835799626) (lf 1224996691971784712)) (node (lf 1071961176664227982) (lf 837755296490618908) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295802005) (lf 860288693293219852) (lf 14295802005) (lf 14295802005)) (node (lf 7986667575) (lf 8117233999950018412552) (lf 7986667575) (lf 7986667575))) (node (node (lf 3959660571) (lf 107213658783784) (lf 9003056064037875679324) (lf 3959660571)) (node (lf 8120639543) (lf 9298113868637915480104) (lf 8120639543) (lf 8120639543)) (node (lf 139103053717661) (lf 1004406082002976804) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249050813) (lf 91268860657676) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 2483101701) (lf 3309861) (lf 91270471270436) (lf 2483101701)) (node (lf 2214797329) (lf 131952334995552) (lf 2214797329) (lf 2214797329)) (node (lf 1663171) (lf 116553870278708) (lf 1663171) (lf 1663171)) (node (lf 66527500738633) (lf 882803389875388466) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9597722763) (lf 3490139) (lf 8560199068592405823526) (lf 9597722763)) (node (lf 92919941079177) (lf 117653515960344) (lf 92919941079177) (lf 92919941079177)) (node (lf 16107815056) (lf 1004384089891045384) (lf 16107815056) (lf 16107815056)) (node (lf 16175194345) (lf 945864779774967878) (lf 16175194345) (lf 16175194345))) (node (node (lf 10134659219) (lf 981891930814890000) (lf 9002920932959310135346) (lf 10134659219)) (node (lf 33538930286643) (lf 9298140883638609985564) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798001593970114710) (lf 1044957718492545036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466164280) (lf 93467615510536) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8043618171440365453450) (lf 117660831105068) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16644513974) (lf 102258474123308) (lf 16644513974) (lf 16644513974)) (node (lf 12987084341976450695200) (lf 1044925280483532836) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105591) (lf 9002812825677532119052) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221666949) (lf 3506479) (lf 6789203550022498926628) (lf 13221666949)) (node (lf 1351717) (lf 702640713149677584) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 1135026961187029044) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835899561) (lf 1004406083345154104) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3020038157) (lf 3211625) (lf 8560181056392919564330) (lf 3020038157)) (node (lf 32438747504683) (lf 954876376337989656) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410819158163) (lf 882810539452432392) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315731) (lf 1099000918181838922) (lf 16846315731) (lf 16846315731))) (node (node (lf 83418980840616371656237074) (lf 119859854393368) (lf 9002902921859335503928) (lf 83418980840616371656237074)) (node (lf 33538661720085) (lf 783718700582027304) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510733373595) (lf 860288693830090772) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956185273) (lf 134149546344456) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 103914386186381) (lf 107214061436974) (lf 103914386186381) (lf 103914386186381)) (node (lf 102816351084699) (lf 927843783054671916) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 1044926379995160614) (lf 1990887) (lf 1990887)) (node (lf 1056893) (lf 8560181039900245147660) (lf 1056893) (lf 1056893)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 7453367401470543560740) (lf 13356032135)) (node (lf 30239724199943) (lf 1080943082922737680) (lf 30239724199943) (lf 30239724199943)) (node (lf 1663051) (lf 1135009369000837178) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 1098983324787834936) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301723147) (lf 3424633) (lf 108864268189756) (lf 5301723147)) (node (lf 33538124849165) (lf 756690505747988508) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132995510293) (lf 1044957718224109576) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641320661) (lf 6789032397843495747592) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5838921751) (lf 1116999920441557020) (lf 7453376426261984362564) (lf 5838921751)) (node (lf 135802102669479) (lf 819747497601056808) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605909) (lf 1004423673115541524) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846119099) (lf 8117477194329896861704) (lf 16846119099) (lf 16846119099))) (node (node (lf 8117414157133615939724) (lf 138551552344116) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570860085) (lf 1135023662652096556) (lf 68723570860085) (lf 68723570860085)) (node (lf 6778560549) (lf 1099000916034355242) (lf 6778560549) (lf 6778560549)) (node (lf 3326211) (lf 91269397528596) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204359) (lf 3522841) (lf 8117414150532183326740) (lf 1204359)) (node (lf 1826971) (lf 13087014984) (lf 1826971) (lf 1826971)) (node (lf 175925887434784) (lf 963870381587218484) (lf 175925887434784) (lf 175925887434784)) (node (lf 15638257863) (lf 14764728412) (lf 15638257863) (lf 15638257863))) (node (node (lf 756683911430455428) (lf 3490127) (lf 111061815083046) (lf 756683911430455428)) (node (lf 31338833174565) (lf 4832198680) (lf 31338833174565) (lf 31338833174565)) (node (lf 1695823) (lf 1080980466318442580) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 1004418178778546244) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956873) (lf 107212047581200) (lf 127557442535506) (lf 9731956873)) (node (lf 63225878437907) (lf 1080949679992504348) (lf 63225878437907) (lf 63225878437907)) (node (lf 134705007206549) (lf 882810539720867852) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130743) (lf 6567779555349635563528) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959644171) (lf 95668450738220) (lf 3959644171) (lf 3959644171)) (node (lf 3825639449) (lf 1116985074618466344) (lf 3825639449) (lf 3825639449)) (node (lf 138553297944732) (lf 891817740586237988) (lf 138553297944732) (lf 138553297944732)) (node (lf 16980353213) (lf 8117333081340843999244) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 4630618117) (lf 3424553) (lf 7231889378995314442276) (lf 4630618117)) (node (lf 6509830161) (lf 1117024662070427760) (lf 6509830161) (lf 6509830161)) (node (lf 4899512325) (lf 136347495497780) (lf 4899512325) (lf 4899512325)) (node (lf 66527500509225) (lf 909832140035276850) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11476787339) (lf 3408225) (lf 9003056034351061729318) (lf 11476787339)) (node (lf 128104447402121) (lf 138546787024920) (lf 128104447402121) (lf 128104447402121)) (node (lf 1728595) (lf 1004393985495842824) (lf 1728595) (lf 1728595)) (node (lf 1974505) (lf 1004423676470984774) (lf 1974505) (lf 1974505))) (node (node (lf 12013723795) (lf 107212852920344) (lf 7305757431078695960632) (lf 12013723795)) (node (lf 33538661834789) (lf 819747494782402600) (lf 33538661834789) (lf 33538661834789)) (node (lf 16644751572) (lf 738671709124853780) (lf 16644751572) (lf 16644751572)) (node (lf 16712130805) (lf 7231889363602151653384) (lf 16712130805) (lf 16712130805))) (node (node (lf 18143888187405) (lf 131954482479148) (lf 18143888187405) (lf 18143888187405)) (node (lf 1531963) (lf 6442876972) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 1004396186532397094) (lf 942181) (lf 942181)) (node (lf 2056439) (lf 7748461250260765179916) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1543577607) (lf 3424567) (lf 8117369123332002562084) (lf 1543577607)) (node (lf 88255274414891845003001860) (lf 756683907067609104) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023109831) (lf 1117024657037197364) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080992019110461608) (lf 891817741928415288) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 86321394720901) (lf 3285391) (lf 120958225186866) (lf 86321394720901)) (node (lf 58827026554891) (lf 1117009263874179096) (lf 58827026554891) (lf 58827026554891)) (node (lf 8043744303020015894674) (lf 891787499385962504) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007157) (lf 1044957723190165586) (lf 2007157) (lf 2007157))) (node (node (lf 117108525670547) (lf 136350381572120) (lf 9003002001051137835064) (lf 117108525670547)) (node (lf 1499191) (lf 927833887449972776) (lf 1499191) (lf 1499191)) (node (lf 138003407790235) (lf 882810540257738772) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615707) (lf 7231952413996934955016) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914654638229) (lf 107214866432052) (lf 103914654638229) (lf 103914654638229)) (node (lf 7010609527555859234970) (lf 1135009369000722476) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925315) (lf 11409285162) (lf 1925315) (lf 1925315)) (node (lf 8657969249) (lf 9003056020057410568204) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 40133852209159) (lf 3293509) (lf 7453376408669798318116) (lf 40133852209159)) (node (lf 88859811120682653817520134) (lf 981863890047156240) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7181393995) (lf 116554675683400) (lf 7181393995) (lf 7181393995)) (node (lf 16980517093) (lf 891817742196850748) (lf 16980517093) (lf 16980517093))) (node (node (lf 9731956871) (lf 3187075) (lf 134153036005436) (lf 9731956871)) (node (lf 1433647) (lf 783712100156801052) (lf 1433647) (lf 1433647)) (node (lf 14295916741) (lf 666609717040283660) (lf 14295916741) (lf 14295916741)) (node (lf 136905641205973) (lf 8117197971152999383048) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14429642887) (lf 107213658357800) (lf 8117513256112264724548) (lf 14429642887)) (node (lf 7010591510958326464662) (lf 8855274917277769089064) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321749) (lf 1098983322371915796) (lf 6510321749) (lf 6510321749)) (node (lf 14020102025499227619388) (lf 81373255860236) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 270359) (lf 981891933365026870) (lf 270359) (lf 270359)) (node (lf 8389107765) (lf 131948912312364) (lf 8389107765) (lf 8389107765)) (node (lf 15638241445) (lf 14966784056) (lf 15638241445) (lf 15638241445)) (node (lf 3293449) (lf 103364025614356) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335435) (lf 3522845) (lf 9002893894868871446548) (lf 1335435)) (node (lf 1564815) (lf 113262784675918) (lf 1564815) (lf 1564815)) (node (lf 175930450837536) (lf 1135007169977434164) (lf 175930450837536) (lf 175930450837536)) (node (lf 16577781959) (lf 16376127604) (lf 16577781959) (lf 16577781959))) (node (node (lf 1138699) (lf 3293523) (lf 7231952430489609371686) (lf 1138699)) (node (lf 57728185999399) (lf 119852807585816) (lf 57728185999399) (lf 57728185999399)) (node (lf 16040714443) (lf 105015709261880) (lf 16040714443) (lf 16040714443)) (node (lf 8855513644349823500462) (lf 1044942872669577284) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10805715081) (lf 89619861700624) (lf 134155988795496) (lf 10805715081)) (node (lf 92487031319405306755432466) (lf 837755299040804892) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12618104422856248672278) (lf 1004411577950584844) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781943) (lf 7748371176069194350600) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361547) (lf 100066497314860) (lf 10537361547) (lf 10537361547)) (node (lf 3825541145) (lf 9298275998224501112872) (lf 3825541145) (lf 3825541145)) (node (lf 794719) (lf 909817291058266148) (lf 794719) (lf 794719)) (node (lf 1056879) (lf 107761535320076) (lf 1056879) (lf 1056879)))) (node (node (node (lf 9463472261) (lf 3375405) (lf 103365099356196) (lf 9463472261)) (node (lf 303139) (lf 79168327057424) (lf 303139) (lf 303139)) (node (lf 125357547602052) (lf 981901273039798324) (lf 125357547602052) (lf 125357547602052)) (node (lf 108807751456828358694338600) (lf 990889780932476978) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13624500363) (lf 3514795) (lf 107763548586026) (lf 13624500363)) (node (lf 128105521160329) (lf 100062001020952) (lf 128105521160329) (lf 128105521160329)) (node (lf 102157552558725185994768402) (lf 14966390792) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852679219) (lf 1098987173548294214) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161436819) (lf 107214061027352) (lf 7453367412465659838520) (lf 14161436819)) (node (lf 64324987412517) (lf 954855485616783400) (lf 64324987412517) (lf 64324987412517)) (node (lf 1794139) (lf 860280997248581652) (lf 1794139) (lf 1794139)) (node (lf 16712130745) (lf 97865662087176) (lf 16712130745) (lf 16712130745))) (node (node (lf 51131384569877) (lf 95668450787374) (lf 51131384569877) (lf 51131384569877)) (node (lf 11585104750433446281242) (lf 837769590141796396) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 942187) (lf 1004403883113906214) (lf 942187) (lf 942187)) (node (lf 2023663) (lf 7231970430594467725324) (lf 2023663) (lf 2023663)))) (node (node (node (lf 9597689991) (lf 3391803) (lf 8117396144929766834212) (lf 9597689991)) (node (lf 1026913085091496068) (lf 837748699420786704) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1035941177349128326) (lf 100062001168438) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925227) (lf 909828286174543928) (lf 1925227) (lf 1925227))) (node (node (lf 85771571798154) (lf 3482023) (lf 107764488110136) (lf 85771571798154)) (node (lf 837765199679471754) (lf 756690502258327580) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1744981) (lf 1004413776705437704) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 1044956066809110620) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 116558702747794) (lf 89620667007004) (lf 8560172059089269456956) (lf 116558702747794)) (node (lf 11437512781245968695334) (lf 92365419610152) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 9224371956933029609626) (lf 891794096455729172) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599027) (lf 8560117987306438590472) (lf 16980599027) (lf 16980599027))) (node (node (lf 121508719763613) (lf 116559171977268) (lf 121508719763613) (lf 121508719763613)) (node (lf 9224227823600260169882) (lf 131948912115756) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1597603) (lf 891817740988891178) (lf 1597603) (lf 1597603)) (node (lf 17249050865) (lf 6936714443421567451156) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 22541666230281) (lf 3342663) (lf 8560199067492894195748) (lf 22541666230281)) (node (lf 100616656707719) (lf 92361929850904) (lf 100616656707719) (lf 100616656707719)) (node (lf 129207314800843) (lf 117654187327560) (lf 129207314800843) (lf 129207314800843)) (node (lf 16913400042) (lf 1004418178241675324) (lf 16913400042) (lf 16913400042))) (node (node (lf 13892706443) (lf 3416479) (lf 120959433146436) (lf 13892706443)) (node (lf 1360147563759845390) (lf 85766739165212) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 134705007206611) (lf 1004392886252634124) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135043461982863572) (lf 6124985639985762959368) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 18143619751945) (lf 837761900606865448) (lf 9003056050843736145988) (lf 18143619751945)) (node (lf 9076653868811560468630) (lf 92365419773992) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321693) (lf 12819136548) (lf 6510321693) (lf 6510321693)) (node (lf 16980599029) (lf 6936714439023520940044) (lf 16980599029) (lf 16980599029))) (node (node (lf 221199) (lf 1135014320695902262) (lf 221199) (lf 221199)) (node (lf 33538661785629) (lf 1135043453861691436) (lf 33538661785629) (lf 33538661785629)) (node (lf 16443547845) (lf 13154115652) (lf 16443547845) (lf 16443547845)) (node (lf 3457297) (lf 115458653700116) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p33207 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48528fec41323f914660278518a49704a418e924b02a54b460c192cf917220464788810a59b04d40b152cb807610e2964c15324ba10e2963c5cf0df920de478883690af23c442b426185160a3400585c304c14b1637392c3887221dc47452c182522dc295fc50b02bd4af640588e8a577188430c8754a57319d433b85e0a56f06ac8ec43078f920c1c111446380de188c2314439884610e295ac0130b92038a959c59f0fb616ba940d00121e606ec7d34b69a5022a141c68b68a5030e7c94052b18ec616343cc44d988621362957c41501f24772956c24700864a34955c5c301c54aa612386192476002c148517789d645da8bcc4f309d645e2953c5f10cb1207e437881ea54b08e494c52a38eca0f622d9c59f0b6511060228440a543186432c468d8d1e1a342f0529f917223be47888eea52b0e841d1838f15053bc67789295037e070477452959e1e06ec77b525b8c321952778cf091de206f47b3518b8c06496a8bed02b22fa13a48c54b71884600ec0a8925d0871136636984d895872dc45614b23a52a2c8c1f28b08a53b35e476d84e91d494a6e881900509d2446226cc13f09b14a662cf87db0b5e489c20e5297885e19cc2f0529587f20f9c5ea43db88220f6a049c04300c6024a41ec86110792dc61cf838d16e1110e028844295872b0c1c58a8ca52704d426d5291a5124a32947c5a90a6d4a360318290a517169c2d484d4a513188430e87c8863b091418e5287886204d426c52858eca0f6a90dc7df24354a0e21884d8a5030e2c55d527f91a61fde45987f6a4fb10b430b845e910f092430c828c9093221c42443dd88220f7293dc4110eca0f7293cc1a103dd49de33980bf05c949d63e586db0ef10c3e20a830e84c7091c3008262a4e7179c31f5271861649be34d86970bc149b612180a305b149ae23585e708712ad68d48ab5071a0e8c60e4ab5a3522ad41c78aa8a4d3090c05682d8a4cb091c9324877916621da933c12b00720d5427591ef23ce0542405c8b3101522762f6823f113a226446b88f7105a239412b83a50dcd49960248262a4c71d2c1da52618bf21e4c37e525f8f2a142437f525d90f22036430880ca4b7014407152598b8a171c3b851ad8c4646b292bc5f10c32097a92ac6890fe1494e34480e905f949463e68239249f0fec20e524d8f9e106a925c8511009492612f87dd0f91491e21685ab0b52118a922c73d0e9e1f22428c8f710a1490e123804d04c149062f086ed0cf148fe09f84dca47b1fd4439523b8bee038a91cc04901c5120e05a8482a46f16a43418027033a088a91ac86324672424424481991fe206212fc7610ebe1782071c24704bd037e06f800d01c50a3e124828ea46302d424251ad849246b2917c1910a8d48b605a8486a45717c4914c6670cf916c62cf8239244616c4913c86b117b22fc45e52258716488e11c841ea443011c8e88026a43f1d740cd83bea43b10443b6921b8d1a1f2290cc5a708221dbc3e4443f809e10fa90bc6f50f314856369813f065107ce36185e10e261c020f8c1f1040e07ca909c34109e604a40a952118bd2095a907c61100ba114a906c08911f320ac3fac8f90fe9482e08d80daa4131d943e45207914624244075205854e0952901c7e510e148063cb867ea3ff17242e1845e81b303640e481d504451fae3f588e70dd147f6390817906f547ee35084aea3f3005400691f7823602528fac6b50d5e1f228f9c6d10ede0caa8f8c4eb0256054a8f7c5ed06aa09628f6c22d040a16bc4108909116947ae21486bd0256130a8f4c15323cf20b4404c8d71011479639a87410f91478e0b68709030e1cc48f0c815117e23ca8efc20b04120c3c3df837ca3bb1a4c18751db90aa242447651d98ec615720b2c5f704b9057e0b2800f02bd027605980d881370274005809aa3af194c8eac73b0e9a1f2246cc42f11b1474e8e8815a91b319cc05f84848007000c00088d8a3a304c40978222a39f091c2fe8262a397214447b88e49067472c419430d882a0c328e6c5ab0d3a129a8a8c24d22a1236635f831c910f242446c487b91ee221a3f2c7e510f5472e47b88cc8a3310ac28c483991ee20e28e4c7eb1139233e30584508fd31fa4467487d8fd221f28e3c42b0a1e10f28e2c42b0c0610fa41ac8f9106914662ff8518a38710ac2fa843e8a3314642204309882a0c228e0c50f237f10ac22051bd91ee20ca8ddc42b087d46e61238262a36f183431f51b591761ffe46f87fe8d0705cc0bb80268cff1a0c2e2867ea36705d40b88026a3631d8c0d1855ca35f03a408751ad80de0a423f8c8bb0fe2237435451ab82660ca2382c08f0122009a37fc7050b8e1bfa8d4c39907060e5c56151a784920c0416f515182661b241945143841208440f7513fa27e450c2469150a27f123c248913ea34b067c0d18486a347082c10981eea33b0d9c1d74255847e0952191c2490b9e0c8c149504fa09e468c8ce4fad9f5a3dfc19f8fc6a347468c83583312251413e8278347065e0d0c82d519fa33e0d1c1a1904ca3470cd41a59050a34340fc19f90d2a33b4674827d1a106760d4482751a1a0c20cdc891519fa07a0d44875519da0ba448419f913aa3370e5c1cc8958a333019c0358222a32f012c2215195808e058a8c9d193232a00ac0178f74a32b464c77e80351dd1464e016803300723baa8c8c2390835) (ReplayFast.packedGroup 6 0x8d46858d071f3a49441f28c5918521f7c0d08765250a0c449b085630b5e22e445d88570ffe04349a780e50402301c8ee869304ca1f24383837306ca30729b0d3611f4e15f462c533ba67629c29b8c2cf217949463ed9250a6df1c643e4536d88e24dae3458498a6d31da41ed93678d9a1f229b2c68b05f94d8698a8fa726c207c29b1c04d2371494697e9250a6c315dc2b38c45189a13ec8d8535f8c7e4d763f4882aa21f019404a50fba21e124424790faa21f43fc246910ea6b719c417352558fae49542d9525ba4b607ba9acc7e310520962441c88308d94d5e3ff88bb25654d4e58c8c530afe4d4c53853558ede0f729a9c22926a34a641fc8bbaa69f03a4086534d8f720f721e0c18f0eb20f029a5c66905c14d2611c87db0b654d1e3e79343a68610729a2c8e710c94c6611a80cf26314d0e9388864a68309e41be821923b94cfe464933d914e148299dc0cf17754ce62a08c4ca66f08dc04093358b664b3c0c35333809610f2998c26505894cbe0e38819116e4aca996c257265720c443c51b5a36a16ca994c0e9059e043492992330ff94c9e3ae84710a8d4c5e3ec9316a64b106c991d2eb030d4c86079849aa63f1dbc2b0531d8ac2157c263859aa63703a498cc41d1082043298bd307120b4bc4354481f8ef6207c482531598a64c4e1f09300a623018c147530f8f9a15f496d41f583ea0f02986c5fb08754c2e2fe825ca613068c2af52ed8c461182458c7570a8d205e97686a88f3f06b43b7855e8d5b205c45846a78d5a1e7c353530784564c163ec841c9083200443542f184721f6c20e886510820bc2981cc53260308e497fc7db083a4bf643588bd0b654bee07c830c85eb107417a884510d14be63ed841ca5ef010c07152f581f24b92979c687088e126a978c86d11c54bbe3f18870a477010c91d52eda5ce16ca975c81510d54ba6223846ca5cf22f447052e58d260c32971c69d06194b8634582fea5bf17d421d52dda39221d296dc5af0ef64a5647388b6a5230a84825527191ce1dea935c86b117a4b62933c877104920f641e8826a4b7068c626525780be018411152418fda209232ac5f10ca9232e10288ca90070434354880311c548be2f592c4a44b17c492d521b8086096a90bd0410bd64132909c4e71ff14846349830aa3df04fc369832aa3db002c00b8162920324044088186860f105418340d9808e03628efc5f9248146be2cf91ec95871054938490f84924a4244ec34b11392436018926a92171d8490d4909a52a2b0a483c24924ad23fe11f926691fb168491748f7841a477a467c425119d23c601c91ee91bf08fc90848bf8fb64892459c03b242522be3ee92168633091418c4253847e094a16cc24305b111f6213847c90df08d48d7444d884a1132229c42508a509de120827684e709041394275848209d212bc23f04ad096611f8258863f091418f431b848a0c6a260c4290981113e212844e88a310942284455884a115225ec4290979131621484c4897f10a425f45478b42151a24cc5a50931208e437882290db21bc436485990de216240bc86f102d200e4378802840b22fc102481d917e207244bc8bf112d218645f88ae900322fc4004815917e2052004c861001120c643088308ff321843fc47ed91661fb244fc8b3113d237646f88dc912b237c44a488591be2212422c8df1089229e47888a6910723c444148e791fe23f2456c8ff1159223647f888c90bf23fc42f484191fe2102463c909118d1fbe48487ee9157242445548a39212228a447c909111d2176484885c90ab242442a48d791ae239a42dc8d710b5230e47b88c28fc723dc3f1489991ee22623d5c90f0f55232e48687aa9193242c3d548c7920e1eaa2e0c8c70b81231646285c09187230c2e0482791961702412c8c90b81081641282049047209c1024821904608123f7c821040900263f780088fdb1fb400447e78fce00223f1c7e30011147e2d1851e8a43168c290449b8b4a126a261c429098516be2cf85ae8b5b167c2d652b78b4e4ada96cc23925654ab615792aca5530ac495452a388224a8a220c42b088147662d391d881270abc049528d84924a328cbc42b232d110e2158442a52f092c94b528588224a12949c4312525488e3ed9222a4d319849344483885e120a91fc6d3247d48b6217922ca3ff01948ff51f3849a47ca0b2c24702c948c62179230a41f1094907443f885610fa8eec41523b94b5e02591baa38317d48e051b18b1a46c28e3c04f238d0c2e20a830a84b7091c12d425d848e0972253c5ab094d0b7e12582de85c7092c17142e184960b822acc5a70ab110f6215843c887710ac21d4489885e1222240c42f090146ae12691aa86f3104c1bc437d88260df21bfc41306fd135621884d487bf10441ef43d988220f621ebc41107ad0a461248290851b0924146429384920a4a172c24b05c9469e05b91a6864b09341924329849a0ca226ec43109b9135e21884d6851709241454461885a1182297c5a90a5d0dde209837686f7104c1bd432d849a0cb2193c24d064d0cae126832a85cf092c173445f885a117a22dc42d08b51176216845c890b10bc2424487885e121a26dc43109b515862d385608abb169c2ae455b8b4e156a2afc5a70abd469621791a488c710b423152d58bfa48e2945c431251549de1259276a5a718049215215849a)) (q (ReplayFast.packedGroup 6 0x1aec261544383621dcc205543f8bfe50faa20c50708791b8e41688d70dc550fe2899196a87b1044209813f0da60cb2a1dc6670cf150e62fa93e6a86f17d48cb51c1809e4702a1ac411082a5032a19c0510c0646faa18c38d179150be2088415269550b635f8129285a0c744298851101623940a883a30dcd50b61c7838d2857054495e86e6a853078420254278d920c9aa12c5fd24c9508e1f38c2aa84301348e7541f803a05829f5d3eb04ad5076209941b8ea60ebaa0cc5f30e01505e20994158e960ebaa09c1e32329504636387910e05503e58783e91635503605982dea8170114a04c5fb2375479e0a891e711bd501e39283aea80b11a4305805b08a5500e2ff8440a80300e40a891e704ad4ffe232860b24e54ff62919286a7f7148c9fcc61708c14fde360812d09814fd609a8160a7e717fc2868440a7e3104c9f7cc13071a2aaa9f6c25927d71b9c9f4c8d710594f769ee83aca7cf01148dd53e58f26101a9f1c38b16b14f863639292a7bf0e2c1c68a80a7bb1ed420987c327b70eac3aa53d98086180407153d788261054031828aa7ab0fdc92653d387ee0fa461053d190aa218a995d32b04a9134e2e7845f09a614ba9b3c6d126cd4f3e01c8252a79b17fc96b53cb8de21be4937536b81e64daa9e4c70902da14829bdc23701d64dec2d953c7805e0a8c2f6834b278b022c47c8256a78706b43b7855ca78303d407b8026a77f210420f53bd8e3e0dfa4f5c23713d54eee11b85b2a7731c3c0b78362a21344242339100a76f0a8c825481f87e2207a9dacf4121d20a9c81e46a3917222ec47788dd0d461cc296dc75925b51a8e3d386a2a76716cc9d8885911814886059824b24411cae38583930e5504f61c9813ca7630e4c0b5870b06c54ebe3188b94a75b05e429753ab8466061a9d4c7090e592f160b5816d178904f60b593a0827304f409c8222a74f131c29d4b2f8afa15fc2b38b2ea74b07bc93c819f05c94e8e006801501314e863e9933584664cd29cfc00b002a03829cec23107ee1f3c1cb841aa6871f3c3ab857126854e6e20881a104454e660d083dca72f0204456539585d635fa9c9d03f1f3a0bac85e535582de4d529c8c1d723a14e3e9bb904ea71b217c432538b8166211633482e2907f1a241f282cf05e620fc422923310d20bf40fc9304a46b48d417e531b88064c6a97cc23925f14e260d09284a70f1b24380465d846a494c3ec923310c6107a32dc65b0b8619728dad1b5021d4e162fc86fca707016413b53698d3a4da29c0c67105c94dfe19f8f4ea6fb010404a417182e20dda9bdc499112b225445d5379833a055c0f5537782660c929bac4dd0a354b6e3e692daa6e710c4217855aa6d3041418753618d9249829aac70f06c14cf600b815aa6734cf4449481f831e1d6440f81c6a62b01643069240918b1fa4462419383260efa971c10525c54c0e038929984ca189c16452958f9e4c8c20f525ba3a2058262cc41126d1314e0209257004d313694a85ae987b011421e4c2987f227b260ec06d0a56187c2304c07826605825ddc5c50baa1c025b1c60104b92c6602191ce94e3229c45c49ed883a071c40e886a93d703ac0864891a65610e22d8c0eb10050d962c5853c8643314c11c836514e2314c98a87db095227b44f58bbb187a2c6498183fb07ca316461481a1250a1d9493d88d911220b6c07c91dd180e2d8c62680d7050a30741d692150716158487285b12672438a142c2850642009a626c23b03d20484020813300c6009a603ca7106ca4c5444880f923ba12a45dd8c53187a2c6498183fb18b20f9461481a124f623643b292850fb609e490a8561189a159c55a85b091234c545dd836514e2314c61e8b1926060fec62c83e51852068493d8c07112203549b0489186ca08ec62987db24b616bc94c88b52466223c4484c3d8afe0fe494c489186ca08ec53884a9187a4c54079936d26ca224462682cd0b1a068c62c83e926aa30a299dc19d033e1c1262bc0d7246d30de0a0818294e3314c11c836518ae314c99d8b1904761f5c98a89ed13d62eec5388c5926e61aa435386850d0e1a2461e8c070b5603ec20a830d061e30dc31a930116c60f9413d8c2903421d9416d822307b604dc013870501ae04829b9c36504764c544f689eb11c2238c45e886d0b5e4be42b3925b07ca313406a80d7022a30a42d381a323621d8c208822307b646cc90a5353833a067c013525ba62a496a9a8c7d70fe216ba99dc57f26a1496e2b1856724b522b60b5818691234c5493c81ef1852062c0d18c4d26da4c9c4568890a637068493d52cf833a055c0f652518b664b3c0c44fa38f9e0fec98c4c458a220582538c7730cfd1b3609a84fb02c113367d38f9f09163e8a1b2ca71046a4d4c98a89ed13d6314c25a87db26762eec1b286cd24a231643ef931b082a4dcc2bb8567188a31342d391b103461d8c2af84cd0cea48c495c8105251247729b9c4150fbe4c543ed823513da27ac70c90f30b5e0f9445d8c290ffe06843b29285021a1e6407286c923ba4a2495c531b97764c54603931b07ca30a40d0927b01664d8633a82e2a4a315f41fd90f28d9b29c45dd8365262a1f6c11a856303a216bc94c88bb07ca0fec3ff8c2918b204349a784110eca4a143ef927b01ca03ac60380b323ba30f434980dd0b561f2400783730d9a0ca21b2d3150fb6) (ReplayFast.packedGroup 6 0x350ca3c8e029cbb104c20a828b0016397275ccdad197539ce3aa8ab49cbb104c20a92ab05193356232846b19a937a63fc88d528b217f46f48295055a39cc75c8e570c1618f4350867f0cfa1e443338e670916397275cc7f911aa3ae2914c41315693ae62098eb90e4a2ad275ccde9052a104c20a92730c0a3a76149800b237139ce3fc926511aa37d4739848d1c06182c9ff863d0e521a849148ecc9ce7346c698872927fd38b62e686809bd3104c20a828b0016038a675c41108261054170945305bd0986a35826119d637a2130c24908261054156826099d751ac74e85eb1dca516475c8dad19d6119c2088e6b28ee390c7168e72a8d7179c6fe4e2d865e38b26d6c2af27ad333e4678ccf1b2336b42f485e71b2136b674e85ef1b59333e4678ccf1b7151a60318292a8c7173433c53df825a1f8a918c11b26f947868f081829d131a8431e4d8d8cce48c26c3c5f90f221bea667cccf1afd360e9ef8b50999f360ca2c87b508261f0c20a8d87199e3ae47448ebf084600f46c687250eaa518c66a82a708d6095c417882b10ee1fa4486927309be139c27986051d5a35741498135001605826c6d45908260c8439483af1cad333e6678d8d1c354b0627992c09b1b104c6c68e770e4a3b8c9e2c29507553b8e01e947b04ad39de20983ae9ca3016c0454d8d88ca182c01e84250f6a1f0c3aa83211b1a394402d82a704ae20a441787e510ee114c486851d09be14da728ccf10e5233126c6c03d27ae0a5412b882f10ee10e426f853c999f1ed43e18e9d1d46363466794631ca21d546efc7290641369e01c818105464f126c3c6d71b0637f4a378da71bbe119c6c38e771bd350bc6f44e77882238b4739d3e51d05361e01e84230bf2104c1538d8704ae51a43c8882b121a1fa426f93ff0e4a0ebc3808ab50d8e399c2708e629bbf01c436b946f007a108c6c194591d720a9c2358257105e21dc48684df285e377ca0b85f928b2104c20a8e2d1cee1e4c38182cb0b9e0a32716c411077230826d3d4591c36380c6fe8da7052a0a949eb94171989369e232946b007a108c2fc823f0f7a0854209841504ae20a4417882b0fca21dc3f4843927fe137c39286ff0e021e442e786bb0baa1b1c14988c30aba014c00a806308a2121c2398cda9b1b182c20982a7005e11a412b882b0fd218fc3928ab5075e39426c3c60b0bf20a9c234825710561fa431e863f0d421c9433c85d50df9360e20894771b063644716947d066e3a8c9f28e729b0751dca2c84131dc636b46cb8d8308ca52046c39463196200c4a448db30d7e0d0419d8d351b1a51fc3b987971b4e13b421c887511ae501c370547f882251faa44cee328ee360ca4094171b0d520e36381350a0a4a0aa40c411066a0ccc1978db31a6a36343c9947f881207940f08da7092233ea771c41128fe51bc19b833d06623b8ca4184072901521e26f8438a90b002c00b8160a9071e4ca40d4171c99518e15993d69dc7520401e94591d7e3b947428d771cde182c23293dd056633c402d94630872137c0af81e503c23b8c2488d30a9030a549eb8295082652041d58e6aa9030a9c65d546fa8ee5164724946f1c86520414a82a727ae3302a40d483007a520412a5483882250bc6ec82e927ca38a2a40c4650bf220bc41588770fd210e49ff84df0e4a1c0437f86c70f2238e42708e3ca8ff51dc19f8df0a7bb104c9ee547d9b220cfc716547b90561fa49ff48919122095aa3cc05b0302022aa3bc41108261054a3ac327064a173ca39c017052551be208841328dd51c620884131d46509c716546f9c66509c75f546d823612d2a35d45908261054302860b0526018c66a5469805e182c234841310f221cc41887e911be18fc1988725075e37d2a33c411082a519633980bf05cd518e209887910e61fe441887e90116237c31f839d0e4a0ebc7375461805e0cfc46f48cf8bf6233aa2dc00f237d4d7e39283af1c4947ee3f1882904ad479e2e68484919f36e421d88cf23753b762f4935f11bd23e647c82549b3b0efc9344d6382520cf48f348cf89be51642088413082a002c006800f0052013c022805100960a2c14982950b9a173c302861905ce0cb44678d631d72377c6ae8d971c6617a41758129067a0954417880b02a606f42838eb29ac7104420a82e71ac635c46558d351a7e17a4234805b05d60954414882f10561f943fb87e908a2022431e8497021247ea6b1c41108260cb420a82e709be358c6588cb919820bac094833d04a620bc4058153037a141c6724d638822104c196841505ce516c2438d63091e0294a308d9d08d2141c76e4d9d847e016c212841108260cb46ce87e50fc6114c09581290a3a137471c54618a0e369aa2fc829105e1f8c40580c902a5233e208841505ce34b467a8d1b1a1a329467d945f08d20cf402d848511be125c41487e5119d378e44f882e9b3b1fcc4148089019e4f3c12a833d0bd2390a6b1cd631d4e378c66d8d9d1c6e109412182eb0146016c19e812928ba4f3aa2fcd2d19ea346c6868d21194a33ec6818425048a0cf4094805b015a237ca2ec7ed105d516e3de821509ee141c2ae545988261054a2bc62300de0a4aa2ac039069206048f354538b9a005414954518cce48b2a27c095002a036a28ac04f0a2a10f2a26c49d11b11136305844ca897148ca24c06508c1511e2ff843aa88b))) (q (q (ReplayFast.packedGroup 6 0x3b32138c2610482104420a827104de209c3f1865f013e0b9a766c4111d7f2ebc1f38af89cd70ba4a178d029a7f35fc0438d3f1bf90e9e1ac83a69bb30ba4a1a8dd89bdb09641748de5a86a375269fc4111bca37b46a4833718460ee469f4ded88220d3c61183e5176537966f28d4909e639242748e390d8e13bc71e87911bcf17e43814de59cd634fc27484f309de50d46f68de51bce3a4e2fc94109cdf1d2c37f4d3fa86a34fa735c3370772104421a8c209caf21b447a4ddd90da107a6b8c541187d35a620893e4961b10442098c1107ce2c326a7c1811505021e0438d4f1afd33160c08cc49a9f50946834cc588d62dc2043c311010e17bc2f69470810f021c683841108260c9465cc00f003a0372650c01501b9233e01f944e8d5b003c06dc01d01b5021e6fe803d1aae50f413086ad07020a5c0438d691d4635dc46784e70d7a095c41688d71989021e13086ad052e37f401e834904ae20b446b8ca11a9e098401e8109052e0d2412b882f0fee021c65c86c91d1d353e2798cb90d7633163738725245132e62088413064d3286130803d052e0d2412b882d11ae20a444c943d1a4e04ac2748ea31a621af426086e70a3a327e392853a8d5b37f46ab86ad1d26042401e943d0826353c6508c9f197213cc662941b1da533161aa8257105222640958d710d7a168c2604cb99d46104ca0d8ee4993f00f4127826104ca39ac64f8e63198a13a46b8805928a639bc23385f31cae1d1c30b8cb89943353c01e943d0822104c6508c9f1cc635c4a138e6e994300f4a1e8ea31d7232847698ee51ae30d546ee82569a9f35c4a0e8d4e9d730afc759c4131d5b1d4c1d94ea78be23352751c4110826509a749c2951ce7104c1d58df49bbb1af4275812b085209841208829105e20b444c880b11ae130426191f102a21b9c374870902da1d5c2ba8191044e1f2c39891e311e6016443082050fc602a42a3408780b206040434d578822104c9bb4ce184ae0a5c6fa4cb985821962356c41108264ddc3564ca58e521b9a356cd57287a104420986ad1ad233d465284e71971329601e842304c2183414d8413194a32ac02c846b121a21c443c8873237a20c43f4827711be49cc1c48725075e353a65cd4271aed32962088413064a005c01f91f68d5b355c01e842304c2183414d943d048239cc46f8829105e20b4405887711ae32e4279890d0872119465286ad19c23ab447ec03f0236443a356c89902561af48f881511186130426186e70dd2089c0b684770eae15cc47e87290d5a061a652c89904c209046938ca51a3604ac35e806511861304261851d08ee117424e8d20997310442098cb9284e34c265cc03d04c20a6c46f882f10ee202c6ee8cb90822104c20a80b305ce17541934cb9884650f420884131bca37b409584e90d92054c486832d036232e4007801d2415377601e82610536237ca1e841108263774a138ed89bbb09843068411082604ac2748ddd064d3a3e08d8cf09bbb1aec3648ddc9ce710442098355064e1b2470f4ddd8846098412088291132230c26186610a7e51447664d57862210442098ddd26ee51c41aa8d569bbb50f474984291a2e0984306829b062209042088413082a0c949bb832728e2048c00e8d570d76175401c84eb05ce237c6ee88291132230c26186610a7e51447474e5d88ca380a6f4c08924fe18f26dccd0328ce34826cbc60b0c7934d6031937c99b71b1c9414c458be614348df48cf86960d546a742619b72104c20a88cf04c2221c15882b71bd2336c69a8d97188a00f40188cb0988b104c20a8887056235fc622833128ee37c2622c5ef08261054443829504ae20bc43b8413082a186414980170016221c15b8e5d188a33c272ec413082a186414980170016516472e8ebf08ce39cc21c4e5d8826105430c8293002e002c6224d979a6a336c20984150c320a4c00b800b188a3a8a69accdb1bd234d46cb4db38e8e194a6cbcea319cb104c6724d358826105444382b70c320a4c00b8053052a516469a8d9719ca35da6cbc03d0bde0d2412b882f10161fdc6cb8ea702a204a40958db31cba3302753c1811b5a33c26d9c411082650f419686c91db1365e2f783491b2e10d46d34d97882633946784d358826105444382b11b6633963a38ab499b737a420984150c320a4c0298887052a0adc158945919b637f42f58ce51b2e32c469a8467006206042798e511abb48f421c4ce58bd60d2c01e8257105a235c6728ea70302357423393f09d4f17ac10d87c3195613cc753852f19c214ec35e87250dcd3a9e655943d285a3302672c5eb007a0d2c12b882f0fee202c75c8109010e32ac2798151025204ac660943d19c1336e6f48dfd0826105430c8293002e002c4438295056e0ac4a2c92ab1ce617ac66d803119ca10e443c88311afe0d2c12b4ce588ce3acc245946f1d4d336e672848b19b651be333946b8be21adc33e52ab8826105430c8293002e002c44382b72556078c2858162a8a700c421c923d01114aae10f820d02423ae635b84b49ce7137c0b04e5d8116119c7014de98826105444382b51be936b62f9874719ab1adc3294ccf8e8e14f2130c8cf1b720984667483d8cc220f493442619c3609846fe8e5d055a37d4a2c8dad19aa37a472e82ad1d724aac3da84130f86098c73952ab806251646d68cd51cba0ab414a804d1bea) (ReplayFast.packedGroup 6 0x20bc41688511132230c40588d7063a13048f886e90dce0e4c0b481b70f96182c8f143a585d601143348f2e818f137c0228051005234fc6a485ed18220e9441880c711e20bac3348f34874b35242f6835500a2011469f85cd0cbe1af426f85fb005210a445088eb104e1304373872502d2182c225945f11e2095c17582950cb219a479e41698016173428e84610cce01147b5848f1a4d031e0148d490bda137c608835500a2011469f865f0d7a10a4406883123e205444788257036e06f417580c7001205a46a985c111ae472437486e709861d5c3e583a512021dea6a9c2950b9a17ec022800b04da354c6b186691e620d6c7924d639eba33847994d538d7a137c022802900162274260851d089611846934d4980a201143338d2c9a7f08fc12186691e2534b678e8d29891e346a693c5071ed934862838f3a9a37141c7904d139a260cfc1a08efc9a273c141aa8f169a1f01147a74c1185de3042681c15309862264402489f88c23c2a429c89f10a533d61a882ef04b133c61e182e499c31e5c62d4cc186a606ec8f84ca38ec6156262dc6690d013096334867c98230d3c0dd91e904b1302e3338484981319cc2434c018d4212aa586c53d08a21f843e449ed8b22068c2cd481f8b22166c40dc1a30ac1114629e83f18e2a14d21aec60b08d2016c228435b86ce0a4218dc60d27050c6641a87e6862b0d9c19442d3914220340a842718e424eb2137c5c50b86127422f80150909058e023816304d7007407042699a1a09a4198826e84d314441348d1304d634a42f7803d04c209c46dc82d31a4e1b1ca0b93fd1a1e346c1ac82970c22017416cc25704ee20d441542d389c204b41ae42719a521ef410a846f0abe4f8469384e11ae109ae20881e51da509a6a0b8e6b007a17bc12c882910722144134826b1a0646f41308d0f06b20a5c138831d0b721aec36082771a4e01749fe8d1a84e3092c1308005025a09dc69386050c1a10c43638d2d0be619a42f0426b84c20ee4135835904df505c687426b86360c642df800705b109a628285171a4e34a4360812d09160c7c1dc8db8838f35fc04381c709be37f401e85ef04d209bc1358d0d19ea344c735833d02520964414882f10a2202c0a981bf07ce34a418f84ff0d82349a135c2d304d60cdc19e8d5284d737e416985ef007a137c13084131bda20a44178899101609c41ac8d430252054ca0a826a85a717bc01e8d491c520d3c6f6882f1016206c0df881e84e31044106821508260c52137c5ef007a137c208820d042a104c16989ed04de38a46ec8e491bda20bc416880b11ae09c418acb0d182207b42c783e9183d09c67148d4909be0fc418a8e3923e21af413843159c52352418a8e291a92137c0aa841307d20d6a1f8c411175d0c560df831486b70e349af86ea84df17bc01e84df04c2104420a83f11aee3a1465181291bda20bc4058153036206fc0dc81b5161a0d6c1f38c0104de03b44118c2511824aca1f8cd431bf204a435f85ef007a0fc46f649ed85a617bc01e8d0d19ea344c7358d310252096435f83f1905220bc41688511016235c18f88b304e30fc437442699bfa071c6bf808704d235a426f82d304e220b446b882f101617bc01e84110826350c202840703621dcc0a981291c92389455a87250dd5207e2848e3c9037137c0a9812b09f238e2138c5ef007a3384130426b89be13e42848e631cce15cc76642699a0e35fc6fe81c709be021c6b482d31a8609c41358e3d04d2390c245946f1c6d09ae6b4826b1c3d135672b872c84d704a413086bf04d60a6c14c8e1b1d7232ea1ddc6b70cfd0c5627a8e3c85a7316c6a483551c91071e0e38dfc84e717b435f8257063a2144414427183ce0b4a135c0390bda09ac12b41c79a7e35fc0438261007a17bc0e38d0d19ea0cf409482731a0609c46878359052e095c41491bd10a20c742dc86bb0d8209dc693805300ba346c20884150a46118494185cd003a0b9a138c27109de13cc6948d310f2a39ba138c0871a1a09cc6818129067a17bc01e842304c210442098415182a308c601831504ce095c414883104e109ce094833d04e60d7613084110826105460a8c231db2300a139c129067a17bc01e84e909de13cc6938d291a621b1c1398d0f05ab1d2c92f427384c20d6414b8257105246f4428887b063a0c642df85b904e609dc16a805300ba346c291845d09aa125c29f854908fa34820e3c1c71a8613bc16981e71c290b4e208840485a308ac4f641c7838e3792135c411105e20b440588d702a6510c37441c7838e37c2134cd491c920d542f7803d0846098414d8257105e21dc21c890d08ca330447e8e32838f35a42f7803d0846098462d8d430252071c14d8d6304ae20a4417882d10a2202c43b88d702a624340d8822704d21afc37486e7063e161c3e5881e84d333c474788ce838f35a46a18c5b07c2071c6b48e1e838f04a42f7803d084609841208411082a1afc0e388f104ae3024134826b04ce302c16882d32481071e35f8129105220bc41688511016235c18e831f1166054437486e706b20d741dd82270b0e1f2c0e3873111de206a76cc2d504dd316e19f833d1aed09be2f7803d08460904133826f23f530262088413082a316c60482cf17853b360968ecc9da71e542044ecd8d82130a69fcdf91afe021c10682151a7e34340f483371cd6)) (q (ReplayFast.packedGroup 6 0x56a307cd6f0c1e142c78950fb825a0c7a750cea110e53ff63068059054209d27b6c5e924093d762f482549c5307942d385171c513d4633482e49e7718343058f359af6118c6cd4e9b84721f6c935841e9c93141c72449038b4e144c69789028c1f35bc6b380c3041e085c74d81e91e6a141c3074e9b9d363cd62468d5a9d37169c28385929adf3a6c6b74d618b5216ac306860b1a7a118c6b04ee589ee3b9274dce9b1e0b143c7894e9b9d3612447824f338b5216ac306860b1b92118c7554f318bce11ac153863e9e0b123c7484ee78b5216ac306860b1b8a118c7464ee180823b5e1598ecd80c60262763c5a90b56374c2318ec09d373b1c789850f091a3a6a027c04f08793ade2d485ab0c1a182c6e684631d6d35be6b7848f1acd3b2e2f4803504b13af62a08ecc9d431fa431c4e478d92390e099832a9bb30ae497b4d758c0234fe02191b88907169c2d5848288f311e478985091a7e3b826a4c5a70f22165a69fcd211d42122c69f4903a87e083c10b85a70a32240a697c7950b2111e62d485a71dce3484750877d0bd63b2c245848d1dc234bc23c8dd90b2616440d881e30ee635d401d8d4919de3b5c218923f2516391c35d8e4299df1af46a991f088f33484750877d1d961234697848b1dc23b9c2f585a909be3ccc6ba8d4909ea3b5c35e8f051e6635d46908ea10efa3b2c2458ee11e6233bc27a8ed702563b9c35e803109be17ac21188e511d223ac44c8877098610e423c84671d793cce6908ea10efa3b2c245850b1dc13cc66908ea10efa3b2c2d5848d1a5e3c9608d84ac9e43012ca204d218b5634842564f1d8b52141c29a4f1989be14d278bc4df1e2716a429a4eff8eaa14ea75eceff1d793c3e11987d30b5e3c3694f87309e17169c8f886e91bcb06c46f24f09914e2082783c50b251d3c1664f86e69e0313ec4804eff8b5216ac231845d1ba2014c12080089dfb01949234dd989e6139c6ec8d749de313dc2d385a91dcb135c9458ed98b8e516a769c74b251d3a3e2d485ab0b813a163f588749c5b170c7164d4986aa3522735c5fb25ad390e1a085a72666390c2c885931d421dcc0d885eb0dd24af44594e678f2238de2848e369cc71e442d385170b21392610782170b4e164c30781e89c8716a42d384df09e613ac7508ed7087a003c26b4e3d8bf638e6283843a8a07140c4804e378b4e1642719c5a70b5602fc33984889c531e542ca4e258d920caa6f6c7950b2d37963b985969bb3240476b4db980a24712077c0ef01e21f8a6d8c8ef0e6136769a287769aef18049324d718b52169c47f4d69809e143c0b04d638b5214ea6a9d2bd0dd13526a128db09a7f1df47654d2d81e64d92026c04d04c534a668785ae9a4f03cc34592349a43088410785fb27ce346e96b81209a1f4b9c3554779a68a1de22d8c8790ff216c472848d191ae2342678c5fd248532c63928536920316a42d3890099571b1c945490383d2164a480c13509ad23fe218923e91f71e5c0f2859491e30d5412b48618b52327a2d8c8730fd221e43fc88710fca182c1ae805b0c7a0224343822f0b6120f668f84631a0120e6285860e8efb169c2d5877b8cce1202307c5a70f2e16422e0c06508b9151e3e6877c899b1dbc0d683dc878343ec266426d9eee3ff42468ff8836f092412382c2836701bc97641698fbe4822063c04500a2013c007800d096e4c3468780c702d23bf465a8cb10366344c1a68f190a0e09b4192832b036e3c74242849d093e09c49b387510a7509b679084b72786121c2478f1c83670144022804f1dfa04ac35e84df005200340db8f1d090e14fc26188a1101a06ca0dbc051008a34a20d9d1f1037a346a0b4cd0f0d7a4c3426f8029047e17b40b485c106aa30440db831104da0bac4788829105e20b441c88991016235c26191f10dd21b9c0d981bd0f961d5c3bd890311f6218442e8d9d0a8d09b60db802902d2343c98684df0b820d5406386bd0bf6012c022804f001a183c136880b23e2348417283c30a0e3bc2136c5ed11d209b20dbc02902d2343c2f6930d09be17041aa80c70d7a17ec022800d036e0bac1e0860f86aa17b435e81bd02a61a04405877311d21ba21e0c4df107a348417283b7063e2144472826c836f00a42f684df18220d5411f86bd008a23c447f8829105e20b48de88511132202c46b84c3098247c437486e70b4205b40db81b3037a1d5c3e58709107a0c7c18e839323c6061c407885510ba228c3f788c727720f0429082f90c1e0a6c44fc05d04e920f62838f508b83013c0228f0282d304ac02780451a1e4c34063816906a23c24006812d1e0a32bc655800f096e112c3cb878f1e1e123c786848727860cac9b3849f0909112e2fd8680874b1adc33c4169801a013c02285fb0d7a04ac0968f050bda00a40b48259105a235c26f85ed04db1ba43b9868082d30bbc1758f0919e23c02063d30d008a013c33380c702563c3424785071e1d031e9868d0f0cce175432f86bd09be0114028804f0052003c0058429018e3bf4786823f0bda02941d2882902d2344c1a8834b06560ca47848f07076e0f0c1b38f011dfe0bac9368255107a20ec13687ec874b173432f84291132230c3f184c10a3a112c44f416984b20bac3348f00818f4c34333804500a234b468785ed261a031c1a082450cbe1af426f802908520e9447888ff1052) (q (ReplayFast.packedGroup 6 0x21c444c84c30a86130443c87f9101a1d2c304859d029a15ac02b862b15b5023676980ee80af0234045822900ae0154784852081df182c306835f043a16a43e085ab013a181c76380ef247a351c79d851106622324231837d0a0745446de40ef8c16183404e86071d8e110c773846b006216d42dc818101de137c28484f908723adc301887110f204ac44c880d098615cc0a640ef8302182c30686071d8e0aa42218ee708d600c42da85bb0b7a169c2d58cab251e180c39284e9025610e45698acf15a221c443c887301de20343fc87e9029a022c32181910ad6015c3eb91ae88870d7c305860d0c0a36dc281809d0c0e3b1c28685ff11920d242218f3a91930d7c305860d0c1e48f46a3883d1e760cc41a18e3526ca39ea303c35f06960d3477f45039dae18146db835f0c1618343038ec70a1a1d2c2ff87010d9238d419e85028c0f0d7c305860d06aa140e4648f3a86bf182c30686050a060d7c7738db71b8e2d4465b86071daf3c146a34b51808a3b5a303c60b0c1a2d44763835f1dce182430385b50b7216a42ce85a7005a490c79d862d105220bc41688991016235c9558ee50c054aae09584eb0982054426186e70dd205b43938757267d490e306860b0a060d7c77386051b6e23264648dc69d9b06fc3ba8cee96a30d7c77385030a1a3b4a464c2ad231518b6153825686bf182c306862d06be137c27984e91d8e32ac301435f8a06182c306835f1d8e18a63a58d6286bf18b401d860b0c1a140c30285a90b5618a479d835f08d6116c65b8dc70572010c766435f8c5a00ec3148f3b0c16183428186090c0e16d42dc86050b5216ac96287270c560d7c22d8dc686bf00ec21c887511ae1ba496283810b5216742d58463055a490c4648857255638d41af836716a14aae01d843910e22144094831d27622dc2921c2ad0b4e1d5c5ae46298b6a16e4314462d8c16183428185b50b7248f46a38f3b1e0249ac01e86031d8e139c314c629258a10e4315932c8c5316d42dc86290c5a4faa904d3e904ad3bfe91e8f3a998b371c403c2b300c60d6a3fac7f5100d23a60f185928ae338d42318dbc8a071834305809d0b5233146b88571196e140c0168603025623a2301c5a90b56372c2318eb08a07140c6a345718f6616a43e086271dfe33146b8860b1d1e3ac42818d612412180c09585b90b5215c4414882f1132202c26181530ae614d42848eb68ae335c43058e8f1d624824301812b0c1a182c7478dc700c616d42d4853b0a6a1bdc37a85091d6e15c40a981bd107a00fc93280991e760a5412b45718b72201444c84c30ace15c462a52098c16183426f84e909d63b9ca018ec68c07180c01c8f3a8c071834305923d006600ec41e8ee70c064b5a662c60d0c16181410e87c106f6140c6b092431b8e331401c802d1e764aac66c4cc58c1a182c9218dc7043a1f041bd860524123cec66292ab855e4a32662c5031ac2182c306809d248638d409485a9196e23a629a81810c1618342da85b909be33140a88ee7101614344748ca51d8d490e3028db6a41318146db860d0c16027415285031ac208743e0837b0b5238d40949209196e3c64a2a52098c1a182c6e386050f8a08840318293061a38cc79987b30b521f04313853b0a6a1d54286850925563b9a6dbc5a90b56116a65bc5a90b5633642318cb68a0716a428189018a2214d2281c6270f6616a43e08efe813b16a42d58e5b08c636fa029ce411c76351c91e860f08f2169c30285bd0b7616d4306860b1e763b1c41e94511e66490c6e38dbd248e014c00a8065241232dc0179461105220bc3fb88770112042404e8db7015a1f8c0968dcb0a062404a438ee6813b011c3dd82170cd20b9404e81e107b5490e23c85a90b56118c3058e06907b16a42d5883c9c83351c099860f0f8a0884720836723564ddc2e7924307860c34149800b02b6078468552439a8e0d9c9bb860f0f76085c1ee8d0b24864e2a3f9d1bd0fe5482614d82a7196d39067208d47241238ec9a281330f761ecc10b804702b6078c0f083dd0f320cac9d6c5d50b8e1a029a2c60f2716342a936c03d1121490e0598047026609341b391ab0bb6009c13d83aa9e7716a42d58f3a9cc707840ad4e3b9a8e48f430785a71c7633fca2885191cc636846ca9195891636aa740c0b305c539063e28221061d38ee6a3926d1c764824731926b1cd20cc41a18e411d0204cc0f08511232938ee9368d470c1e342c71d93450b4e51447064e3ba48614449358e6506620d0c71d8e7f26cb04cc0f09194a4d71d2c935535f854e32fa9a2c5411a8e169c2888c750aee3202976d2ed06620d0c71552ed9c9e0cdc71352bd8ff221fa936cd4724da1464700526da4da1c946a3860f08f2169c6859451257a0a947318e190b4e51443a5848b1cc14af601e85e904ae20ac3f4863f1e66398c955c48b1d6d49b66a3926b8b52144429952438a0a2402920c5a70b5602d4244523da84a4822468c6e711a218ea91ac1e30b4e482e28585929a4b349490481e30b4e164c2858d24a413183c6854d1983ca057a28ac5151a3148160f0840ea3f70ca41ef51f7872e060c695d2eb083534963078d25284a33e2692cd25284a34aa692cd25091650948e38d189a4b1df4a128d24a3c713e465544ff89fe32aa8e2c1e50b2d37866f084631b6d183e3be860ea21f169c47d4d6f8266) (ReplayFast.packedGroup 6 0x36aa062cdf70e96031414a83b4818b37dc304803d06be11942f383850e9649ac6a38f17087221e44188257069e0cf406280ef199a4d8466140c58c1200f42f3835f08ca49ac6a38f17087221e4418825510e21654095823f0972109402d94530fc60314685460989720d7c23285e7070a18ac67f8d11247a02841568f17007632a421c887110f221cc3f287f90fd21822370c1bb02a518ae1af846500a6179c30780331e2e10e443987e910c218fa304c0530c7e18f43e8872502821b5c107821700b63944229817f27524a3c4798509117a07ac2d98aef0c0f051c5af45b1914623b22cad1e31c2512e68f184b91c25140e1a4825689730d7c23286271c76509425c85031cce36aa281c5a728a2122c6d044b98b4e5144a1284b900760d7c23285e71e2e10e443c880d10e222640958385054a4d7c2818153036235247068e191bee3af43a580ef81de37ca281c2a51bee0e143a580ef0b2912e601d835f08ca179c78b843910e61fa443c8831101a21c444c80c3070a014c2d3863f0c7a1c9435087d128a217e4281860309721b2437e87910c0e0d241a785b11c9e03bc6664607a32a3682301c5f924c21e4c2ea867a8a07169ca28812b02a6095c0d88da11a9236ac2818541288a49822cac33d1be5140e6d581bf1b1d12e625c8d85069e38aa25cc33d0672363a1c8c0a1197d0e161af8627070a183c6a38d011e02372c1c884b91a4237142328e3a8973374c27384e31b8a3c846e643918c4e0e146a3860f1a0248f46bd83911e02372c2f4823f06be109402984b91ba61af428185951b8a119430192c508721c944388f071132230c6e6865f248237247208ebd1b79165628793328a0712e46e98627070a351c3078d01247a35ec1c885e906be1ecc3e087551b7e4a3c15287290a1e3b8c6e244b9870a351c3078d01247a35ec1c885e906be49ac6df82a5097237142328603112112e61c28d470a22183c9998d008723011c1c88dd3067e0d446de8dc10266398a1c8c21d0f8249ac6df837d0662140a1c2c35f1e2e181c6908dc50bce1194403862b1ba6165435d839116e20e1439287010c0235ec1a48ed31b7d0e163038d211b8a179c78b835f08ca0e445b885950c56374c4038603087221cc3f486091b9616a42d393ff070a324425c8c94870b08743e0874b1b7e0df41c28c5c872318ac6e988071e2e0d7c6908dc508ca180c2f3843910e61fa410e87c1107a4a3c392874b27fe36fc1be8391182916563158dd3100e3c5c1af8d211b8a119430185e7087221cc3f4821d0f82165494787250e964ffc6df837d052a4f8c60a45959e2e0d7c6908dc508ca180c2f3843910e2226430386091b96130c4038879101a169c41e814d036215cc37085951b9920f63158dd3100e3c5c1af8d211b8a119430185e7087221cc3f4928f0e4a1d2c9ff839b1b7d1b8678b835f1a42371423286030bce10e443888990c0e18246e584c30c56374c2b987911b9918ae4038f1706be34846e284650c06179c21c887511ae18246e585a90d7a18ac3b98cb10dc118ae6908dc5100e169c2c8862b1b99201e78b835f1a42371423286030bce10e443987e910ea235c43c880d0c12372c02988071b9a14246e9883d06aa0d4c6bd8dc126161e5c14a8e890cfd20f635e8f0a900f34846e2862b89161df46e446099e2e0d7c7788dc50bce180c2328ef11b8a16a42d38431247e36f430484f91ba60d0435f8c9f258918267788dc50b52169c218923f1b7a14cc655928b0e4a374c35d83412589181e2d485a7025604a46e588ff1b79180e01d803d247a35ea077c2b301dd16f67348ce90b7700b4a3c457186a63b322a2c50d1e25150e3cb840e88c70ab498544438b5216ac79a435f8b5216ac70384631b7508a62ff9196828b117400591be81df0d9c1d640e7854e17a41a49455000a369a053c34d1bbd0276246877d1d5502362d58f2480af13ac37340538c0a1834305835f00a632dc77e8057247a351c79d80e7014e023419f809d24d63b1a073c6050c1a182c0298cb71dfa015c6a380e7013a181c46485111d8d039e77e8cc480af18343058053196e0d7c3028dc701ce3cec15792f70142171c763834d06a60d0404e8057014d039e19e8349014e201c04e40a1855e4f62046c35f06620ccc77f40578f8a08846e38e7b06ce0ca4193801707860c3414940538c4e110c773846b01de014c305860d011a3b1c2218ee708d600c41af86090b6a16e42ce85a709e60d0421c887110f221d444c880d0ff2235c0538d710c06028409584c1029a130c0d8819100ae18ac37087730aea165c75b40a18c1a182c0468ec706be0d040538d710c06110c773846b006216d4279843910e222642dc8145098605fc305860d08863b9c0468ec706be13cc1aa8f3b028a02840be859d0c1216e423580310b6a10e443888990682029c6b886030982148445488230a8a1df479940a78b5216ac2b840a188d600c42da843910e2182c30685bb0b7a01543f180e70142514c41e829525a90236077860b0c1a110c773846b006218242da85b90b7616f42d4859d0b5649ac6b0808d09be142427c84391d6e180c438812b1132130426185410a863ccc719822902fe05f429088a9104601543f180a71bc108a6306860b011a13e430185091d6e16e426f80ef24d6358409584431dce11ac01885b50872))))) (q (q (q (ReplayFast.packedGroup 6 0x14eca2fd41d0a79516e1fb8dbaa8b33a0417180b70241515646490a8a89f1f3499a544587460e64548544387ee3c22a20c4f70a5d50b61fe8b04a83b131c13845478f9615f41198546a7cb1b6c9f2541b8fb608c42be85af118221b49ce54118b1a4c228f0d1e10e594ff634884aca7e31f4c2d952d1819a2bfa626d2d125652c0e0bc837e8a8f31342a3414982922c0c57c4149828e05245d947f38fe63c3295ec0710589416613c82c29fc71f4c5cd490192023f8c82c908a9e47016ca0292bd011106260c48f22a7cb1ddc3d1872ca0b30d041aa9058a6734ce424d53e382d64b2a903c16d272e481c0c353e18b020ff46dd53d7871e3b329e8c3af05854e5e0b69396a76f05ac1b04d0f8c6208e468753a987e63c229d3c7d326d94e5e22387090a414db611993b2a6cb1f5c2d945ad8fae16b27f1c9011fd525364a68fe2918b11cc462536187ea3c229a2c60b1db94cfe02d8f011b2d4cb68e8817aa64f0f3c11153258e160e4c3984d0f8fae343c2d952e98f9e4152965c7db266934ae118814707ea34ac0c252c995260e0c54852c5872e0e345d652ab8fb64152950d3a70a794a2e3088454a4ff06b40d284daa4fb141c8e384f7205204ac8c4525f82f20df2928c83104a934662858d18a35f00f412b4f53802e0252788c02f007a3cda44fc611113d344e13c83ae83ef04ec8d74189849e344c788833d1ea506160c481f7030907160fe81c4a487487c5a1524190ae0d82634c45f02020c2260dc51d0a752b7629e853b09ea14ba560c1a50e092ace3ea9054870f0e1c1908c1b07262aca1c3c387073a0e24560438798d20e1c56e507b80d60a4282ac23126493f8e83d8fe30682415291fc0b501b948ee15c921aa3d306b41ef51e380de0a3a807c06b201d20ce3068ffd106618f2791cd131e453cee3ea82311e7510360d681a3081946c6036852b08c146be1e2832aa32f08cc385816b0fa616cc45c881110ae23bc8cb47f3805a1fca8cbc36103060d0439651958f961b6c396519180c601841bf51338fa644b611985b2a15b2ec41cb8a9681b7011c06d502d82d64cd2811c00b2019403e1b68290a01b02c40e780e09cc7215c9dc4893801a398a441c88311253db602d94529103111c97485211146220279dd3b127a2106a79ac38f15253cce1e482e49dcb1f4c7724db1883636c44334f0584623c12792c2391dc93c3696885b29e17111c2904f0984723c12783c219024136ee96c92271b753c163ed92fd1b753c0693f80889dff1a7425840db83c2036c0ad4ef183ce037a773c13909b93b9678685b29607052c5814ee38a1214f276bc74b0a793b3638587309d8f019493e48db91de236a75ec0f906113ade1d18ab29d570c0c34f4baf975e2f5e1fb83e317ad39a619083971549399e05980dc9cc7005404a4e51840e084c0904e41826e0ca25d7cbbd07d22eba3f9c0591ffa1fcc0444e3b823600fc06e4e35847607a2703cb4907ee2cd26fbc06508bd37b607c8de1847604826efc1290721374618182e09b9b0d34a164dcb84664942142c24d050932962f28ca484d3021c134457189ca15c2139c33f04e5304601a8c109b93179c7714da78692369a6e3c22f272d243e9eb890e993f184c64f483d827620f2316c5e90c59140e01c850281df179c0774169882205a2660c03319813716079936c9b83066c9934d01856e34026dfc3f9260d36f60178f6c86370a8418d490d884624326ddc7db232134960a08d249b5714149f04d7b8b4e46c21c2c3851ba135862038d5d881e06841ef439b89d60e6a6a4c549090d345e02081609a0317cc3a392a099df184c30a87c8874f0a5c19883a686c31c2c1b04ce9858217dc1644cc5816602bc1864cb78b5e225424d455d83461572658c06d08b932ae108820903d5134e00b817309a5327e33185f10bc1325630d845e992301a41114c29a76a2d4615493b695a308ec07b8222959f04a406242758c1a09d24a6c94d067e0cf4811494da01a0d548964901920244cc1aa900e92030cfc19e902c919311ac23390ac91230af491d426984d2345a430c261053232ea41ec217042a201e9b3832a8dc316ac07d82228c570924216862304bd18264a5894d0bc116f633980bf0b1a121a2cac6950bc1153e11687db1851151605e854f090d12e605982e4873700e41aa8cee87231afc18e414d86aa0d046c240ef88ca4b2a062c03923d2095a050c0a10a8a3802050c35f0bce119425c8595018a03bc0a682a50142363c67f860f006606ec78b812b068a4b22050c2a906be11942f38385247a3c5c01d812b0141053607780c50b2a12e41af84650bce0e141c8923d1e2e00ec09585bd014310e443c880d014233340a68ca8872303bc0628595097218241af84650bce3c5c01d812b087221e440688310a06363c67f814d868a1b82077c60907360e44062859509720d7c23285e700a63c5c01d812b087221e4439880d10621fa4281863f01de0532304c5a91202351a2dec03106be11942f38f171aba51e21cdc391018a0e042ca84b906be11942f3838500a648f40508f17007604ac21c887910e620343fc87e928f218fc654872524be16f40de814d829a0e740a94391818a0e141548391018a0a942ca84b906be11942f38cff0c1e00cc78b812b087221e440680ef029a0e6c0a940ef8b4e06c46f68cff037a) (ReplayFast.packedGroup 6 0x478e31191e2a713100c9c4554da1d2437c23290e0a133426414b904aaa97128c64a550b8d5e542aaa4c29b211d4c8e0b59322aa8f003c00b8098aa8b372487755438022006404c55418be219f2a90c18725d74bac20b550f80c6545a81bc03d006e3dd27c9d03705d20bbc7c952c3aa423dfa8bcd17922fd4a6e2f5803b09e64b0c3755213aa1e484c94d4f8f9f520a6c7c747f18fe243d2a9fd53f200a13b47fc553f89e213bc88147f1a07e0a6c848422b845637722d6c7d70fe216b2a9ec0f902412d9e30e828c8d4b1a94a7d4ae396ce0f9c571552397060e8c5424dddaa4653ea471c7d9046237744714eab8c3a3aaaa9dcf4121d20a8484755399d362f72a9bce9b16fd54d62f4846900b64832a99cb47071e2cdaa98ca7f07462d1aa97cb37168a29fc09e8b46a5e3186c251869e8d4b4bc4352552d95de54ae1fc8b44aa532cec1fc8ae6aa4f548c9825525a1d2437c2358f4096432c84a454ef59dea119477c5523a5e253da81bd03705da3e02a90d063091a419295bd2b71815547e248911aaa3b17eca45551b8bd6422aa8cc5070f313c9e1518f2696e304ac2748b709e5b139c9174f299e520a9414b8f2c9e533ca47af50a3854e0a6485155178c3a0a3a794c29b1e51545614d8edca52300c49175217a42e17b42f79102a14b1afc3744f4da5223d348528f14a5235454948902eaa2b0a9c14c9098aa273d341528f14aa23410c7b69040aa1f4a6c27584f321f909ae007826aa14b0a9c14d8f26a0631af43744f2ba0623da478d829b1e5540c68529069054240c2852c299054e4292a86cb6927694cbe116932eaa17184ca84c5f10cad541e86290f505d2412aa82c2710a753d1e8848f4d1e8e11947a25109a21211a423590f8aa070c0ca5b520d805e483412b431982560c62a80c03b09e648ba7b0c6d31ec153ce11694f2a9ff437c87084671e8150c62918534963b2c741fc83e717992c7657f83e516393cd6a188f351549510629e94410a7547861c991e0902f1f5c119881689af04e426b54fd84620e8c6d8c7091b615356008801f01c1409611c823115912546118895093fb53544fe501da04a139c80e54fb8fb2107aa7ccfa90e523eaaa6ac3a329a953de3ec86a8a427484c7ff52e78b5a4b9c35354f5a5fa488a7e7c4671f9d53ce3eb8816963f53cc58f83e516091a963ec86a4a9e70fe41f38bd2a4834a8c9209284952b0fe41f38a94a9e3157c26e4a7d847208c41158a7c899714f4265853aa9df1f6482a44cf8862133c38244938926223445b49fd93fa256272bce5727a90efe335849f090107f61b081fd077d395e72b9194a9db025416254eba3de09c202ec05d04ed53a6285853ca7cb219c9f28864a9cf0b2c1b682c4a4eb49d48ca48ed91da46529f8c23727e1539611c85b2a9c71b2428487008d5b1ab4a4751478db61cba7b0c13f09b5290e7b08467228d28fe51f83970732290a51fc321074628faa70c70b1e49537e034852ea9bb1c2c1c78db0a517017494554db807e0252792c7d51e4923e647c808aa1f71afc87d54d983de142c0f44c4d8f721efc62654d788ca365aa6ac38f1285534e232894c93fb0e344fe54d18a3614f2a67c5f90cf12b060d48ac0a99b1f6420d54cb85720abc1be54c982f214eaa63c24d02761c12a62c179075d530e1b382c4a9831b241944db18faa36c2a5fc61b08b53c1e1048f069643170c59051238672448aa5ed13b20260d0489044c98f7e14bc26484310b29466e8cd832107462502592c3e307ea0fdc5924c2787460e645554b218b8a1a7a58bcb21162e0f9c6134b2187ea0f8c59054b38f8e1ee43e287b1296552ee07d84aaa97302c40578222820f002c006810680d301a422f518181624602a5bc66d05c552d605d8222a9674a2414954b183920382a57c32b06fd52b63e5857d0b5d52ae1f98320a95315f46dd54a7802a117aa52c16706fd1326264852ea7671bc429e47f384664fc445c88ef0fa605ac9d987f302794a7e1c9929e903315ec40c54a38ac6146aa50c16d2595527e3c98702912b111c2d988952641476e00c845e9d9b476c766549d8f221a02a4dc249048e0b02a2dc57928b5526669f82c8838b051c1fa82270836219c4358811103a07128f0c16b0e16478275fc397064126be218842d04e226ba57ecafd1d7d25861fa896095fb0fd41f18afca92f4d845dc549586f60de40ba828ea9270fa45df5491a7c22bea920c1a905c520869208820a60752441bf44d587464e7436d84d4a53f08cc9f8929f0fa64c0aa48c21107bd523e023815aa91b198c33d4819844e16bc45c88b7102220640e2c1c50305522e331867c8b2b1a642ca548182f2520413854898026008407054878d261a5c33d54818da60dfaa3fc38326c14f5e31893d6a8fb10c421689af04e22682a3dc27907520b22a18c3a328611fce3f98ecc91ef09e447b5303a6da04f49818ecc937724ec49e85e0937326e44dd85e0936b26cc4da85e0a303074407044c9899214f2399c24b04923af2397c7330f3a1cba8b7c7090e613dae7b5918108d645ba93ac7a324e951e605b82e298fb322463e86dd187131362b082110a5d1c3e119816b189905be079816f0e1d51de0b690548dbf1b7c190547184ca0b0aa33c3fb074649329f2c8ef11ce4f922a3c6db0a8d4ce61d18f048e1f111c3879338a8c3)) (q (ReplayFast.packedGroup 6 0x416e19c835320b558f61f48dbaac771f242a89632ac6f1e34b1b56398bf24c9ab1bc7850f9158d624e8c0aac67564426d4107894a041ab18c5230a3558be3c38e2cac5b1f743aa86f50a6958ae30f871528912e3e2be8577171d57762a8851a9fc33f84aee56298cc619943e453ab82d60e4c9d54cb781e61a2c65b532b8bde4caa993d26f0bc219a4186437186e24c9ab13c6630cd24beab12c56b1b75588e5a28adf27c22d22b10c88f2641587e36384da8de71bb437985e0a65700f49958438ac3b4da446c561b87fa503ab0cc7210761585e17182df0ce20f6ab0ac2b927b158463349610863f1afc18f5613998a03820dac1b5024e054ab08cf5105c202dc187526d8bde49b2b07c791299d583607c830e8087025402182c294c319a425c431d8d7e0cd418e4a3d94c25834529808514795836041808114fd298659d8a6100fe2a5a581c7211605582e86d833d20095776aee9074abff1db41ef44d78272152427a84d72bfe149c2ea960a8977016c21487e50fc612eca0252d1a5a22982b05c54504455826337854d090d581e24e9596ac0b192c38856038b9e171c329560184de12748dd800b001a479c22f55ff8a92136aafec33f06a20d548045011a0220cf41a79128a023406419b9010abf709e418748419082042aa75d4eb23f957e62e285d50e0550fe0f6943f03d1503e592940eaaef10441068215080a55dc20343a58be20e92a14c411285144861899120a6df16a49b755f7866a0c82196d367065957d626f815f2ac557ce2e38678abe317e433e42d181a20b42a15c5fd0595340e35e812b285533d62f68cf483f308ec0f64111825630441a785b71a05042e08581f9022157be0b58822abdb0a74150873087df0d0482641fd87de07f2a5ac2df016e52d2af5c29705323d02793cf27211d57a67168658abcf0ed41be55e58cce121a67dc6490c9e1782134c26919f54cb69968222abc717642e58680abc31edc29755df8ba6172c32955dd849e3f84895833d203d546e2f3951aabb717642e58678abb317342e28652abaf1c5c1bd55d5a6a607a2ae9c01d001a056aae8c60d0c79573e208820d042a50842038405284a55daae6c49d1126302aa2ec5f128b9572e8e88d16948308c411a8a4082df1a2c0b755c98716099c84741c183823ddc0df8f9c863b18341ac829f0c7e23348de885104ee001418e55c78486028c3f141ab8b5216ac0d552098bda482481853e58f9e0e649f2924c91db04ac27583898d7a130a0fec38906261c2c3ac88ed10aa21740fe55c5a712068493c81ed008e301a377c6f70dde1782ae1c4150d361f220d5c61708b5069e0d581a6ab4b00fcad255c18bf21bea362c6c50d8e1572adfc1ad0ede0f6aadec6172891069e0d38026ab77086429755b98426158298fc1ad263d1d9e3b3876b0bc156de2f684e30eea0d4481852dd8bd64b72adac667017a121a0aec0110046057230ac6150e321782ad9c4f7261956c62d285a1015a198423e55af8b9a19f2ad6c34d194956ae1aa862c8a031404949439182520d641c852dd89ce10e496e95a98b42168c35e84bcab4f078c95f55a5816a009a226c5a50b461132ad1c2a50a05568696e959f8b42168c09584beaaab016c2274a718526173c1934521a6ca29c4290482181e65552092c127024a04a4410559d88261c5c3e4559b8e0e1efc1b18265061d302605f8c08ab3312a407c91dd2b2f01bcacb51998c9619142f050cd8e2a1d52865c011003e0372805d19905253f867f08355067e402a79bd0cb219a11a479b4a49ab3229740688a48ab3303340678af8a5a3033c96855978c46117aacacbe317621b6c5f0538187964e027f0cfe10682414aac9c69323ba562eac5830a98fb4d9c19346d998fa1b6461786db18f54fb62f693ec8dbf005407e829123b91b6636c86deab231b3c36587c8ab1f1c643e486cf0a5d56361aa80c489fb13f4986558b81fa0b92ac4c2bb02c9561e36286c30f915616159809aab071d941ef524f846a493a970c0f325c1560643588bd277555fe2f88652aafb1f64aac47118e261c442f053bf8fc24ae438886ed0ea9043e11a93bf021d55ee1d19222aaf308ec71a95778f2e07aaabac1eb0186071a695c3971a551b7636e86d918715526aa49099a1320a9414f902eaae71a1c48255718c3e1f228c6ccef0ca5453e9e9918c9487290c8a754bf83660c3c34e94be93033d1c4c0556f8c622d82ab6c0110032025aab5c235083946361f18c6ea30f461c8c7854123195556345936b2aaa0bfaab4d3bf0219559eab38bb307c62f42ab3c3f307ca308a8edc5d323b555961f983fb1871269e4d389a9004d01a62e78068aac754fc87f911d09e64002ab0c4ef21f9518e2e19462aa9343a4aa4903c9cbb397470d555fa1fe4454274900085b30e5c1c682d88ef30fdc3e78779273955763378480aab71f54aacc23929e9555e325864504bd555644b884e9a4f349c97c40a1814211e2482c7d9120a10620aac5ef09d204aca00414f82aa00040a7545d8c2e195a129d45d04a534a63eb822d1a51554e3098db2838306f40e08ff6aaa318d4353554f9f520bac8625111a2023ea42469110873717b41cd4eab8cda3aaaa8ec6b12a394ede1c993b6a9031c84a4053218d164c826e8c66d1ba1134e38c84d28c5b00bc31654118ec6504292fc72124bd) (q (ReplayFast.packedGroup 6 0x21bc04089d8830759044ee40e581ca0e34078c39713a50396216843104e20e34118839f072e0394b20820107021724215801313c225ec4ee827901e246e416182c10c4e01c44ec84471102425482190f90e1a00f42f782d881cb10c4217931f070204f421689d304e21c5c39780e5138224944f184d501e62774254818313d225944f3962d0ace34a2397c0e9138103964f7872f13820394a07875c8e5f1cbc4f3475d81e62772397c92513d207fc218842f263e1cbc4e5856925b222d445588b10ad24b6445d88dd08e2271ca7b868519451cbe218842f263e1a244f1856926a11cb638b837c8c5f009400d80210026269a2efd13f1f7110663db879885a306442b983f905a108be11791e0872727a434389dc86c33efc2458fc0863f08c4a7d4197846e4fc406788bb0ffe4d3a0c1d6412c8904f629e813d1466060c8cd8f08830704f42ed85c90bae17444dc94ab027b060c60d8419146a1dcc26f842d086214ec13883610eba44cc45a88ab027a065c08484a90e5e205489988b911de215c3e9842b085a10c41c9870b232e4c949db872d0c5e11a423586bf0dd245c4472889927ed065e89988b911de215c46082330fbe10b421882710fa6167c3b984df0fe605ac1c9936d232e13241208059005a12b49db9325072616a4210940f0d22177c072821f0f921c1caf7872d024a1afc2f286e911ca21443f18197063d1fce4f98081124d04f620c8183085a10c429d827106c21d7442c913311761ffc09e87f3124e12b4b20886f13851fce51a813d13ee10bc25489f50ace11c47b7858f0fe5216689988b5115628d400d801300e2025409e84a9102b27dc4fa85671b8227c451687f3a67226841fc89668ebb106451a8183085a10c429d82710eb91eae8dc82c48ebb250c4a78567071e3a6a397c949226622d444788b911de1f4c4a489f3141a05ac1c9870b26da4c9409e84c92bda00b43f98f232641177e216842f08621edc3dc95fc86c30d8421684310a7609c40c189fd085a10c413887d30856539445c88ef0bbe1b5c28d81410e5e250c4aa93d712911cbe11c842d086209c43e98f0d02ce05ac29796570e0e3c922efc72d0e5e1c2cb2b44c984663c321b0c42d086214ec13881830832177c2e4858f095612d4b2984c902ce08441b094891e0d0d862ed802506521a142b180710f2e16b494289fd12aa2c5c955419b8bce03bc30592668307306c20c842d086224bc513827113f2254c1c98361033628dc51896490eba25ac0c1881511e61cc43188a168307254c113842d086209c44fc816b1476060a3aec9f9146a28ac2d0892f0bb600944f383292712281c3ae83130f5621649db419b846212a450f839302d628d451585a112de21549d88265255e273c07987ef0322066c4b59645140d25be497880f0306371c5038a3b13ce0f8c4b74dc7945a25ac51dc14713cd28b62c7840314590d864a9842d086209c44fc839302d628d45158931045e0d844078dc7142d0d86498912f0b4221543f78a3b06c2066c1889389140d46562c7851a994710b4217964e947725ac4988191225e1fba51ac589194528b63ef802100261d940d087990a2207c40fc80dc92df08c43ea839d085610c420d91f710ce21ac0a088ef117a1cb436b851b0ac6163c96c896a92b3176c012832912ce4e244f8460988ca3fe220cc419137a10644f78a3b12b60e7448c85db0b921bf421584310faa08c41f9841b23ee21ac0a088bd0a36158c96c8a3489ab1a2434589e90952277220cd19b09aa106419089410462519c43588bd13ce4b642b493e113c64dcc4b244198f9e466cb2c85c90bb61bf420c8959273a21ac45e860912de4dcc5198a2d0ad24b62304c0250856004c21881b1038a056ca5144198f9e51f4304919511ea21b420c46098bb617242eb85d1085a10c4384870b0c1209c44a1547d84624f9226ac7cf0bb617242eb85d1133a24f44dc947d09a9596e85d903d05d63e6aa56c233295959661fb83fb133956067a389d8a49f1f34ac0924e912b1a2c44a53738b164dca497c42d08621c24385892e944b168c2d08a249ed710ac216842f1ed544be07580e9225d51f6384870b28f90c7e38593b7063e1cb248cc42d086205b40b58918acaf27ec31889f29a53189c69456558fb61f3c51a5653885a10bcb28c4ab096a593e07d84a6ac9b1f3c087564b888e4c82b24c6870d1244be50f9641139d44ae24691689f5f44bc7d7848d2255591e10b87c8a35f17bc8d743798e2e0de2b0dc1a107ad13162d185a109890e9e39283a6a6b30024445847c964b08fc01a80a526b125864b0899c9453586c59249ff9312111c4c246118bde095202ec61100b924664ff8271145116062b185810ad224624e1c93f027a270ab22c0210bae0b8c98d55fdab76129a808d5fd202128561b78290940310bc2188a01263e2852497c9f904e2289a2bdc57b0aca246648c9373125d28deb228a330fae28dab22c7d10fa628c2b21d0d7223a0cfc8244ca3885e10c465150b9a1723e64175903aac831a74216842f020a129ab1fc211041207b2a07c42d085e1a442534977a81e25da9b9c1a326e5508e2e485d70cf9473608291cca2cf45742469166a71b4e3490f540f87e625ea82dc71706f24aeca4a4b0997f22ffc9f08b08964b503c59294229fb73f6c1a890109fb7416c7f6833b1fb5) (ReplayFast.packedGroup 6 0x44f2009c62f085604f400d84210ca210b4884807b004201cc00989d302d64b2c4f34013804201cc00989a1275227e2009c07b0462176c0108025065201cc03a881110ce4f5400983f30321004e03d823100ea203c42a816b040204f400d84210ca2172400991b900e641543ce933106c5080603d802100e6176c2e485d70ba208044f389f9136a0fcc11892eb00e910864f4802113f6176c012832900e628c4784947f07ee0f8c4b68a392712282a17fcfe129a6240217ec23b29b1080603d8071004201cc3ed8f09205a372c4e981470eba0f8c4ac419192c20f8c4de9389134901ee4a989410042250c2ed8025065201cc784947f07ee0f8c49b895b2712251203ac0731159006e17e807b084201d400d80210ba20a4409e842b002610b417f8201012e0642100c01b0ba20a4425492af085e08044fc442f8862099c21744318402273a217c201139e01cc09e842d0862287c970884d1022215c9dc8a270e2a14bc4a981670462061a17fc9f3125212a49578a0d138a03cc345826705fe48cc43188bf142d0bf62e485d10cae286400d842b002610b417e41918ffa01cc7a0407b80ea01ec0848191142d01ee009801b0212025c21080210ba20a44217807b027910be009801b0212025c2c0442180ea00844be893902d601cc965898e840301cc3e9407b8b92004c3a980e31e9901d60108073085610b410080750af601ec210913d0d6e1c32210c01b0ba20a449578421109e01c426a842d095201cc09e842b08ce11a48a287471076290a210c073085610b48508467213d01ee00d85d105224abc4c189f32b92271203ac201003600842e88291027a10b43a587530fe628644c1894913e64abc03d8075138a099c84a8a19255e27142548a0d004227cc13389130856108421790a90bca114a217c02113e6099c09e87250bb6009421784310bd6114c85990af0d7a139c238922f14020c4c194909c88a7099c039813d0e4a182c31c88cd25c21f944268e6308a5108609e8725084210ac2178431216242d485b90ab08e611d430585e70c72233425d88c28fe704f43a9874b003600842e8829100e610ac21684310fe612a495787ff109e24e44c2898f12fa25e40b789890a62261c21a8577102a1c3c2349178909f021449f8267128520ee039813d127227fc4c7897d0a62261c2bb84eb0e1d2056038813d0ea610b400d80210ba20a4421587ff04821d2c392842108623dac8b8917322ea1af4150860d0bca2614462863a8fff51544648469214d1fce4aa80851321008609e80210ffe1d4c216807108563d1c317c07313b2285c9d4862e84031fcc49c820112911ffe3ff842d086209c40398a171292528450947ff827a008421683a90026006c04c842b0ffb1d4c7a347f38fe624a403f89828fe70214040891c8fa71f6caac457b93222554039801b0b9210ac2e88013085a286404c8657010a1cbc7ab42018106245a010c021040215ea2c0c42d085601cca7f457b8026006c04c8073085610b4a7f89a8840300842168073003610ac0098099040253fc95a8073027a1c9421584311306439486f8f41207a43ac01882510d7a3cb2100c13d0e8e004c00d8099256a01cc9da898f127225dc7824021827a1c5c03985c90042175c00982010fa619449a082e30af646e4165811b2cb515ee3f9813d0e2e0b644988073027a3a6c2b185810af624d437a892a8fe701cc11a87f30fb653d23f9c13d0e2e1944216843104e201cc09e8953225e285cb1680812caa043a3e9ca31040201cc9d489e8840308044db475d80e64b2c78483f712311cbe7ac84651ebd1c36039842d0d57119c235914c840304f438b93410ca2172400989af040224f40b68231133201cc0388187101e223c35584a9135a592c4d446ab8036004c04a44d580e610ac2168431229245042338f5a892f1adc7a3407380e6176c2e485d70ba226ec039895304724bfc1f9894087271a84a1142fd81323d1a100d1b90595064649482350fb616cc0c888bb141a1ffcb20886f138901ce0398231072e279c4eb820113390b663f086510ea908061f292fe832b433429a419181d646d20c1d5eb1e4d03c63dc879881cb11ac8674073871a01cc078407980f216ca039c0e5072e0e7c1188431085e4c7c1c08073124a278c4bd81830952328c4f4868513ce159c9a84183885a10c413889e1027a1c5c2e4801313ba060c13c934113d246e416182c10c4e01c44ec844711064bca0c1c9dd085a10c413889e1046227044f387db112a276203cc8b5111e3712039c0e5072e0e7c1c0818300e6125c084813d0e2e10b421882710036004c4f0897b268227a41c987d900f223843558627012a51ec09e4079912e4bcc4ec4073830603941cb89c100e61f6c4f34073886210bc98f842d04e228944f0816d13c60b640c88195033225940398d2d109e22f41004073876e0b3498d807311760802039c9ef0d16244421087ff13ce4dec927926910de20ec03980790fd90b6611887ef116a08069dd89e6830703941cb839f0702060c4bd8431085e4c7c2168271144a08c44e089e113ba05b416c818b0fde1ff410042d9827a0bf410c872d04ca042426a82d9109d135609e801b0856004c21682ff0d1227a432880952b010bf6216842f281e129c4f486850f721f6416c884f10d60bf4ab582cd07c20f7216cc8010403)))) (q (q (ReplayFast.packedGroup 6 0x258e01c951492c31d1c947495b8ea60ed24acc77b1cf9255e47f8e1292ab01641af49539db60d546d2414d829a35e469c833f1a9905360a68e4b067a36d24a8c5d50b8e19f24a7c5ab095525262fd867c926725242d585a712661204706494b80b2016c1af49498916251e6908e00928b2e6436d8b969287002c65049338cce38342478d0b0b8a4b5c49949378bca17a46da493389163802496c6bd0d7e248e74b8d711c61246e26d86c70ebe1e6248ac57d1d3521362a695dc89ab08c417894dd02d6099431392bd09a91dde3e693368087010c04d4475869a06046814183825613a42604097835a1dbc26683db017e485498f40198032248c00c80970fb6279204bc99b097603a400f83e12631006600c86b70a25006600c956d048e09247a689371319006628982470492006432884748033025c1d780190022250a04bc249049a2c0c3bb801f07c200641238011012a0b143138097128e286ca7e8a10812f025c00f83e1030624cc48a94fd1259060e00f83e1030602044ab894b046a36c23bbc01900220e044a145dd9b7a20a441591bd0fd20c6c1ab893e8ba73dec7cc833f1f550be60b5884a830709341238940827b43ac81e833f21a1025e00f85dd012e0be493040978032004409e8097109a060c3a485d2827b246c36b801f07c225144ca87cf2ad6219447387770eae1d644c5813d12fd25163c9801e92870254a4d42f98032091c12480110e961d1c17c4183848e09240c183952079250678a937f1e7d24fea03863e828f09341238147127b40147f9833f1fb124e62be92a4926f4c4c00f447588ea0b1249ac215041a55d2498c5f9293d19ce0368c90817f02fc33982e28d0f1a1ca93492fa0d60d04828492b8206009a494c3f92549249e06b8e34924b4e7c09046438256130a058c0b1296119063df87b10ea9094e11f82528b6b190c2da86408c37186cab849218732395a009c013264d247e00996388de7004c379491d8026581248cc01319f51bbe00986ee922f004cad2476780261d9a30ac0130c29069e00981a69227004caea49118026315a483c01326a523ce009955691c3004c9df471180261c42464c0132331231e0098ac0918b004c99d48bf8026531a2cac0130b2922ee0098c9e9163004c9e548ad80264f02455c0132441228e009926e850b004c14248978026314a441c01325711a36009868c9103004c561486f8026241a430c0132491217e00991de90b3004c91b41f3802607ca12fc01304bd213e00991b28d07004c341470580261c12013c013004d178600985e08d9f1b3c2a584dc87df0fbc81d484d848e09247a682952a8510268ec8408909708c4a90484987662424b2d483b842a591a2e9c5cb0ba6196240ac235083d200e1f08fda8fff5094abb47fd8be6554a242c4851e511fce0388c288c2300f4308479d90c235fa3cdc6932bf51db601a8cf48d4b17bca8d462f8bd2568a2ecc50d288d175e11c8a408ba302cc9c041c5872e07122d8c4691e4513561d18ab2890b0a8c851441d854e54d2178c38d1e750a761ce9196840b060c817903d053a3c520fad5e3003e0f8425d81f5040a0b3c98089b2840b09349c4801f07c24c0450241f5852a00641238249049600440fa9035211a0a6404b8f2e83eb09349c4801f07c212ec254820503ea0bc469389aa85e309349c484a9040a07d412882f083eb007c1f084bb140a28741ca8d2d109648cc42f8863083a105c3cd81f485e3007c1f082f0840b007c1f084bb13ca349c4ed401f8976092c2d884d526e2144c2d8801f095226cc48f823725fd007eaf182050bb2007c24294110b6226ac4d8847121e11356126824b2bc64a8c2e889a30b62432c26a45d1849a092caf192a3140a12ec126824b2bc64a8c2e88a090d1216c411c95268ba3093412595e3254616c4102801f0bb212a450284852822280c2b392a48b6316c41f283e3133516c6126824b2bc64a8c4d183f313a90ef67c882e91ef50c4e067880285f7189c35242f9812a0b1a102c62f049a092caf192a3097609243b689a312be26cc0c7822d0b62175c84883bd05f60be41898205133d0c4e189899a8b63093412595e3254616c2102c59f049a09243ed92f910d6218c10285d1118d1db6126824b2bc64a8c2d894d509a91d76581853a8e1b1a243eb925310921aa2317c24d0496578c95185b12179176e1f183832241175e12690d28ba31c1ca52441d883a4be44a845b38f9a16ca2e4d583080916c62d8895f07ce268a2d8c3e507f225a22c0c2470b9609242e986570ea60b0225dc4bb0af71ccc12493690496484425744bb8976144e2ec85cb0cf912ee25d8513124208d497f89cc8a27273425d801f0bb24a942bf857d0ace258c4e889c909521214a0844d5848e092c9c944bb932e0fcc4df413d835a04f224dc7d5021d111e223888f1146126c3d38f0a88eb004400c8094856f186415b928c88e7148c0d94453a2de16c49e444318e6e1d0c3e440d9a462046c8fc806100be0362217c513087910b635886b92b0d10ae30685e9053618fa210c5ef0bce412a1c9c7130c4908068d090f68383004c3b4876d233106460e09280827b0934125876f07bd04462b0855b0ec6166a03dc1bb022101d60bc872115b901ce2f88678804b00947b1846922bd009623384651ed100862f5843880270e4c009401b88d2) (ReplayFast.packedGroup 6 0x232c81887570711027e0048e01245e388a004c009041e027cac484790336179c050805326160a5410b846b121a21cc3f4893e8337027c0a2cdb91c010286107809f261616a41d4853a8013027c0048db90bfa46e400589331c321e5c7169247043a1a0432f820f2b12118c1c2824108f248ec10b8d251a8e028416a8cf319b2051466986bd0335087621184251d19085e04f84df2866027c69280a105aa16a42d382171c9623fc94e4217813e34946a382d509d613cc491414d92d611e20a2c5a90b4e330c47f8ce2813f00244998e191a32028410789331c32053404f81451b6a34e42758d630e4a1d4c23c8937042e38f46ca421780a616ac077846510e61fa46008638828b05141aa8d46828b0284711409f8142027c6a383551c45027e050814d085224cc70c85a90b5636d44b38d9b088634e40d58e8f09d604ac23c8cb5126e0a844a5802d013e21c44868d951b6e141c2e18144813f09043f1809f00a609048de88c30fc609d416b82f7108a35f2050c00912a6083a004c0091266386428480091da6083a028c9330a123862004c00900a236d4743834f05aa392c6bc81331266386428594130c1e34ca028c0510141038e01780590532022a050c0091b1e0d546aa89331c32183cad38d1480a300244998e1906a20d4c69c860f246a33fa004c2d512663864004805109fe35c4725405180a20b546f940518012083c3dd82170b4e16ac05083dd00a20aec2fb918b01c600340078049065638942ea8d331d4a12242468ece80a31eec10b80a107ba00244998e1904420874028842f1c45087691e803306be11e4692821d1db637bc6798ea5253a10a409582430146252c977890c86bf48ec10742218f76085c05083dd00120874a128d32843b083c4998e190d9218041af40a18012087441c8e230c020974685820f2c2a0a5471980a119be24cc70c848d1206334a050c0a108f2014c91e8e331296383405284270066099411087c5061e09043648e1302561f9c41a8824907356241074825a7060d5c194801d10890d7e7128327001e038c1d494e2801348f41a9835f1a2a08746ed824300110876024820f0f8a08848dc92d50b8a0ab41878e808013169c2d48d25107223fc10e923d06a60d7c68a8e7f02561af421484790bca014c4ac8827104a3334016894b001202b42418e7c904b169c2d4820f1a4a20e447f821d247a0d4c73f84eb0d7a10a423c82b923164bdc73a85c303363bf473d435f8b4e16a41078d25107223fc10e923d06a639fc09586bd085211e42f2805300660d7c6ed82430146256441287ed129648ec66649598b4e16ac330895886bf48f41a9835f1b7239d21afd23d06a638cc1af483985aa38ac1a98d4c843b17dc10782bb01c601248c5821d06a639d468a85a70b561dec1afc48d1cf908762fb820f0576038c0248d252316169c2d58d5b19f21dec2468d66841f083c10e8e7106be393c1a88353130d0d7e10785a70b560d7c41c8d8b24ca34443bd8e611b72123472a48399072083c10e8e710b4e24cc70c8355238a354241cc9330f2e38623cac01d05c90d7e2fe820f043a39c44998e191b160d5441c8d50843b083c16a8e271266386410e87c112c20284132837d22a20d7c4bc87950bf21b244998e1911d31424381435f841e0b5471386c90f8208744b080a104ca0df4194800f04c50b5616a8339066e0cec1af88e8930f48f46c548e99af234946da435f926638642d3923d1a8e183c28b88e919fd0b56107835f06820b5472786291d0d0b561af82d5041e0d0473889331c321e5471b497d8a12164216ac35f1266386416a83411c45254e49982d51c310d7e188835f130e351a47dc00b26790d7e1af8953247a363a1afcd55041e49ac727420f91f60d7c2fb820f05620972107c20f06be08741c087c106fa1d1c8d444b399e63a942338ec0841f0e043e0821d12fa09941be88fb06be17dc4488221041e0594932812123520b64259497d91f60d7c2fb816526c60ac46e9834d1a792556005828e86bf23ec23c8d25247a0d344c580a1070a3c5c1af821d0f8236e4752846501de21e43fc8955255a532c90d4955870225f44aa8cf29317262c3e083810f661d5410e826506fa46a24c5c8fb247a0ccc1a28265070224cc70c85a70a12262c6978e2a931718043e0821d06fa1b24194800f2371258649989611c3126263a39386930b142c68b48fb926638642d388fb130a26246da83471b1e0794905498991f626141a583431d0e261e49988391c3123ee47d89331c3202844b0c50912c123ee47d838112f224cc70c89850f2a14246a38349066636143648de6930b26146da834d1a7126161a4834b1af123ee1c087c1043a09941be89331c32169c4c2850b130e0d2c1a188fb1d0d261e4c289331c3236d41a3910f1b1d26161c089331c32454471492ed1b0a0cbc6c7498386824b024aac2a9005a022c2dd895492fb39c44be8d7892ff00bc151920892fb0604679497b92f600ec0188cae92f7356c0168cd292f325e44bd8d51068635524bdc349069e393a4bccd8b1a720d146c744b38b5612ca4bbc395072e2a124b7c04102b5254e4a98e87066e392a4b6c6190cad254e19f83511c5505362d385a9029a23fc4a98d6a92d716a43a9853a92d317b419f90a492cf1af435f8da51ae236124abc9571be52596318863515e5)) (q (ReplayFast.packedGroup 6 0x26b6109820b03d926ae1fd8c4693531edc3d68754934f0fec1fc8b2a83a307740e88144934b05a490c859081630474058428581f2105406b81a12712108c142880d0d06248a258d2e309612646234933e871317c433489908163011c1c480b11019268e0bd8144934317e4a4e499d825656324ccc5f9127e1a024cbd16508d63d924cad13b06aa404a49fc6770fbe10b43bf893e932319ec329c4150606186432982238e22088a4c7c9510651262e3c48488930f589c33e4983809603724bdc52b08b925e64498e3a92d7185c7534967851e18840b48e2c92c30d9ca2b495980b218346f44957869a41aa4a9c6650355253e2f895af0ca5252e13a8292928f130c06e468f8fc21d9433b8711029a087434788e0927f09d42f0493791260b2a499c5f90d01243e21180e087df243c1f7492f86920d34826492d95262a3c54b8a9902de2a722acc7670ab122fe05d88be924704dc0bd490f86aa582a478c5ed007223c2485caaf071a305a481c137028923fe82190c105d63e82465c433065115562aa883a91872fcc5f18be7175605bc5e541c1882207040a643d38b9e018c03080170756104c9de847b060e0f4c195479fa3de1e7c47f48b3869e0d4480248ab8352069401348978be250ea43ac479273d21866ae83d8907344cc913957a906b4eac2349324904f08ec211476ba02224bc7ef447f88fe1dacadc84a69033052c1cb87db07ea2062412c2db03524d341864821829a0024aa5480d80d6019c0a2480788d60a9c93641838d7a060a3f6c5e5236d1f9e1e781448f930d046ef47c589e622cc92e8020831b01040c647c18f821f1481384ed20351f1627084e3203d1f0680e902a8f7702ec0a24673a09a447c1538f4e871304741c44009801219ca30dc0090c35036600480d8885b00242164431801210c23d9c00918f91df600496288dd30024b1d4639801258ca314c0092c6d0dc600483708c1f002499646018012496a2fbc00923a916ae00494b4865b002419644d78012135a2d4c0092b85169e00495ca8b3b0024ac745158012201a27fc0092319130e00494b889670024ac844898012561a241c009201511ee004959c88f300245684463801233ba0b4c00902d1110e0048b0c886700249b3442f80124e42211c00927350e2600488aa8273002409c43858012225a1afc00918b10c1e004925685af002418342d58012242a13ac0092511099e004890e84870024922422380122182110c00923c9087600491f4841f002490e41ab8012475a0c6c00923a505fe00491d0829b00243e441458012088a04fcb512a25027600495911dcd023600481c923a5014e004867308bd014601a80331fb900260a28947001211e404685ab0b52014c2e08465013a347a004cd6300a21c944a38009126638642d4853509be142c27a809f1ad635e404686bd19f200dc917409f928e00ec4a38433013d02861338820811b0234029ccbf0142014c1c08009126638643d985a90f8200bc1518051029a3c4c26f850709ea14ec3928755035612cc2f693eb125a1af42338eb0829b3c4c028805301420a8c00489331c32137c285850724da356c752818100a602844a593c68143028465a8053126638646b1814d03023c7439280091b2a063423c81ab0e8e366c6da846712ce54020a6c0a11a7202840a0860f044233fa029c0a100a605fc6ca814d19fe183c0a0821c82ff0534050805319fe32d40bf80091ac61c943a9874b08f2183c6da846b12ce13cc948405382fe083c1218d63005e0024392875308f2014c153846b1db9090e0a689331c32090c30785151a8d090e0a681411c0208764998e491c31085e6dd8bb6841f05344998e19042e05041078e4919a5083e0a6820f1951085e0a6860f1951083e246877d19bd05360508009126638642d38f21042e32d466985ef007a0884657821d1e26142427a8cf319c604ac0a6882f105a202c46b820f02a5053610b89331c323c8466980a1196a05fc00491af26be053210ec9331c3213cc2748cf309fe338a10bc0a102fe08744b584791296014c4998e191e4200242d4822112f6351c121823f0bd218b410b8829105e20c444c8535084e24cc70c84df0a1213d47528e97125a04ac261882708f61fb2121c009126638642d38d950bce11ac12184df0a1213d44868db51b4a21e443a89670256203446b86e91bca054a121c009126638642d485a70a6e1644392874b0ee64a6c6da4221926648d470c418d801224cc70c8d950bce11ac5b88da509fe35c46da818d1b09087624189331c323c8405085ab19be3a446d0821708f21adc25542178bde00244a582a708d6483408485ef001216ac02982a70c5a20ac3f48e890961083e6f29030833700bc76e409f8b52169c711809f0d7e1af44ab417f999224cc70c85a90a6a14240bf418d8bd6260a0bfce71001224cc70c87b30b521f0427a850b0a7639946a885070e4a1d5435e8e55035654042338e5a8143014405087b30f8205143aa8d62828b1adc4a741258d7e0d646ef91cb2b5901462d480510a6902869858295057648f41568385028a11e42f3803b084609040298381001224cc70c859d197e252c23586291c4613cc010945310e221e443a8873237a226440687f911ae1fa413a831b011618fc31e868901d21c2c0bf817d0e4a1c9c092928f0fc6054c27a818d1c26) (q (ReplayFast.packedGroup 6 0x20f22a1c0d5039e035c4da429d83ce150a0fec11b03ef04641f081f71ca21ac462b86b70d72240ca1085fd1b7227e434086650efa14ec29487211e8e46e4562829d001e28945d5856307be07f262fce2d25ea305a4fccc5718d9240e0fb86b909521adc62b86b1058a0b2c29e88470a76565c72883af081e01d46318270908f09243c3827513f107de58c81f68b3b1dec4e741f78d7212a404781190f3631642ce82b3022e047c1d7853b02f22c0ca4081f68f3737549ca8d068b3b045c08f86b10d7212a4692808f02324bd40db82c304ca565c130864d050214ec66681790e42167413889b7028a053444192a1118e4962326c26504c20a4cb17894a8c2b024404788c50182216208cc3e1059a50bc1e4879b01864e2c2e882f3255e09e4421884710ae22f408c8615056a0e04735869301f21ae45959599029a059c7a3959b1576317c8998c608c2b1e6c08c8615284a0b2a30ac79b27164abc13d827d14c250bc125864d0c2a14ea08cd38b01f202cc33480910232240a3cdc79b1996348467f49f993f2220a67fc6b90d6219a4a17824b079651e40a68de1075e103c33b8a0699971e6c15992af1995338626f8442999719a4a3c83cb079250bc35c86b119951e6e692879b059612a42fe8db911b233841e0479b9a4e4abc15780f90f361a4c0488d250cd20f24a17824b0d725024acc811f1332051455a8c9f207a43ac868954d067e33fc5554d27811e349466f8b190585337e1e5942f0d721ac408f894b029a0dd466f4d258c8e3a9a690c0f90f360eba68fd4e7075d214e79f8f4f10a63d22089c1190225232621988c89a2b281c1bd4d1181763cca685d6190a75340e1e183270baa12e250bc489142d33fe1908c33253e304a30cc619058133ee05d82e499f317c46574cf582f22c0c0fbc1f702891cc63e887308227044c0bf870499e714ac2534c6d8f261e5c3c38c6c929b02d42534189929a3f840c48f6d129a3f84233818899df33a493282c08c3318642414ceb8efa19f20aac18102a91da618182c0841f083c3b446159456087430a872105260b7497a4853a1f6214c9fb4ce38a76497c55a4cdf908a0f24a1780f50289336647d937c99a71f7c38c814c999b0b0c8fe94689997053408f89f3028932462088091023e045c254853b2bc6324446380c1028a1dec4f9921899931ac40a64cc38fc2023c62c4cbf918a07aa65ac7930bf232be3be867a99534aec3aa87170525328e06a8910879719c41e54ca1909e0eba64fc137119532464638683028932263b791e898fb1df43b84c6d944a0532381c5f9085a1c0a635c4c301c130860d28145026e0f7a562c489270927d600a89f4943b14a429d47198c36118438c8882881b38b433286810bfa0b1424183cd879a103492c4a0da3fa06ca1e5c3cb05c1151e259928283fb07f46358c5f143a30ca0feca0d0a8e2b1455d81fd1595151e2a3823325b631b2506cc21141a2aaa5d5cbab1195318e27d8bf298b3282cb17845e98af083410f812098a7088c1d74c29a6c6171c7214c1785960b242fe8e9c98032cac26181ae97e708ec0f54be784ca09843c3878f201a2dc25d5c37306d60b225b8c27509052d46a3983288b33141c2cc4ad199d6082c5684b2b823a04540a24b0d99d639446f0823b15a351e42e68482959b1a4c17b84bb082a2b0e33a87df0cee1e1c560ca0702990c2e20a830b061a019c51b4a35946a3bd42358fce9363035c4d8440b8816165e2cd859709ea4c7a559d4c902892abe51d814c950b1f7423d4a4b84ce5522521c26b291d290617b84bb082a05341878a070c420a4251dc7210a7528e634982f7097610543f08711029928de13a8290946b3f247e584691de528ce1b68144946313bc3e04a2d8f8213cc8be4a2b8cca1da63b485e0853b321c14e8c88944f4dbc38e85e0853b30e4566829d18c523462ea82e488930bfc513906d20ea414c839844911a1289e51384651f16123483f4a27a0ee12347c14901a7de24047f0894d0b6a234c43b843901de40da0cac1950a792896228851b0a4a14ea50fc3cb080d28760fe8c8494371a4c17b84bb082a19dc1114a198bf6316a50bc4b30a3528565978dba94271bcc3204a118092399a506c75904664c3a505c61b08bd2826202840f0f1e232cac14a078e3e1c6c2f04a05834e157a4f4c7dd05ee12ec39c85a90de519be337814c920727a429d48bf917e240a501c03f1ccd280633289e293ff1e1c4f149fdac220c2a4fdc6690bc127e69b7853a93ef0d2c6e449f5803a05ea4f9c52d0a7527a617b84bb082a0b9434189e893e310bc0eb81cb13450f261e489ef81763d424f4c3c90289279e3c3878f029927961d789e38e7e1d440a649e1a7460b8a4eec5fd13b7589c34049d9a3fa14ea4ebcf55226a119c89b49d5a4be14ea4e9c211118e16aa4e8c77d0d01234635f88d0939f1c1445680c0939b37f4665846b1d05272e0ee853b2c6214f24e4cd5302a5271e3418cb0938b007c46383dc938700c42f3933e81cb3cdc4e180e51e71270e23284671e792706340875f0bc126fe3888754932f03440678a4a804b00944cb9158863b1ca42f2831c937b1df431486809377394471a49b98c4228524dbc26504c210cc1b9877d0bc104460888592936b09941308145109e120a4c3c5fd130d26c61488907109e05124d7c5310365) (ReplayFast.packedGroup 6 0x5149578375029931be02893a312124a34957884518dd318625480512746302ca0586b90ba20bcc0a68c6118b614ec390884898df0ec4b2d4c6d9f1e3dea631d11108ca3e84246910498c31e5c1e041c18e22070262fd04122060cfc86a4c1b8be257a2609c41102892eae7cf904105d642fa586d3f30ea901d603a853a8e6f269c0d087369593143437f495985422562559c25d04b6170c4aa4475805a11d2546c6710299282611d840e93f34c045bf49f78fa62dfa238c84b0fa62b22050c4710141274e2ff91ba85bf0b7c4fa85aa92f74c045cc4009801225ec0a249c7876a27524e1c41302f21c840a2899187aa0532487c413121d249e54083991519243e0bc87e723f9242e2bf8e9a908f43d47a1846b21d91e6e059824b022a04742549599108e0b8c00585cd08bd182681f90f51e860a9c30440b1895256643cd4051816217f49328050855f37f465d846b1c35014615784a900a202c42fe86b91b72315c8dc800b001a117c5058c0b1c5a1e141e04051816217f435b82af1b723d1c932805082332984334938b01661a04b098285255d014605885fd0d621ae415780510232394448591b928425594493927b1639242e72880b10bfa0464028801f284246e44dd800d163a21141af80f9255e09f4009490185020b32423c0b3281a271c487479b85c20b7c2e694a68e6f0fec1f28c6e8a9f3ea417690c4855f2c6405841fd9f523e7c2328fa08233014408c865121ea02c408486a1052a12a46dc90ed0bce07f4877959721220abc7a1846b00622562157c4a923fe34fa0fed0f50bce1c94084829508ca4ffc4e188cd11a63d0c3f28877055e046c8488f9d241e00dc28e8f1908710466058805102121a8414a84a91b7243b435b90f50bce1ac435c854f21de565c848860d03fa17f46dc8df9011e046c6fb8a0b0c3e04622a7c5e702120a5423289c31b2e3d0c46682af0fca424460d920e83fb3d0c018846b00b237a20bdc2e91e5e431c8608351083902c60fe86b71cd61e6c0bd82c500a2042435082950952565c7a380b12a0e1cdc1748846816305ec35b81fd1cd60b1425495971e8e1ae408e81150d621e6c13282610186014400f866914c24e2c05980b113325594142827d0cee007c12f88830f3210cc1af85631006062c619854f1621211e7a395071e22430479785e9267d1e6e35b817b058a014408486a1052a1e6c30448439fee0d5487b479b8952565a39bcf152086270c8204609a07e43d47a190ef0bd200bc4c843c99a92484a0fec17b00a2007c08486a1052a315c1de84a90d621adc35c8669058a565c0fe860908920f2439b8f470bf6112ca048223001a09f44224737963a55943b2867704ea088a304c4a92b2e1ae435b86b100a2007c14082cd08963d1cab241fda07e3e7487a90ef1e8617a4015899082f7046c0fe808f00a20ef42e886690c120ea415992af28f202fc422934b003a02ec3f0811f0d62502c0a2817b0e2a14c44d283c08c1307f432882c300a20d8c1de86690ba21f84392808f003e0a54254940b13321824acb92bb14361cdc8cf95650f36412c821846520811e6e1778fa91f3e37247d04737a07e43d487690f713ee43ba30acdd505d235fa23cd03d05d242ea1e4c3af07910ef69c983bd05de0bb481a43c980a20f220fec051003e046c08f81170d621ae40fe82b30ba211e429d8b0302f20514463883c8ba350bc3cd4479875e07f6028811b0d6e0b0c0fe827907932ad41b1d0dd1f360bbc81e41fd80a2046c35b82c304ca0984254959728161ae4358808f003e07f414082cd14761df40a6868106c614f4648853b283a49621b1c2c304ca098408b811f003e274c55942cd8cea19dc12f8ac083fb099413082931296170c31081199c5a1d8c4de877b078101460fe805102321f8416683a9055a4abca1085fd0d621ffc17991b9001a003c4ff884511963582166c2470fc21944164826504c217f435882f3029a11ec388962705990bce3c386650d010b3632882c90fc2193400a8283108a238462f41fd9632014608c865108f20b14132826104920b2c1d4838100a2030c3f083e102120a542548115023a1ac4735959703fa3d1c16683c90cd217440588d0305e62cac4cc814d19c2210c0b392170e0e062442b8363182511e608d805182321f84328805125ea1e6c30a8f071ca20b2c16286b10752193400b84791411185604780510f364bd408c87e10ca20f8425486b1023e502c08b8cc30c120e041d489ff080e578c2078423193e32243bd874b0c2a27c439b87d3190e320481293428e6f0bfc3e98ab118aa312c11893428c131f8432881b7058632a439b85438efa2662028d42f02321944358805105960b141d489ff081e11266f68b0c80a31ac41e4942f02321f84047811f022e051402883a905664abc1e58845029a0074206c71502f501461e48117285e047c0a2940b023212a4661808f11b219a412587e10ca21c9435082950586337c4cc819504fa09e4866921709be286c491860f02f6048c20781b1081a24047cd90df21d63fd486880510f89103690b954d05fe242c22480c5200618247fd41fd84ca098497a86b903ee1e1c20641f784ca09844a5902316e104660fb942503fa1adc162824903ee046497a8115023a1ae435888471c5a150c207484784ca0984423490382f21c845818b2b02d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f4a244c489283102861f08bb707c62f4c04b80a087fb0ff457c4a99873e1f4a547c7d317f101e65478aa115322a7c3ed823900f1111e54e839f046202143e98ba917ca2fc4079844693c327845ee8bdb0ace54e254eca9d154133d64f08cdf97ba24545f14ccd8fa62a82664c16702d6108ca498bca98fb2a8474d8aa78afa2a9a631cbb707ea2c125e4c7d317913166a168bfa97932f245fd4c018faa1f3c5ff4a95952a29ea5e4c3f7176d2e2655383fd14f52dce10a883b034231f2223c16d088d2a7611c87db153a2a3c5b98a9696fb2f8c1fe8afe96e7225454c4447830e111c4074b0b87ee0fd458549e1873e2a5a4d8c9b113c241a41518f6893c30a941548f1a936344e482e82a71ea9269e7848bf893032ef49f08af88b93172420743a187420e2c5e448d98e4214ca3cdc3a1073e2a9230ac265051a182613082748ad72edc5da8af90ad6085a0fbc7d3176d05ee7848bdc82332c0c8f1827081432ea45a28bc717ca02845fa406d83d601b42b195391d362a840428b4480db05140f581670ac63a6c4258aa080a30144985806c81630e7c1d08aca80db1adc30488d900da19dc33a87df016207dc00f8051021212a4358811d022a36340bd92f5097204643b2800b148105ee3588e6b0cee19d43ef801f2716541c30a88490f363d348f1899902f6410482289810c4226f4245904893031f7c166828c909321241748967a17e11ac7974849a08211ac78a426b823a09ac600479b96fe0f943ed884916e5182635b80b11cd623640fb80510d42042487a860912cd1cde11192a680db1adc05881f7003e014446c8e6b00da50bc9c580b301f24abc304811d0f3638b47a389a70e6e20344d8460983ee1a8408495990c1101b60588e6b11b207dc00f80510d42042497a950712ce185425486b90d62047408a8e2d275a27847a3898100a6117c8d8852910764e7c211877d00da1d9c3b849e1aa0e55944b3c847207e3d0c30485e9005e478c4ac909091b3046c058c1f70d4204241de89670d621adc46c8677016218244f09611234e3d446f0800d163a46ec7a349e191b219dc4b386b703ee0ef433486b1003e01440b487650e22281c66440b191b21ae435885d103ee0ef400f9599016221140b48765002a1c6246cc9670d6e12a40fb83bd0cd2112c71688d92aca3d1cacc8ccd08bd259e5be86770fbe07dc1de866900a21ac408b89e100c62e243b28a4112cd2e269d18f5093c307dc1de866900a24abc4f04b7d8d6e07dc1de86690ba2014435c86b1023e045c3408e2d0bf227849d192af05ca4a344e1853b08f60f544d4900f02892dbe9d1884491b307dc7ce83bd0cd21a042fd90ed095223645b5c48d21e12cbe00f81ef03e201044834b1b834e156a587d0671ece0a9c8b54aed9f120bb481c4a3985de0ba47cb4a1987e60fec58d4a098ace15fc57649818952116a2c3c57d0b0d212698d84cd15ce0b445be45b187ca0fe4587406d80da21d49cf842313010f664269450834b0f740d288cb07b1157e8648fc305d6419a134c269038d102e1b6839283ef102c0fb8e2d0b621f8435b83e100a2157c25486b11cd628244248a190eaa05342fc82f294331c5c38a845b1e8e54344fc484983ee102c7358a090d6212a42af85b10fc21adc028873f109128260618b88909339ac08e8e2d07c2053417983cd1656014c8078f471471157e08d840b83ee4eb471685b10fc21adc1f0805108161ac450485fb14320bcc34092f508f6199c14684a928124c3421f8c571ca23d34005800f029a316438a89f90a0e157c5b78bf3165e212488d4b6986523582504c1f71412102c0fb8e2d0d6e0f8402884a918ae3944090805301ee03e47a3828f14733d344fc49a3871a2daa4c0c1a324b111c618389a2881701c40fb8e2d0b621f8435b805109521ac4a058117023e4e8c6fb85d1181626043be814d0d024e042fc8bab0eaa0e0463183e108e2059c1e0814503a6102a4c0c4a900a24e8c60581f71c5a37dca0585b10fc21adc3db871704ce4abc422873f1756596c6318b6883ef33d466f86770b621e1c33a8a390f261f8435b805109521ac408e8e6b150a07dc7a693db0e261c54388845b130133d608d8cdf99be1e1c2d886b1150a19dc33a8a390fc21adc02884a918ae053438987150e220a3422d80111e9a50244c04cdf8cee19d43c985b10fc21adc02886b12a8617444ff89be971348140e34b6f96de2d3c5c8816f171131862bf857715d12e4e5c9857315dd2abe04f93b48b6331842fd82f30b621ac420986b9155d318666f8c610d6e0144670c09f076a4ed266fc5b118c21adc66f8e2d00a20f8425489f91e8e565c8d8845b0e42579a66fc3e10fbe19d433b87870826014425486b113f205347a391db140d1bee24486fa999b005442245878b0e2bba424cf4b08d2441a2d8c051199a242463086b70d4204241d990e9207a17a47a0802f276a14ec28e85b121c246b484789592a4a39ac50c8848999b1e1c63086b700a233261d987df00a224240848f41276a43a481e802f1bea14ec28e85b121c214a46644ccb872a0e84190471d8e3a18922afc55f0ac213d49414cc3a1be438c24590e699233eac82682eb218d318608d86b118c131be60583c098c3047c08b86b90ba201449d18c610b8617142e38c6f19224bd429d931119e9324668888452702) (ReplayFast.packedGroup 6 0x2cd45a49443168916760288009168a52a45a4407d8d6e01f226ac4130fbe0b321fec3fd17790fbe11991331dca22e438588ef1796451c5d6418782820fba0b9ca9329c22a9203ec17300fa061c23682c5048e1f7c20986b10cee19d4a1282cd2372281c78385cf001e05a4a574495a84a5084728957888db00240288b45031f0e043e9418780fa0e04028818f08da0ea40c381f50fe20b545858f0888db063c1c0800900a2588a0c7c07d02e60e04028812707520b1463e81f505aa3c241f0818e85ab2fec16a8bb6824f002402880d394fe2d2459a941b168901f61d7805100fa05cc957812707560b141238db909521f7c1c086b1284a19dc33a8c5723721c44111800b02d20e4c22e85230a62167423640ab892a1f6c9a48f09117222d40698b23102223bc44783e715f62c040558af6892b2a54784412780fa05cc1d582c5075e049c0c7d425284226ea093c6b128421ffc4ff407d82e60424028800907024abc254807d058a0ebc35885fd284a1a0462b8a0081a722d444788b911de20445ea8bbf17462f345e780ab906a4c8203ecb3312e225d453f8b3716922d1459e8b3b02d61f342cf8233225a03cc0b7857d289e132445a88b7168232dc03b807d111e1fbc44684671b8a4dac0c58127168611bc05587e30ff6034c0d8818f263a1dbc59c40d381a612520b9c11f00e20e040288173082612a408b84d3075233343e989b317f22f745f28bb704621f549038d2b17e22c140bc88c50289134e004805108371f4c5a241a783ea1f5463e8091011e01c49d08dcb02ce05040a283cd003e244c46381a70fe22f5c50a42d58462086e1fb93e483eb0c845ff83f7134d05ce0b983ae830b06140b58bc729222f2a0c3caa117122a7a0c2c1871022219c60092cb18b2106a0b9c6b100a20e0403892af03ea0b543f08725022e046c254940b02e619dc33a84d50e2205a49a5874b030a101453e821b0a6217044968625178a220c12f81870f32203c408856309ea215445c86d525660c445e3935517e1086e33a867700a20e0403884d50e2205a420287e10e964abc9a582d5012214d423686450c4a220c111825f09a6085410d8799139e14bc2a485928c8b14d4291859d086a37f22cec15f0e96278c4de87630f82052403c446d97d6559c78441858122023c15c800900a2241cabc81850b1e055c27d91d90b3906160a0807107021a8429a8d17025e05fc26981351b2237f4441852f1af618142228079030a204c442846d0c76235441886111afd13564cf893b27c626ca0b9c1f500a20e0403882d5057238b49d68df709aa1d2c39f87f102e614c44968bc50c8905ce29a815f05fe485419481730a5d1fc64c08bb68c8b230c496944f18b24ba226ac05103ea1f84af18e2d1bee0e0403882d50122023c15c89070e96135429894d9118624b420383cd178a104464f944f0c1e0bfc5db44d58e7e578c3f08091011e14d426a8cbf165e345c09783cc89ab26942038913130a04bc09a852e85ab2a5c5e093e317b90a265fc8bc718b21352135c63d26ba18420fac071070200240288a7f166e05ac9658b44835f1ae44c88a6081431f4c5ee409f91e617da004c29500121fc404f86930d6606bc5598ce0813f1adc4138115023a191412487f105aa1f7c0508413052a19dc96a8675059a281c04f93b504ea0a240b4836d0ec607d4135484b901a0a3a413c7f11e0e12a432295970492002416a87df0142104c33b8675059a281c4de82750ec65574a2083c08c8b002416a87df0142104c32289030a75191605080090fe23c1c14a86448fe3046c004829501421fc4349950f138d1fc6254829501420b54aa193a3082619dca0586751816281c3c1c62907810b5635882d48c8b28ecaf3444781aa035c013440b8be2276a16ac29505aa002460d42d58816002416a82951c5a33844ee895504b5102e16a83d59e9a0a5498542d5835e0a549d18009022e047c05086b91c5a4c4497a962705ca270c29d41af852a00244e380a0828f0f1c28a400980121abc0508717082606bc16a80090c8a192c5428223003e1e0c0a341af80120284036c64b0e2e1f8420989d080130284036871708260b543f0829500a219dc12e84a90d622a1431481690f0e1dfc3b1801f1352088c0048f4d2b2e0a1c0d743d38476007c0fa8115234507d6090814501ae241a0d7c9e11e8e4c3429884468013104c9d19547023e046c08b83d3165e06bc004840b028901b602880a100da1f8438b84130efa112c25486810bfa3d34acb81f481c303dc00a800b275a203409080e103462dca1e6c40f104e101a0facf4719e901b6050829500a24e8caa1811f0236045c03687e108264bd434992af050e11ec9d68f51123e0f5451989a880db0a540368e2d262101b614a87170fc2104c358877d0d02486c23d909900da2f243f8406daa86551c9d183e1081e0f341c2806c828f0144011899b00a2004449d81f512be056c0a3468f82ee328a050c6b701420a541d98051154e1f4c8748bf90c6e2f72050d3c509522f4c0288aa7052a37d466687d313662f1c5ee816b010a212c63183e301424c6c16e868e96fb2df40bd4cff9616260462c4bd380a22f4a36fce2d04764bd407c92af0dbe41ec2118f5097a72a9c63e87d319ea08c45e38bfb010a05ac94a4aa7873e0e2c5494a9f954e36ea1f1cbb707c6)) (q (ReplayFast.packedGroup 6 0x11d2009c57b00251a8e00f89128b6316c457e469587e62c2a2d8c3f30b611a2e33a8a1a8c970c04568464580761f12304c57b110106160c28df488ff1a5423f40fd81fa20922cec6770cea002400c85e08b0309943044427884e4d622b5c4271649134e3e886a2899308c48fb44a98806571224cc009095512562c095de88db1f5c354437188260dc203dc03900f51126150883288173f647f882eb1eed0fbe306896287c70d3c1a8901487a71e6ca9843cd9ff2410419e90d486ef440c82083551ff10bc61be87532bcd03ce0798d8285cf0d4419d905685bb0b741cb839515110b76558839f16bd0b561cf8aaa859b34541248376856f1394518917a852f1f8412686af11910a1e14391dc85132e5c1d18a88850725dc5aa42758da649fc8f7421b87320e5c56b4217872e2b2a0fcc1f915620e0c55f41f9871a0e5c60c41c1a7de0e0c1cb8aba836f0e3463241a9827605120d3c9a3150d061613082971afd05ce1cf838b1579052600e81a923f504e63f0875481e70e0c1cb8a8281571f3c6ce924c813f02ec1734079a2fa28b48bb87c080db04e431c405197c20e3c5e040098d6e027c028800900d75114734400980da01ac00484d3095206dc20987df0cee19d435882cd140e0ad4164925f0b821892004c09f00da01ac07981b70012105434992af04fa05bc29d4009813e01b4079806b00a2002403c814928ae14ec1328261095206dc3ef86750d6224fc0b78621050609d40b486290ec619340b982cb092a36e40558c6313ad05ce538811f02364ab4597904f0156318c2b5416f8cee1f7c441825f26dd05260a480f3813e01ac004805114fe2d1c59b823102d61c2c254807903822cf45a292cb04ca3b948998469255e22d4b108b32813f01b4035800900a2049c53f809f072e2cd204fc06d00a20024035812712e603cc479809f0d662a12079c051001201ac036812714fe08c43ef817316762d1459984a90fb64d2459e88b501e61a2c44a888f09322d046e2846f219a2d0ca0886f515be2cfc40c8b34824f19440db816f01c1027e036806b024e10543998693013e05ce957873302dd049e35b806d00d612a409381b7029205be13282610fbe19dc33a893f137d052603580e0824f014403687df00d6002453f8b33168a2cdc59e8b3b04621f6c9a4859f1e1205ac0b780f311820f842648b412bde0504866853103161e440fc814880db01b4957800900a2069c0938f3504f254c2093c1a700da4abc07c92f500d6002402881730c4e049c13c8a7f16922d1c5a296230afa08ecb1e8f0f16721c2410b412780da05cc31381a7255e099434992f50012014415b92a9024e070413d853b030a0a241f78b0882e7069c03692af01f24bd4035800900a205cc13c8a7f16922d1c59d8b452c4652b4a54823b11720fa425488a716722cf49cb8217921e2d020b9c1a700da4abc13280f90e6601ac00480512b3214ec03c853d038209ec10d8173042d086e957827b0d264bd40358051059636e40c28cff081e00920c2c0f90e66105411d8449198a24420b9c231180201c408f811b012206140b9890717f22f1ca6c83e105e1085e0288c7c838329fc5a38b45274e2cda03ccb3b152e01e45ee41a780da102c0d3806d0fc24abc3498733082a01acb138999135211ec02892c500a24b220d3c06d0fc21a4c97a8733001201440d386510c962d242ce83e916720b740e041a780da1f8495786930e66105403580512b32589c4cc844b135243340ca847b034e55345be41a780da589c34085fd08964abc39984151332566407c92f500d6014411d86df04f60b2c038811b118a11c41e694d90c1e22fc9bc83e105fe158c10b406d8d6e01b20b9c3d31e11049e79a8173154101e65f0929f178101b603681270952092403580510d721ac471681a7043601e416585fd136e276203cc05100da12a40939597043601e40fa8644843701ac0938e2d08da0a320d3ce2d2b2e0994130806326220a4c0d381f500f301e4a2f8a9c834f045c08d811f034e31f20fac3a31d7d069e0fa81a705a9049e03580e100da00240288a7f16922d1c118821b166901b61f181270ca201b44434543823e045c0a24127824e0f8c132826104921f840358e2d08da09fc38b8543195111b61498063182d0f8e35b806b01c2049a1e9ccc926690f3654b8be317822f743e7838d20590386161807d96320b22035c0e100d601f423686b1075e0ad63ef826504c209244804189944e0532070c06b00fa11b4070827d2c4e286a070c05100fa11b415a806b07520acc254959701c22ea45ee8be5178e05bc5f8826504c21c545ee86b102d227fc29883e3261a0092070c05100fa11b403584a904ca098412486b10cee19d4388822313c618a40b489ff05061d8c03c823300fa11b4159826504c20e040288f0926922bf445c83d31022059c61b963e80d701ac03e846d056a0acc25495970702014466f962708963d1a035c051070201ac23680e1095231f40fa82d51e120f8403e827f05020dbc1b3836d055a0accacb826504c2092400481090d721ac49d68ac50efa178422585e30a7614f403a827109be0f4c27d81890fe103861d7806b80a20e042368cdf075201f4716829300fa01ac23680f7079a002ca0486b10fc20ad415984a92b2e0994130838100a2009439f80e1047633fa322c00900a2) (q (ReplayFast.packedGroup 6 0x2ac2497c39915b5242e37886f90bc123ce574890b1715238e1bc80f28717002c23040f3871603ca1d0c3a12a650d7e94b835f24ed22de06880cf14991dc63388770916b1604425488588f24372440c1e301bd116eacb845a8bb72cdc59a85db1671217e60e84a6909b54a44fc483d801212b23cdc83d1ddd1d0e8cf87430f3643da41ecfbb054e3df2036c06d028920d623185e08c3f281c1be445ba4be116c658861f06f9200e06880cf14891fd69368f1489af135c86f4723829a186c39146eb901a111a372c6eb0b6e1b920a7c7f5029d0e2e1ca839f07162aa23f7c34b066a40ea1eec13b07b91f064ca905c8f370d2c81f476f83520caa3b5c84d072a22da3a1d19f21b91b7e284859a8d9f4ebc5cb467ba7a6453c61c43c586d20f140a2466f90061daa108c7890efe221a0efc2110dbd074e0ef81d3028900ce04d811b0065057600f81e102b919166a18e1f0c8a37c2335c1db039e05122efc64125f517362e192c68aab23cc7ec41a9826e06a22a9c7fb0cfd135e936903c856f3fdc87690f70c8a434a03cc0790f8213c415b44818eca118a238c7c30f6a1d521f7d13f0bbe22d42458fb486ff17e43be877f0cf500ce9d18032813319ac24040338066551c04d811f2a8635a44c28099070a341c3f78dfc813300cc020954712de1e6c04d837f022e026403281a32a1611c21bfc0332a8e25bc04d8117008202641bf83ef02c2019427d8511130a1e6c4d486410aba11c625595e5094d0fbe019954706fe25bc04d811f008202640fa8df51f360c1c0e690e70922502c86f437f80660104aa38161130a25bc04d8117023e026403084232a861e6c1da83ab0e2e1d448c8837f107a390c0e587b90baa171c4578678879b1f4c5af42758fa630ca019d40b006505ce7fc84e11ffd00ce01982750e96551caa187430e8e486c238879b11aa1e443c9877f03e206441f794c104ce05ccaa48ae715c210d41e643ef91aa1e443bf874508f6217c34c8c6e82e705cc337855484eb09d490d84710066026c08f81170f36154c1c385552426558c25585350a460fbc2e6950b1a92129a1f7c3870e4a19041f784d7094d15566178b59155a310c0b988e32aa1154e13a83aa80db155403642758f36209c019879b106a104caa384710066026c08f81170f360e043a885532426558c36784ab09ae473425385352a1e05e413a8b028aa7026c209921b08e214d40bc85430ede223caf2855304e11dbe1e0888504da1dbc2b18355123d1bde1cf8aac84eb09d42a1447188e2026c01985310dee1bd408b879b0956518ca1d948d2892129a426ca91073e2cd2238c79b104e11c23f7c4911c2911c690d9547006614c4392809b023e045c3cd84ab125e1fbc3208387094e0fbc33395e5109a11c42a28880909b00cc3f7879b106b19044d48a850cfd1fbe1d5809b006614c449783810ea21e6c255921b022e01c442684a7239a2214136876f0d324c441aa87ef10692136af2849f109a11ea480cffb1202442a497c0330a621e6c032954b2c6a58ac23094632c5a0eac2098782806714f401993f3006624bc284954729820ec49ec879b0cb624ec0fa866e927724ec880951f1f5124be0198509127a0f0244ec13b026e304c1934033a81600ca0c1c3b5070d00ce90d879b0cb624bc1d8838712763ea4880803309be4444af28491254214ec28e8182870f244481e8ff506aa43aa0c1c3b112764404825911f200643a488b83870d7a060c973889d156124be90d892e92770c8449d8b550c6630d2497c79b0cb624f4136876f110a44441aa83210e5224ec497493d911e5184af2493b8c6e55ba497cb55186a2aac619863309a644ca1a0cff521d60d04868492d869e0cf486948b9a07e4cac87647ef98da1fbc8888885091a22e2493c7dd0ea919be81e8ff5067a4342335c66b0cdd244e489956286ff104c1bf491f9d363102489c549242500ce019803b006e3dda488c92f1fb2240e1a5900492030d5482148f386a6413245bc39714fd20d65ad8b5f29422a0216ac8b720950a0e141897705a90dfe770883506fd2356afc94ce919316a480782d6918725a486841f5999607d449348bf88f628da45cc29b212d20d602088351add210e421903e916f400c1aa911e8e8b104c38b877c8ddf1d143774187830e24f245ad13f1f6522563ee89be911f12748f38df6911b1f743cc488788262b02442cf7b208212348224883ab7e3022440c5530a35203e97192772399195e01e880e8b9b17342e28656813f068404f43ef84c2386c6fe8e5d07de35fa367d5630d9e484a42acc092b7e51920d3d0f71fee13cc876417382e6069a220c5fb0a1e110241ac23b07091b3ea25861b0a461b3a1f7c60d05360fbc76e80351eed20ce2e889e70779205e3448816904f17c432b85cd2a811fbe3f79100904b2594598863715e1204e451830e80673e7c0198ff890233ea482582ef21e9203e01b8f7a8fff44dc89c8465226902c605895228ff717e43c48cea8fe316042f047efa1260a6c82047d58c8a40ea3e6c5c32b5d1f162ea95f28f37002404d476fa206444c2468faa8e67179c75084388e171c2c3999071091e3e02399c48b091a3e22385cf8520de124483e46ef8e721df43774709a1c63e6c24690de8dbf08240f446d38012261a0cdc2a7033504961a681248d530d2c4bf447589d6) (ReplayFast.packedGroup 6 0x13b42709118966f3a6c5db4b319d3629b2592c9510e012c8e2fc93ad0df92c5e909891e833b067428d471f9fa63bdc1538f8888571994215877c8b531c7c2d44ae587fe0fac572460980f2559c30446fb8bf21bea3ead26d0faa3f624edc9db094d1a7e3be869e95eb167c2d185a5191928be37987110b510586023816092eb1604149450d8a1a50ca387c97516bd161e2c38af50afe2e62097c16127ea04ba273d11509ce44722b6cc150ada31043878aac91ab1e4446a45dd8bd2177243ac5e9018915e68ec95e48adf2ad41f745698ad215e462a856f189506be35881ae902721d44a1408d842a02323f6d38f06851cbe14f87ec8d331d1c397457b8af6204a0a3c7ad028d19b61f98bd68a8b1a642a2464b8426192a182c66d060927ee12589fa936f00640048a2e8bbb0a842ee4737aa161cda38cc7af0e31266612489988ca70924329428581aa0a120d7c215035d26d612489b4840f09344db408d840e02320a3c7b9028d0be61c682f88ad315a46204aed962e410251cc3432356413a2afca3915da157a58fc0f129192c5e87682ef1f3d2c2e3e98bf687db1f4c5d443dd87da2ce20cfc90703dd055e371819f29b1009e0ac8157004d068e19483dd064d06760f6819d03461372097c12f0a5d2c262b98b0496030bbc7c982e909163e52531c0cd14c52bf6334924126952bee50095bf101d2bde82482e921852b6e9368f7a95af0cb40a640b9817227d4af24ad1a09a43dc1778faa95972a7c84d413b86520c9c09d927a958b49b47df4ac18fb20b424cad61d017d0c161829478817356d405c95e48adb15b44ca8c4094e3163426d433b867640ea51cca390abd0cfe19f8a710e1520e65488839176d255e13c925e8fdb1ca43f648a38b9e1c6ca4a47c191460c321f1c50703d90d163e98c9a86870f8c1a1834512ae3f7a1a2c347068a3fb21f1c7c107c641841a98fdc929b1ebc4a64abf83ea0f321a1c34906860d2c80c4333866652f255dd0dd21d60cec8684ab383520c92554c94b05892a9e80b906706aa45b2060c19f01812a96193841306d61df2550cb1726a22c7a54fcfef06aa40ba54ed115200213ac88e4a9593ce518a1adc3150b9e0d6a549c4fb2a092a362488c5e860f075c0e58306933f458c8b5846522b91a960078f528a4f267c35290750bca41ca036c5270a4a01b2541c03524a10f1e1b583c702992a06208832494e30d4419b8fae8b4f169c0f44a4d8bd230424aac9551f3d28ce16283b4946301a4a2b445dabb219e2034d2e300d10406a5f8101020a1172034c0692b2e170c63444ff8efe1e2427f414f829e022a516cf4d06ce061a241ce510905289e8f7851a94373e745b590ec942b43f488184e321fd28069718c09239927feaaf84e52ac127e624f83c08aef16142bb8b2893c30b141d4945693bb410488082a71e89276e081829293b3270c8f649d786ce51d219cc339125a40ea098d48f0d5a04c40978b2a93ab061c13a49c7a5c61262304cf09188101a697195970c1201a418449a784f20b1246dc29307520a3a009c0130e63084c10581e88d4f412488d82a71e9518c631886a711b61cc24b6c5f112d90cfe9618fad134e12344e3833f224d1a7e34f814c925703fc49549d18efa4bc40a640f18f6203c24e7ca09172526163e98c51130a301220cc7af08311dee291853a8e3b4adc3bd454588ae1c72250c545094124163448904938f44ac7e349c383b207340a246e3801a507a34fc5810d3d09662f686e304b11956231865493772ab441c8c409367097c3cc49a7a0c6449419f91608da34ddc8d586d12731268e0dd8fd2933f1a942f685e922fd266e00b835a84571a24115499789664a1a2aed1f30ab915a66238569187d26562b38c3e9323123c248915a8af315942bc8c4e92ef1ebc4bb4987846226163448ddc9303068c2ad497f8fa62e2a4bbc7b70f7e06222b6c5770ada312a085c0cd02150b9e1739089066e44c24a6c7b70f7e1f0c0c4489d913a0ca23caceeb05523e2a338c1d5128d0f9e5a983e715c10cb633883d10f2a0cb22b0c7670ac10e3e1c783990706319a3ddc0151ea11cce53380cd16090e3e190838f18290cce199834d066a4022199d019066644a2397c5112831014e25280528e4702dc3dd46ab8266145223ac7290bca11d2224cad707322ab2215c5290e4509ae86f8f9b0922439a00dc01b0d561cba0cdc99725a1052e29286e881c71adc4a680e306f21f8438b87550d92002400c87450bf21a342f082111c59038e35b82c9129a1c9400486a126162abc07990e921be3d04847952504d640f42f4803108561834224819b12b2234c39982f7019e1fdc7cd80e32716052c23c8ff501b643720fcd30103f1128625081448eef05ac3bb497587ee2e6249dc93b1c0d1dc61e8877092e714c450b9374842f309c10b832092ab3ea42358eec929b338c4aa40af815e25324aac6b7059254ec4b9800913aa25524b9c6b72a760b2400486a12a4a437c7a0908f21d2295c5bf8b830bce065c224426ba1be423c874903d0842183413549719f3642ec17690dc92df3c2452c4965aa4a27da4b1d435151a12e24afc7d314cd006e8a2801b1ead255651e952e817302e40a2493f93161dfc30d859c92770fec1f98b64925f24ec1cb892e9247142c2cd47e792461f9a49ec33b06a6401a49dc3210746)))) (q (q (ReplayFast.packedGroup 6 0x244dd864f0c920af415f948d12a601ca15fc2bd0012045c4dd87dd2a8228d4b15877c857b002425587c72c9e56f408d8033057a17446fe8411082626ec29882bf038210d4ab38688857f00cc15f8df5159e1cec4dd80090e9a33e239dc73b13752b3e4dd80090e761f743be9540958300249fe4ab1829a0dac3d945cd8b9a55fa47cc02f11f12a86334824b0d22062454a884528f2005466984a6952b04048e64a438966062426e483d907a12aa240c5e1090212e23eac06526f9053e016814e8a4f149c7a387d493f34734253821304160864af08b70934f436479f82a7207505be2a2816e924b15143b348559ee2031c77b428d86de0a32257c219095e19fc3e680f117011cf67bd8eed054e3ea212cc6bf04b11bae2538afb10a91b860d984a68b573c1c09080f90b55178e07b892489073bdc7e984691f9910768818f4f08d6447a098c41d2842107405080090e7a178c00f81310dc208eca9e83a90f9a120a370c41d2842028420e88fb2ba6002439e85e3003e04c41d489512356002433f87cd07523944162928505263d444e34131822a0474a128131039205fc37582c48bc7002420e80a10e7a0ea4a1086e10bc61f3411d8a948e9f3334264c4c916151cf6327873d0e9e33aa2f1c41d284202843708009080a0ea44a891ab0cfe1e1cae98e51058a178c1eb46e183c204c234fc009130a08e41188ab0814300244a7841d2842002433f8a43075e27e4050823b134e00247288f07058a07bc370836f0f1a1e1434f40a1883a574ca1083af134e211453e89f9001219fc5218e51058a0ef493d919d06de471c05085630c521a14590849f1542286a050d1c702be508400480a1067e14ec27d960704e127e61d7841d2842290c004867f0f0e1e3c90089a7058a09fc1b789f9129705341b7894a952b54f42414a439486007c20e8047022a0474098808d028a03546504a43883a27960f08a42883b10743a9841d137700244a74751976e314458a8ac118950b463ec82d08c1330cc588962518610c6621483188bc7540c4f145c99b762f7220ec751083a530c20e875100120b142e489510f9a2d422e4c7510b920b1420e83af001219fc4a887dd02760c0c39f8ad6883b1d442e4866f0c120ea419085e3052a0e0400482c5134e2c7c1b7841d0cfe00245ad87850f1a27445b5441d8a4e0424ab1841d137611cc28d46098ea20b142e485e307020ebc004867f0cde12ac3049457171118263ee8afb0d3a06cc38a85310c52053423987650c11178e2e48751001217ec4a48951184a19942f194c30345178e3a885c900122524a8e85e3075219fc2fd9627163e4b5c5ad45e38cca27922e4c0092402178c3a882c515ca19fc3c787870b920dbc4f389f98d3e54744fc45c98012254490085e31ca22fcc3a882c515ca2a5400a8017108a0c542e445e395ca00249008751052a042408a811d0cfe0b143c787871606539c1d4836f0cd631ac4f389d12916012c2f19563159e10725b5ce6b17112c0e54a800b17cd2b963a882c5134e0ebc004867f0f0e2b944e34a95a9660a4c3108a948907120c1624aab86de1cfc1d744c98fb2132248acbb7122a2ef21e7c369079d20e65818179079f0f3c0a247f590720c82343c009155630d461682310d0d10767a38b6b0fea5444936841d21f12c7e1628009075e46744d3866f01412b9618189e28ea350943a849b38afe26ca3cfc51b0a461e7a50ec0792ace2b923a8cdb9001219fc3a88bc1143a146c2fe8009163e1f3433e88d10cce18cc255853b0416148c2534a1d801217f43c2878d0cfa522c333814d001218cc255820b094e1dc64f18a1c886710cc3b8814c8d2b1a547fc4bc18ea2394400485fd1b7248048dc851b001e522c33f89510cfa0bcc4f386670a4a53c23a8c0090a7a1cfc3a885fd19d51b3e780863e8aaf1d1c2ab4565976a15945db4345868a1b3c4fb49ef93de0ef230dc61b08c12b7e56f8c788aaf580ca0c40bd894e02f42ab883a8d9f0d143674bbf81f6126230cc61905952ea6ab1838716b12b9687990ed091643c21fac3f517651e2e3c5878110752b7eab98c7085a70b4c8f543e797520ff21eec3e715ca0f7456f4ba9a54616c21ebc5c907ad155e2ab8486946b17c4255922b2916129a468c01f04be2232344d30117d50396072802481430c845db8bb117422ee43448d0e80a3014405040e581ca0bb451a43cf81760f3c468876e972725342974a0182022802322cdfd055e191234ad00308d63c0a1fec69507f92bfe1f983f515fd2866aa58f4687fb28641fe4b81a362129a5a6cb4d15ce2e045c98b7e974717ac7424633801218ca1bfc7b70f5a0dfa5c4cf4713a910269e1840896133a6c62849b396122fd21a2c7d306890b4659482d1190118de33f87cd136518cea5d8120868b18cc5c483448c6718dc3198c828d9f1f4c3674b938d1253ca5c4c63519092e0e9528b5e96fb3a6c5e34421884241042f4910096e7553c8254b6ba09649b48804b658cda08025adcafd0779251e06f81dd128d0cde19b8ff2964b17e45924acf855a2b3a5a4c27926d12d0e0c387d494330fe450c4acfa33a061a562cac51efd2a0665c8160925b3fdc496903e91972a0446547f58fea3d12534c733295229a2338c0df008e19c23eac7d520823fe456790d48fab49b43ea904c96831ac41c9859c967b) (ReplayFast.packedGroup 6 0x7c4337841f17622ed452e8573019a120a0cec07d1b7219dc9f386b7058a0b2c8dd800b0f0a099413087df00121ac425681ad129501f603e8797033a19d433b81ed0b1e1e1435887df001200644438ab50a7625340c481690b6239320cec6b100fa163c3c28797017a19dc33a87df0d6e002400c8887095a06b40ce8411034a02fc550419da69606742d88f9c833b0e04004819b033a0ef42d88dd9108d0676004841f0e6603349b08a5c813b066c58e8fad158901f603e80bd0cee19d43ef86b7001200640ce86b1095a06b416c809d108a4c6c173840903e2450c2e794211c86009c16293bd00ca0e4c1d742e78d6e1f7c05e86770cea002400c87870f26221c1d78711029a20ec10695cf03d60b149bb84fb0faa1b545a0409d80fa027420984110f7a0ebc20288ae813b1adc0ce86b1001212b404e816f801200640b7409d8d6e1f7c0ce86b1001212b403e82e7094a24fc04e87870ee2279a04ec7990ec608f404e851b2842336416242e78d6e067435880090cee19d400c82e7068f1c4429d42e78cee19d43ef8169080a189420442d9801a224c3d5419d8d620994130807d017a19dc33a84df0012006415a8c530cea099413086b70fbe266415982ad052a1604310862304fa1e1c3b187652696275c4198f4711722ec45ee8bdb0ace0b9a03ec0bd0cee19d435b8009003207b4358807d0f6e097c3c3877f0eca1f5c9a5819d058620cc15a86230fda3cd4aa68bb0833b19dc33a86b100fa1d8c0f680bd23722c6400680e3090e0ad42b7407d8cea1f7c35b800900320b640ce890b0b0201f20cec2d90cee19d43ef800900321ac435b879928420674a4c42d98d621f7c35b800905960b0c132858104c2167469a8a1683db002400c87110dea0b620cec26504c21e5c3c38a170fe102f605e86470012037c2c794251cd624d205ec6b10012036406f858f128632e433b86750fbe1adc00c8e6b068e178405e89e70f0e1e4ca128621232a290c9848917058902f635980090fbe037c2c783471cd603644a186770cea1adc00c81ed135a06844838a61007e012497280bd04221dfc55440bd8b1e07b44d691950832067429180bd09591f9e37a89728d6739ac00480d901be163c65c87df03b61acc37a92b112e51ace00480df0416006433a86770fbe39ac06c853b03121dfc1ec89cb094e12b2356cd4309d2383a257c213041607aa204c0090032242c4e043479cd6036450b4207a3fa081c92f40db8a223b5a06cc0d907d6011c91f83470a76037c18b81d5298a130a06cc0db01be0c5c1f58047247e0d1c06c85110a1650940ea84c3095e1adc4e482cb0fcd0fae02380dc868f14c41a383170ce2250c25a883d04324fe435984a6868f14c418b80d90a22509402380db0d5a075433880dd1286399c25a883d043227d434884a70e2e539c0d9846102723d3471683810812063c98d841b04020fac53d4245848a4f7a19ad0d321ee0cd486e432f95760cbc1a390da8f5f1ebc3db87bf15c90c5ead39429062e191c3da87bd0f3219fa328c4711569191e004826104ca191c3289425058a2be64a192308ca3191c18b826104ca4b549ee91c7148e038a323c64704c209942098af923823ab407146478c8e19447534317809a0c5a571c2610822104c6f88df906b22b8a18bc317082603cc7398317862e1d1c3adc5110a790c5ea0b947104c1064e3ad83170325063e1d4818f16bd2caea6d8063148d13fe2fc881509fd12e625c8cfb03d10f963368b2b177a0f946154b2b8ee60fec5d74b2182620ed22bcc4fb2ba615e255fc13105951f9e3a18abe85bf007c16f86cb11561f9cb0b49778cce2522368c8ab24f51b2e4fa8722851b1edc3d7858105190dae3d7836b1195102626180b306d21b4202bc6bd00ad0d7e2fc891d086106b620a86750cee002400c86b10fae25dc08086b925c64da45008a95101e09f40d6835f080616743cb86cb0811270648e87990d01247633289c08cb31ad42f8800900320874231891d0cb12c7e0bc8a3082ab0a8c1a48154962b17cc6d94b0b80963112229c6bd0256202446b903102a21b9c3e5818108a52c1e2f6802f06960a8c12b402d805a0d541539208960b1c5c4934b03836647f45184af980e6026a421c2b3006519ae15c813080a7076c029866a8aab210c45985548eef2eb45d88bbd176e29743bb8a90945719a4a2c43df945627ec10383de95cb05342188bbb03e52b5e0328042959f144468b493d866624f489190148893497c8f194ea8437112410d83a3064129ee3e98b7491f307d434f429980b20a6447c443b947a3d021c5c43b087a170c1c54a6baac62d0a50aca611a2207aa273ca15167a139a523c2c3006528d603583ee929f1adc4a7468f803e1a3c8a149c9852a00cc557485f8432217a4ddc3cf15f9266e3da87bd0f31262e7288953918a00ca2b4c569123d1c36167870c91c7033c53548358b8e170c4cd83148a4f061c29348158fbe17cc3bf86750d5e262c41a440d88f6103220fc41f14f51f5e20a87df029a05a412f827d2b251cee35f81291391107e20f8b052692230443687db148e1cec40a441f960a0024583873b2af90e7e1cf841e8e770e5c57c46899d36320a255c6672be10afe15f87d71fc50afe5ca87d1172d023608a808d16550af647181f480e700cc04889bb0c9e46ec004922b0066)) (q (ReplayFast.packedGroup 6 0x9cc6838087038e37c46bb86511c3e37d42f584f31b991a261aa834d1afe37d4328c2bb1d6518de70d83171a0e09ce35b8dfd0922123470a8e090f2e225a134c1c7062e09a46bf8273069634c2139c2610c1a37f404382691afe071c01e88df062e20a46988d0d237a0d64139412589e604922e4c413009a194217ec0590062179c306846b0d9d09a613482df862e071a088c5090a6a20f425284a30a921424291852b0a52115c16f81111dc60bf40e98431003e1e042c885f90ac10bf628487bd0f22207a16fc78b13d90b462fc868d086108062918cda813b1d4c04e807d05a2141c100409d80fa02741d482d10a0e273416f42d18752266c16f87dd003e18dc2fd8200813b01f404e87dd0702007c31b858f05a102762f885fb040201f41d4809d0b1e266c16fc283096902764a887cd07520a5426f87dd07020b443cc899b11a21d9414185fd064e037c04e42d18ac616242e486891d360b42100c07d05be0ae41d487dd05fa0e041008589257e155430442018f32266c07887650ec61ecc100860885fb0ae43ee853107520a5439283030b1e01f43e6899b01e251243d990f5207e43b4100954485bf007c16f84b528da254c17e42df8fba210c29883a905721f344a89449096a047c41e946d022e0b7c44e936916b61e644cf841f0ec626ca3e8c00915151f0644192768e6f00ec2798736837f1f040df81bd1f891f064d1916a85a704ac16947ad8d7e492a3d5d5ef11ea4c920ddc1bf03763f523c1c99122cd1cde5d180208e6706ec6fc43c98792558a2acc00917ba2a5c5ef8817174909de2fd897709ee1562139c273000a09da391c4df2862484a05ec11b0179044e18b8112850b08ec14246d1803e1b42122c42904891c662f394d6873f08c41cf46d588223082338c3170ce10cb63d6832c86d71efc1b546d38236280a359c7bf10bd196e1d48032828f1ef40a346539cce027e004809e85170a442e782490b861f041454647849e2c022d5c5f10e6d151e3e187188297052c2a3457993c20b2a0d2c411034915ce11d8ca2850b0924142419f803e067a267c5d515490ce61f08338865b1ee419642118bf208421c4cb49075d0c0e3b2858f080622ba171c72305c50b06401841f019a294a141c1310755077e76693b6813f19fc14180330c8e210c0ef82790606047ca0585ab01f2105404f8573031a254441e889d05821e5c314868b15f50b060198073082a092c1358ab50fba249c38a819514021b2c267851a850719fc0ef82830da60b040ef4345868a43a2141c1df0496191c1c48669129219fc2d586530606394420a809f0ae6126461282830af2473434587828af33024a2692772b7e3d1c41a865a850710543cb840513ce0f0c228868b2c9e3d1c2bc828313a91a2e29481008cb7272442646538da6077a323c1df0bc74da424c45ab8cfe077c04f8573023a046c2f187cd0b5618969b4883c8b57509420a811b0cd251ac55f8a610eca047407c830305222a1429d83b5121d16762fb9224858310542b9866902620b2c16085f10ca5077e0ef867e86470c8c2f0828106510dc605f83c0844b17ec13541df83be02fc9c58c250bf60f02050c0a1058d077e04f81df257e1e5c209822500e6047c334934b16322bf4a3c841313760dc452342258cd20b8c00a857314560894a358c250f9a17f455f828f0aaa3d345b08b5f24aa2d2a1a3c94d068d077e33482e3003a1e5c4c78afc813f19a411d867f03be4e2c04f82e3269655e420192790a161b8a0efc67f285e077c2ce87850b1e16ac3148a8511b116ae07c823b060620e429a459d83be03e433f942f047615cc33486250f0e3444201814514c205e429d8a850b5601cc01983a90c81077e33f823b0ae619a40ef859d0c4a100c1d580f324ee3d4450a86e30a1e330a312c0f90cfe08ec2b9866904964e940788a61050a0c3a2cec23b0c4a54f458c859c8c4b08ec1258a61050a100c078960c8b3b03e4a17823b0cd2092ca9e93a512a601cc048808f028a2fcc4f886010a5a14c44f383af0606291a0efc0f90cfe50bc11d85730cd2092c3cb858f2a8230942fe859d157e024404788c50a6a0514651885902ae077a2cec67f12a21e5c07c942f0b3a298406b81d123023904942459d806637b22b9c5f9184915be3a9865a8acf0e043e98a6c8a93127441e425f84be06aa2a2c295006513ee01f923e85331adc413422f8542183402c802f1eba20a48de827710561fa441787f70bd211ac79880892ba20a643e8822e890712746c644098a8a20f21dfc6670a9235241df801d09b618e42e3878d0d7250ea1c9cc4d1036129c3db95ba85ff21548c4846923050b7e004867f107a03ec00485630f1a1e443c285070a1625441c98073056651b415c8091023e023c9b4840905be14ec17f852913a10bfe03a83ae85bf0e0439f85310752274416f81a305fe0ef459b44098f221e14283850b072601cc15c800928da1f344a88381082650bc2e88e770a6251240fb81a305fd0e4e0988c570186071c15d82ae85cf2eac5b9846511fd07b671693ad0d0227ec3338a3125c6276a0cec925031102f6a6d88cf00be01840e8407d80fa36e433b93e70d6e0b140ce86b1056a19d4132826113320b2c8dd800f001a002c21f80bd0fbe232c0f6827d0d160eba0f6c26504c21f7c004884512961934a2b83bd0ec6) (q (ReplayFast.packedGroup 6 0xf1230cc03713f1184601b894a8c1f00dc3b84433806e10ca300c0370c3117fe01b8ab2878f00dc1e3442b806e10aa2fbc037109517ae01b86fa8bbb00dc56140b9806e02e2036c03700d9174601b86548b4f00dc2d345c9806e265a2d5c03713b1166601b89c2829700dc0a544a1806e12822bdc0370d5515ce01b8972891300dc24441d1806e0742196c037065915ae01b88b48abf00dc67c4553806e1dba0d4c0370351074e01b81d28a8700dc2b9437f806e0dfa04cc0370131146601b88be8a2b00dc65a450f806e154a14bc037052d143601b89e689fb00dc37744eb806e150a264c0370e05062601b8188898700dc2d544b3806e31aa238c03719a5118e01b8a0a88a700dc5b84443806e28da111c037044510c601b880c885f00dc4de442d806e204a212c0371041063601b818c882b00dc2164413806e10c2208c0370f650f8e01b877c87ab00dc37443b9806e18e21d9c0370c510e9601b860e872300dc3004385806e14521b0c03709850d7e01b84b2867b00dc2314335806e110a197c037085d0c7601b8384848700dc1214317806e2162110c0370441087601b821c835700dc0d5417f806e05fa0a6c0370299051601b8144848b002412242e39392259216fcf4716a90ac610c94de827704ec95142afab1615ea150c0370ff505961588164853f19ec15b429b806e17da107c7b7041d044e089803284e700dc1af813884d3002434e8eab0ed201cc1614261875e092601b89e2848b06b4256422fa5c620f210fc03708c616041644215806e3d3c127894106aa1aac781420d801219fa0efc0370492221c0ef814c83d30a5401983d483bf1c441d641c7806e17c43a087350c921df43798cae807f00dc01f894709f61acc41e41998cce0e9205ec0370179061657f8bb107f22c42092c03705c50426385855f0c8e1e0c1b040ed916e298c20f4087865e0cd202ecac1096900ee29883ae806f00dc01d94330076573c02e80370f7a10443da8df9010e54645144087806e083410a850f07c5017601d850d006d00ee1308d7f00760a6c0848e1a8077017470f803727e603b40438725007637d413082651465021e392805d1c3e00dc58580870f262b22043c5d11a0e017470f8087006e083410a943f04e503b60438d431afe00ec6fa805d1c3e3a8c6f8833d01da1d2419040ed84c2386c3068d7f0bd2021c6a1803b1bea017470f8ea31be20cf401c88df10561fa431d8829237a04a401b85ff04ca087c10693f3279a1d2c65d82c51a36341c02c8ffd1326296cae3865c80bb35fc0438d43007200dc13085ed06aa017470d829b11be20b446b80ed1c1e50f46f886bf024a1b9c27884fd1c290496392803701da383c27b826100ba00ec6fa826508260ecc61e82c481db09846bf805d1c360a6c0438d4306aa00e446f882f101620a444c80370d7a13ac904864323e21dcc29f85750362166470a405d9afe021c6a183550bda00e401d8df504c2189c0848eb911e232ec414882d237a226446b80ed1be250f470786bd025613ac9048057098250043e5845303be0172076cd7f010e350c08488f1105a235c417880b1052226442891bd04c200ec6fa8eb91976016431383550bda00e464e81290d7e1f240928e0f09d64824122864327ee47c402b94010f96066422982270f5603b444f412584c200ec6fa8eb9197601646bf80871a8604244788829006e17d41aa85ed0072104420a84f7286e46fc68385d1001615ac9fd8e091c06519421295c71ba9042601b94390f39021e8e38036807748a401b8db90076386c0438e1f006e0e048e08d430d121c941308d7f030a17b44788829105a214446b80571c1e50f41c88df0810f00ec6728e1a80771044209803b1be2509c01d8df11aae350ca1e8e0f006e387c2f28729069a015c47588310c5e36e46bf403b806e00ec28c86270702387c23887292bed00ee13083590c4e0e0401b87b50f86350c0438b0d0076029c70f40879a86098414f86270702071a01dd3f3006f09846fe803b021237d414f8037010e341c1348df1062e350c0928d771c3d071e13284130592353c65d4037807609840848df5053e189c132820d042a030c11781c7055e0b2401b8e1f2b9e3a8c96981e915c500de6fe8037021237d401d85e704c20c743978df111a650f46ab88770d5a10e20e3c22f054235d40e38d42854304246fa803b0c4e17220e3c1091bea00ec31381c71c3d08be6fe8037018600ec13081091bea0a7c31382651afe17447ae882b0fd2291c0848df51bfa00ec2f3862704c20abc65d872f00b2369c1174109870237f42098109247635fc1508d070ba20ee435083af0e96387c2488b3716fa33341aa835102d61322150c0c305bd0426130803b0c1a189c1578cbb021217ac1508d7f0bba174406782de8543083410a82a11a0e033c06694212b9e07a420f45eb9976042401d82611bfa00c431382af0bce256417ec6a109690a8601d862701860c5c06f8d77010e06c43224109807609841508dfd08260424a0382fc8773098401d860d1bfa179c209923b1afe0a6c308882b0fd2501c31d41c788e2029a01dc03b1bf2098413284110f8e584470d85eb010e098420884131baa341c6f883170772071c6a18651112237d465d835903022ae22f5cdfd091a51bc7044273883e1ccc6a1403b8c6e386c6fe8d430076) (ReplayFast.packedGroup 6 0x20a443d930d09be17ec4a4867f184a1dcc37287252bb23b24ad88dea81fb03f48e38cf681fb17ec2d285a11b7210fc6b98d651a6e1adca358299014a17b4612865f052a350423e82eb1506222a015c5fb004201dc8e3802b1aca33dc2478e391ad900ae710807700424c34a048011001a002c6dc85fb27ce547471e802b033a03f46cf848f1b51067666e848f19cd03f62d095ab10522264476819d0b4220a444c88ed091e13dc768402b8b4a348c67e8ca72b5620a43f2887b06ba56c468e8d050cd2309417286810eca11c2010c66700ee3884a35802b0bfa17ec1378d091c3a36046ff8e05006a119401092dd09be13b470883bf1c2d00ae333946b0cfa1a046848e1d0ee609c465e802b1bfe471c6dc930d09ee35146c084df005a3842015c02b0cce51ac70e85a10b46167c23592dd1c22320463f84c709a203f2138c00900321ae435886670b46167ca0588931bfe579444787631c0a06242328c7e833b13dc76141638cca0a6caec414b88ca11ac75a95cd19cd050e0c4819d0a9a1d9c2a5862304a103f635886b90295008623280210167480c22640ad815a32cc1548dae815b0a941518cec80ef01dc07e86670cfa17f491582711cd6167c241811b0c8e32f47a38e1d1b020a9c5bf40779cd637fc70582711c4202cc07e807709be375cad88889239256a42458e1109ea385a03bc115023a046c33f8279050a058c2d285a10b3e31dc5108b2d15a610dc65e8dd71a8a01dc05686610286109a142c5a10b3e50446494279824213cc6a2427181fa12d2134c465089903f635b8e1d0d7200240598e2101be09a46fd8e6b1bfe03f47059451247e13ec95884cd008e012465e866d1226201c6c040fd8166002471082691bf639ac6ff86b71c3a375c06185a104061e842cf95b11112235c1388c8114ee2fd421a83f301fa3e8c39486e484e302cc00480df1c4209a46fd86b9256213341f242698012037c0f08d451de2385c35b8e1d1cd637fc13494251b0109a62788355100e32f427d848b1c1502ce7108269013e02cc4c186d30d6e194c5088dff197a360470e80471a8a13cc1aa880684d3027c25a42638b4a168c02d8467089d09461388618810707c48a19293172501461d0805112be106c1f68a8f010603a424d41b781e6575c0fa416b8a1e249a097c3251db20c9a07ec2352ad1021607e812f010a05ac1f98b5882d72e2c543823100122e343ec92fd26090216004808515aa2a6464b4085836e05ac04241b7847208c45694085a9f621a446e80852aa22b1a042c0850fa631da042d4fb10d622f44338837025e021431a934905560944620416b872a1bda097c00901fa2fb459f8a9b0fb20e7c43588bd26922faa07ec4bb0cd603f409781b7001205ac76b826304fa2c5416594332a49098e004960d0ffa0b220b5c1b704c650540db812f04c631740048c79158e0c7c43388ef10ae1f6436b816b18f64ec494c872a82d706dc07c800918f22b1c18f886710ae098c62e816b2b361a2434d869704d21bcc35590dc84d31ec428a426380122f645a48c2f07e62b7a097c0f9025e09e433d412f81f204bc0488071036e002416d828504c609a417d8c5d05f22b1a17dd40300e6553404f8a3085b72fb454d8bc304624c8c18f428587c203e41f983f903522c4a0dbc2db036e0a14a9e41b7870206dc13c8d7704d10b6e1c081b700e635d482c4285870223dc0db40fd8cd612ec07e41b7871a2af41c18aac825f210c33d40fd87ea03f4097813110861892097ca7d001204bc7848c970a7a1a2434282fb0c8104be09789570a6904be98081b681fb189413d80fd01f204bc6f085430202203c24c412f84f609e414280fd047603e404888c5023604bc18b8101101e20f2097c23b01f2051400489f5013e4804186806917e61efc097428581fa08ec07c8121050a5834184869709710a1611d80f9024203f41fa827904f617fc0d48de10262150c999833302022ab4617838d29fd06a611d88c50236169a07ec00903520b6c07e82850cfd0b6e00484030cfd06a611d80f90846059c1fa80092c1a0c243df87b105b606a41e181210bc601c4039808f01220c5c35683810c86061c62194ef15591ab63aa85388bc737840988cee835303e418482db2c1a1ee40d0823b07b606a43828de102621da406b8ce923710fd62f1956707ea0f8407e82850d571aac1f989aa8d572fbc1fb8bb2850b08ec07c8285271237840d4870487eb1aac1fc83f48d57107c1f98b128d1f1a0c29a438d872e0e3460a4689813e4bea33dc09f061109a607c960d04d20c220dbc1b715a519ae5d3866b2602303a335c3f3180502660a6876301311976218844282430e440208047024113fe3c9801f09fd19664ba82c489c72a7432c8fff09c64012157c27d055d06f684181bd1fcd095e7a0903d21d600bc2f6920904ae4394416921511ae230a32cca9d09ca13c488c459d81022dfa01bc0370b390a0e01b828285a300dc16840a1806e028232ac0370f5d0efe01b83be833b00dc0ce4651806e1f9a324c0370d95191e01b8abe8c8b00dc590425f806e097a27fc03709fd05be01b816e860f00dc1834053806e014a321c0370cd5023601b808c8c7700dc40a4639806e196231bc0370d1d18be01b8aa0826300dc0984481806e1202314c0371561186e01b861a879f00dc1e743c5806e))))) (q (q (q (ReplayFast.packedGroup 6 0xb1c5bc413589163b0a096c11101de02cc0a5809300ee00842d285a10b4636bc6d18da908d605742708d37008e14446388a0f18e631d422c849d163503be05980bd029601c404985a301de36bc6c4852308e611ac154812c81df024c0a58071017a04fc07780b30b4604442918473026a3b7a09fc473090903be05980bd029601c404985a301de39b42918473026b11ac096c2c716f503be01080ef09f20802077c0b3029604d409f812d235e03bc416846b10b635cc722847302ee06041d38dce825b0d241988d4a81df49b4277848b04bd02ce05e814b00e2024c01085a301de044474f8d931ca63a6415380b31d2a13e4291820108e613641638dc302e238bc1ac8b6c816703bc74f814b0126364c15385e9017a394c0ce8d59016604cc7178331025a378c31640b3804203bc6ac8511016506761a4818102561394a0040bd8612044405e8edf00ee122c2418ec8817b008406d81110e96052c0bb8e1102ba35b427080bc82ef0774010414b82ee052c0ce41dd89f2148c29c414b8002052c702419d8002335c0888ce700ee122c2418cdc82ef000403b802102ee4fcc47e8e8a82ef01dc01093cd19a105866af815d1d263aba0aec4e92b4224320a5c8fd00ed048e09a8047259a05740e481d5088e22b40bb8144817b00842d085a3121a21c48de8899097e04b40918d4b29820d5c1b380bc8127509403b40898bce00c421c88730fd221e4418887111321ea42d081fb04061e842d182a71b7a384425f84bd000a16e4a2983130c79000613c800100ee024c044846508ce33b2044c0ef033900060008e11061201dc0448093823625e2044c0930112008427c86c700ee1c043a587471cda09c4676887f0ff2052c2dd8d73008e4fd20a5c077052a48e405640938112008427c86c70c4e179c30582690fca23340a5870101261c943a5863f015a36247988cc6829709a43f288cd00ee046c2a282fd0e31024e03b80210e0248e439282950c7d02262fc8020800301dc000804b13a60082000c001004202246ac851102950226044800100ee1694acf889b10fa09e40498e9f02360d74668409384f209bc6e180770b4a3a7c1ae8cd10126561459540898002137c0a5808909ca0bec74c414b800201dc0a5812d113621f41378dc302c20c5c6684161804216942d1805b280a115474f86051b59052e0a08e2f026602ca05ec31b1a7502ce03b8161011301dc01082291ab1000600084e109d2137c25b8089025a226c43e82da811301dc3d481fb04061e84059803108ce098c02d887f0fca1fe441888cd017a0c7c6a58d6d049a052c0248d37054e36f438c83130111052e233844500ee0d7c0a5833303ba20f2199c5a10b3e32020eec47f03ba0e4c25080b50d050c7e03b80472b4e301c71f40bd80ee02f4ad380211dbe38fc2f98988817b00846678d72816702f403b80b300ee046c352831e817b01dc65695a719cd02ce05e8d6c8003000443887e51132567c16d4001804216842d180b32b3e12fc25e8001024616dc35d843908ca119c1998cad0d3233b2199c31f04f235ca18fcacf004102ce44d887d01660b6e134826f00420b6c18f87471a021d6c69d431f80ee35cc6e78317823634d216dc26304f233b423282708167226c43e826301660b6c13c8cec85b702cc44d887d04de22844188077023609e46e780932b0a36bc73680330bde0a54281427980421d1c35b84ff0b9901de03b8279029700843c886de80ef09e41848d090b3e0b6c004814b062e01dc594414b9a120024184859f14e601de248807702961adc76f4317819a342216dc021095601da142c3d50a5d09e62cf8279050a00840f8879305b610542fc83091a121b5c3d285a31bce1bf42988c9918922b64248877885b7576c25a898b17e50a16010879112fa00842fc883d0612167c2c5835f11aa1a8435c84150d220c5c4db82db028509e641e833304f201dc01083090f2227b42cd828506be079400f85f91d26158422b8392850b09e401082850a2e01da142c5a10b3e324c1848435190101de1848d09091a01da13cc0210a22008433382850bf209e436392871b560c7c2a8801f03121a34a4542798042199c13c82858bf21e2435c867884f30c2401082790706127c1af86670bf20a143c9877f003e06221afc5a30b3e0d7c63f42858042199c2fc82848707199c2fc871d050b132433c42798042145c41e849f0612199c13c843505090d7e2d1859f086a323a199c51100410c7e28286c712610c5e3c885090d6a1abc3a385ea861300842ec8dfe85f700842fc879105f61f14b07948d05b7199416d42fb804210543c885f911d10b6e3c8850908265702155c2ef069e3b2a138c44d04e233b2096c6c1025a1312142c0210b42167c64094e90a9a104a13cc0210bf216942d1859f11aa1e4435886b70d72288c2c88c8b0286323a077c5d9004102ce23280b301dd0446088802084e316942d1955484bf097c6b2426f8b4a168c945425f8a46127457a41ab8a160d7c2e485010a4a152c0a6419d9d3e11a466841638d62522a015c5f10d6e0eec3e6948b04bd0086010802b1c1501de2488ec4805700ac03b8d09091a37fa07ec6b70be251ac3e6948b0cca06aa015ce2100ee00ac01080fd2a3a36e40ce8daf0d6e058ca35419d86aa06744788295053238720cec19d0d6e38720cec82d11ae) (ReplayFast.packedGroup 6 0x27f45af8a5516c22d4c3868b4a810b185431082910f760c2a03fd30b0f0e143433a8677030e1c4448483ad079a292c557406d80da0234042806d006e100c1f08023062247bc6bd807f09be484c6dc8911070e04bc38b836906ce175c20b886310ba022417881e880ff008c01b83e108060c448f78d7b012602140368235015a218c42e808b0112163c8ca839500fe1d4c1d585451b7228b2056c41725f20e545a2409394ce297c532938d25f1021603680ad012602145f540ad806e100c26f80ad23de061c6dc825b04ba558c00785c714e102b69098db90305024e036803707c24be4431885d010a022c046d30b030d022e2018bd107c20c448f7921f1af62fa2044d2431671021601b840300da0f4c2c783b500ff0e1c1a08db9144d01b601b83e1176e4be443588bd26922eda01bc0372616008c3b5806d0186155452e8b35176e2a44911807f108101b601b876b261607c42b18088806f00dc1c081f501e61f7438b8b050e8a01b40f88785043a5502036c1f5070203cc58287dd0e8a0084aa0403781164c2c2aa806d006e4ccca9f8aad16b22a64620403780da158c20c80f1135a022c019930b0ee606c404283b5207a43ac7fa90dd073611e48728a61271613dc3b28169061e00dc1714085883203c40118cb90fba008495883e3129215ca036c08b261601b42c790e721e60ed457b830314c101b60118cb900664c2c2aa9333010a01b4ab1891e80db4ccc2c6878d1ec2136c1dc895100da00841da4085a6660212045d30b0aaa07c439883bd15a2158c2c787850f1a19a42de808b087a17ec005800d184a21143498a4081172bb413684f3123d02262aa8b36810b155458b404f93fe05ccaaf4023810a137c0118115023608ec0048773013e50943e689512636154c027883d25c6022404581310c8e526c015408b830e1a7c47c838101e61f7482d4089822a035406b811b047607840e4808d003e26d442782831472180410280f304ad013e0118085009e1bd437c92d70012143c51d800909560ebc55a8cc2810b013c0118115018608ec00481210952509499989510aa6021428783f11649021600481872ac62ecc0428c43107e308a03bc5cb048e09348df81872ac6277a027c02303ce163c06b801f01aa045434781d0804708ec03b80230b1e30f4319402380ee08ec0448de11ca203dc07a81eb0046009c0274023811208ec72881eb00ee008c6b44089a81601de11d8633011201dc0f2801f0b1e00cc08b81a880ef01dc5df8de080ef022411d80730066023c08b8b2f039605140b38077011620f41e0809f0f1e1e1ca108793093e4b8c0a68a47195227ca045c3e1028200241c0874f03ed01de019808f04762cbc044808b012620f42018033011e01cc004809f12a21e3ca10879325c62dcc03b965b148e32443948ca90641024e044823b0066023c59781cb022e0cbc18e8145247620f404f878f0f0e030424f8833081a27ca045c0090a250226004808917e639442898952811308ec31980330122023c3cb86a280ef0e1c72181e1027a1fbc648406d8d26228c5b380e280a719fc228816b0a7900c63bf82d080530f8c34040218d6200842fc84130cca1dfc340402180a6002401880dd008e00a435886b7128639aca128979004209241c080df036232e403681e906b6061c4ee81e90ce6269c13a86bf1e8e1a548d684f306ae492a036c381079a061c0a3855480a7002401880dd008e1ac435b89431cd650944bc8021070232e43f083a9058a232c029864b146220f4082864d0cde3d1c13a4053801225e473594250d6e0b143588943004200c406e80470492037c41e806d0a6a014c0e8960919e5014e3f086b100121adc4a18cb91cd650944bc802104920ea441e803101ba011c162806d0a6a0a5439f8053041201dc14284a680ef002401880dd008e1f8465c86b10d6e250c735942512f200841d488cb01be1cfc14a82c5049220f4036805303b619bc1c084830af211cc4c081ad00f215a2036c3d90a621b82029c00919721ac4465897901be06c435b853500da01e4029852b0a4d014e0a2852f035e28c2018c0090d621adca128979198a00c42bc80af107900c600486b10d6e250c735942512f200840038cc50e7e09241c080df19721f8401881e900a620f4057872308c214c44bf40538b86102471682f3085e4ac432885348063478c05784ac804326a43f082cb0a32038a003c0d9150100160e78052800309e400080770042001400393cd1d15001e0498001000a366475d814b00ee11ac0188d5f008e569c75a86cd000d00c60188093000200146cc8ebb029600840ae8eaf09f2022475a84ef100e0d3c73787931cf1022601084f90d8e00c43a58d86806300040028ebb029601dc01080311d6a1424ad38160806300040028e591d76052c23580931b3200c46af84ef01cd00c60008005004200c427c80772906048c2458ea9016a0faa018c001000a3aec0a5846b01263664003ceaf09c20222002c0ef016602f40a58071012600842d28111025a001476f8e6d1daa02b40aa84e11ae614442458ec9093a581c1638b86800b04b408880ef016602f40a580710126169423582a7027e385c153846b006216942d085a3026a1384486880710e221e4439887b11321fe43f484bf097a001c00285bf0b72022c23e9273073a397a09fc49d2c0e)) (q (ReplayFast.packedGroup 6 0x1c0118019284a473c0f88cab0016003c3c78083232a023419585d50c3e0594654821b01150236ab195d7043609aa041d1ef23fa0dec166871b0cce020a045c00704d5020ea0884dc80db008c25a80070006008c35b8053a84200fe1618d35059500d6001802300d9001e029803f0806020c01a800700461e3c3c3808b0e0e1efc3148187064202341c082750c62261411a8a6e811b022c3df803f080600d40018d1313f9022e01f802300ba1432029c03f006a008c33b867500a6006450383ae807f008c25a803f000e07c43c687850b1e00d401186770cea0064045403f804612d401a80070006008c00c87df0cee19d403e803f010a1e1c045c6b1031214ca042c00300fa4ccc0118cb90fbe106407892b128a2246c0b48a1c807f000c01189430d6e19d433b87df010600642c68785245a1ac42178189110e00fc2568a950cb1020e01b8003006a0ab415d802300fa1ac4256805982de14ca01ac003004600d4ac485fd055a12d40018023003219d403e85350d6210241114035804612d401a873f000e00840f880538d62143201ac73f0046175c00383810ac61e5c1d985550d0a1ac46ee8b08800f000c01180352842001c0eb81cb0f1e1e1c0a2805900a6253c68f4053828a0164a1083a900a60b14229806d848a12d2029c6b70c9e522c1214007a84200d4001800700da1f741d4805307c6020ca3582c48107000c011937d290a01fe03e84b480db008ca108003000e253c16287d50d4a0ebc5498d1680b301849be4007800600d4003802300320ebc1b682810b3203c426a84b4800f000c01180350752014c00386770969014e20c87150b1e07640e694850749001e3ee92b100320f8c33e800700fa0914a42853528ae0a4ca5985cf0766020a01ad421004608640018671006e1f7c35b805d095a06b4081937d058a0ad4308864d0f0a468a001c003006a01b401980530ed633c401184ad01fe041442283b5147a4c6c3ee8f1500ba08540fb40358006008c042806d00a6000c01183ab076a1c5c03f80590a1a00d203fc3ab00660e0467885630b322cdc1b48a3d128100d61da8725006633c43b9888d0ebe1d947218a3d1e9e3c544a08f3f1dda00d412c405980b203c2036c0530ed6008c02980330875014e0018cf100da014c03f840303c2075c0e5878f0f0e14342bd808b028a14b40468f512c220dd4324408dacb60c342b582bc811701fc201805300061e3c2bd81e100da33c410c808b036e596a045c0b71ea101fe029806d000633c4011808b00fe0864338821919e20ef48d183630cd202dca3c878d1ea20c049c4813311961cb40fa408b839206844f7407f8006008c03f8085808e075406c839080ff01b4001805319e20d8c03f820903b2106407981f50e5a249c4378a8480ff07bc0bf814529b21e143c683b30a5a5214206853680a701b40018cf10046198c03f80f11102163c0ec83bd060a055ca5b950323ba5504029407f8cc61ee43d887bf00da000c67880230032100c0f081d703ca01fc0bf8d69010a596c0fa8927067a130a042d277078101fe00181cb03ae07843dc87b10f7e01b46788219060a01fcb2d837d01e501fe16b856a80b3000c0e581d7028a0eac1b4836d02fe07940f08023003201fc02c856e80ff0ed41d5800319e207a46b4818f0ba62a34b21406d80da008c02e406d800633c4011801907560ed438b87dd150a14341d987650af600dc26a802123460a1c5ad4037804612d2001c003006e1e3c3c3833d2a12000c01b87870cea18e202cc6af0bb9000e01b878f2616000c03f80370806008c00c805900da4d2c5668eff1ea2005433487870a1a2a14b088887137207d4112406d8f2e00da02cc085000601fc0368b73006600dc0368797081632441ab84032326022c0c3808906aa2a7c8f78f7b206a3c54120860d208e028c02c83192705022e01b840307c21dcc0d88b5f16a64be4431885d011602343d684f117050216001807f06ae01b401b8403036207a404480851ba2324420587970066464c35384f10f5a2abc1b389a6810b01fc0f4808506de2722042c50d006d000e03f806d006e100c01181db25aa079c0e780850006024c21887bf0f72545c46489c88127008c01b840300da01fc0ed81e7010a073c00c878714c21774258856a800701b403f92d5004600dc20181db03ce021404480c306ae0f843b981b116be2d4c11c87db25f2218c42e808b011a000c26f93332ac5000e04990051fb2400c4b488e511d62144418800311bd024e0948093223e21d482640938f5a00e417a408da1b63fcc81d90d70bda13c447880c5105a064c3f5408b88062d4c1f0831123de487c6bd8b5c8113061c1b38386810b07a406183e1003202145af8a5516a6022411c89fd0bba2d2c9948b60810b4b540c38387122247bc1b484e306c2260c28d897e80ff00dc1f0802300fe1ee498580850186076c0e7865d03d202241d5838681131a145af8a5525f221ac434880111ba27ac2368b570d222d82042d30b006e1e5c03f87b900da100c3b981b1010a022413384431ba2464c00b8c9116e6102c19285e509e2061c39d90b881131dcc0f483ab006603cc1c3825721d613c47fa408583624004824911d1f4e0e6c1759115218647bc6e883ab057a439a03fc06d006e100c0118019082201fc208930b0f0e14340c3808503d2) (q (ReplayFast.packedGroup 6 0x44598aa68003464c22280011fee2c3c8b6916b025623c490486bd0bda20a441694011132235c47684c100ae1d5c9e4872724e22292000c001200a463c7ea812b149900068c984450bda40040958001182220247e9882d0c59000635e8429025647c466081b502a206fc0dc871f02fa18b40168829080222649f688ed098214fc9e495e511523f4402a8000817702a488a80bb01523e9205dc48f0152580488640b5816a4b7a054c52309ee0e2a02ac0550152094a05bc241262902d62fa861723863354005853127f1029e0848a34811b000c33f40878be250aa031c7890299014e1a8833a80271adc001801300a6018c1c0840707ca43dc87a80a70e523fdc190808718521d0a031c1a100c6014c00980b50d6e000c35c86b100120e04070828100d628fc00c93ad019e0f7c2fe82cb007e25e448894f90641018e0098ab480a7004c05a80030dfe02349c240138026002400c83810d6e1f842e385d5082a26fa009c013000638b2009c00900320e0435b86b100a6008405a800304e61edc38b806305920b2c2fe91cf13f6002c0078b6900260a4a031c3810d6e002400c86b104e61c5c3db87e1016a2c64352962b00c60ca441e8afb07c207e2029c3810d6e02d40048052816b0e040fa87e10d6e000c07987170e8a24cc09c40b384764b3c00f844703e205640cf403191c219d433b85cf0062225204bc7110765013e34b869b05ee12ec3208a130bf2521a01ac0350006574c4224035816a02cc001866905c21d944228015001a4e2c02791cf012e00d40f480b70176158c4d0834316be2b844948b348177000c0c888af083e2b84579839906c502de05a8845002a19a41708765012e00d40f4800d239e02cc001809f27161e4c1c38ae114aa2cd4a04889316aa032c4aa4097908a00348e780b50166027c49b404f816a02cc001866905c2013c3cb89a10b26025c582853c809f211400a800d049619a41708765017e28148e780b30006007404f938b2812224c1658aaf17521e4cb0f8191009e2ba205ac66928d502ce33480b312924e2c05b879706e102ce05b878f016a027c334884505c21d9400a86b70d62184405940b7816a027c3348845003a02ec1708765002a092c1ed80b70646309435b80b2816f02d404f8845003a171c2f88315016502d65b78845001a027c8e7866928f2007405d800302b60b843b280152812000c1d583b524c608f405a8717150a1f743a98425030e545c0f482de816b0eac11e83ce8167211400a800d239e53b2030c05f00c216aa057c6b7058902b600487b10f7e0f8caa0408580120212051c7b70e2a186a049c66f0eed023603e93ac8117017c25340858006037a03fc0090032101c1078d60807300e403f408391960f1c1c2407f91e220bc405882911320d5490488ed0aea47c2036c52f094a0ac2026c349120500de12684eb022e047c4638552806b1604147402380120064346400783ea0d12001c0030f261dfc3c48791006a008c00c806d03e2450c01b83ab076a2a143a286f513d21bcca4280072a2e391c9de403780061e4c3c8806d03e217e43bf80230032144432a80370dda0b44150403780061e443c9806d03e200d428885f9006e008c00c804d03ea14dc9c389c906c647f49c485da80db00d40198003006e008c00c806d00fe01340fa93cd05c501fe00185f90efe0084a45841280db00d400185f90f120eac1da8745004219f2026c77f0f1218ec2e84037806a2d8c001403580061e443c98035009a022a01ac00300da023401a81d5008e14441c8403580fe01b404280030f26008c00c8035006e01ac3fa8ff521ba0d3c81e40378efe1e2401081c700c61c5c150403580da020c98d808500061e4c3c88381006a1b2437886c5006d00d62fc8035004201f438040358bf21e4c3c48ed70dea1fd401a84cf0cf9023603680030f261e44011808c80ff01b400187930f22008c03f808d843219c44d6407f80da020c00187930f22008c00c92e5061a023445881d5008e0e42036c0030f261e448d1809301461efc186802300061e443c981f100da028a031c2c30596018c4ba406d8d861efc2fc877f0f1201fc288806d0e025214161847b12e901fe36185f90e7201fc38040a38006028c37693b28147000c3bf8789029a0f8c3c9879103e2024c98d8e47228617e401180190bc222ec30e82c3277a5052049c0030f261e440f885f90efe1e2401180190125021600185f90f261dfc3c487910046006404281f1077a024e33480930d9245444fd82110c2618742d482d9296d024e33480030f261dfc3c4802300324e2457e82e50126053445886e2812719a42fc87bf0d860abc4fd4085804612d404180030f26008404286750006008c00c86b1042102362fc89ad29160c32042c3af156a2212041c0030bf21dfc3c4802300324e2c5308669145e4e2436489fb090209f42d493d0800300044114037806a00dc2b28bb280db08842444037966e00d64968339066e3f62003d31b0dc62112001c023096a001c0018127006a163c29e4035806a001c0018023003201b404180370fbe1adc16182cb00c6021432686b10bb9021604281f0810736e401a8083000e000c011808d0f1e1e1c8e78b190016087c14980e309690236036808b8bfa49940f8408380da00d46dc80832636100c9c581f0810701b4ab185fd006a) (ReplayFast.packedGroup 6 0x14c45bf8a8905ba2e44040947680af24ec4bd40358b0e158c01a80570b0a273c5c5952b1512023452c80cd01362e54983886b10021674085409b81be1d8c4c68f9d0cea19dc3c987df02c61adc2ee814d0e2202fc1d680c0811b2a241138009172a2d14a96930701a221ac40e808d0316181c0e1408d80122e549838867114e2a248ec84b7098e2e440b6851f0f4e4c5a02bcaef006b158c2bf8a0918c229e401a8009148a0b0406f8ae70012020404d8eec806b29e4119876315e212d45739365118221b402b87dd0dea22bc1f08035011a1d541c094cc811b00cc1198af126ca015c2988aeb02da257438387130a4209dc2228f4680af2bc405f88250746134a023cf771f5613cc7cf401f803e011c04680210a71007e06c851103c2007c0f181c901660354089842d02ea0a0a023c1e1003e036c023853101b203540898644808f036c0f0801f03c607240ea8047180e2a0402b812301aa044c0a2813101f2046414140e580b6053a029c0532341015e10480568097012c17f40e1a42e29aa06eca2d155d035e33b862e808b011442a40cb8f7e183a062c7b70a8d030e008927c80af086431b40418066110415c884326fa005402f805715f2010436688fb060e000c00b80db070219fc8ee8845077a000c1e095e5122a4f0c2ae8b64818353e47cd40bf972e2d1c05f8af30afe030415f8b9b017e2bcc11680c3118216ba061c86d1b7d030605f8af3168e03040048a5b168e02fc579857f019608b406193570219030e05f8af303fe4cba060c3ff064102fe5a38003173e0fec49c40b988d2039a051c765110e0692050c4070006101204ec0e901d630149b48c3a81230024046408fabfe3224243408b8e7a1244353407b941a0de203bd0411e2a11ac82540758bfa0dfc3018793291a104a039c0891595018e032808a80c30d2c394934480af142c03040558efe018a028c0cd019e107a027c01b0f1a1e143c8803500ae1e143c6801b0f2e013c1d9805500a2002433e8667006a38f404f94251a7e473c0058073017a1c8410b806b0c360392039cab50146593c41e40558bfa01463c2878d006a002400187970f22158c0ca85890a160d0c3a892a50f221e5c02783b3001225443c2878d006a000c04f85b107ce04ec4e28373017a0282027c7850f1a00d4004801b00061e5c3c885630d0a1904a4585fd257e0d0c1908eb70b5a24ba01ac5f1015a029200dc00300aa013c01a801b0f2e1e343c887731c7a20f425a81950b12142c27a80511fea17f4039948b023a514402483b30d6612ca039cfbd1f623ecc7db83530d7a1cda02ac7970f22006c027878d006a0154866800303361f344a8883d032a162402885fd291619f410386670856593a02ac0030a76015401a878d0f22065202ac0350f222c14027895100361e5c3c285890a16066c04f8185034624f430440518a160d0c0c28608809f002400d800301be066c7cd40358f1a1e1419e85f119aa0a6c357948a80371e343c2804f003617c403d401b80361ac433b87850f2e007c3c68675110e0ecc4a68085001220f402785330b1201f4500803512e2014200dc83d009e1e5c00f8791096a254400d859509461a742fe807514721a7a00dc3b3096a013c29e853b13e61624283852900365944ada84ea809f013c3c2829b015a0172027c797003e1e343c88641124e2c14866803108a2162428395252c5612d4b28811f017100de004867f0006502c04f89510066013c01b8117023e063402a865b0dea14c444e807307ce0272039c4050f2e1e1c36a8c8926e90156004867f022e047c01b940b12a2000c0c68843013e0ebc03984050f261e5c3c38055144a4c0a039c033011e024436885530eb900de02780090f9a027c4a88033011e01cc0708077045e0a4c019853b02f200dc8fe407780121f3433f809f0066023c03980bd0dea177c149404f80121f3404f8033011e01cc03b80e10a7a02f4149804f25f502f633f87170a1e2c1203bc53d013e00244a8940b0cfe000c58c865b00ee0c9c05e87390a1d02f620288431d7a0e040af866f07ce07dc85e81a70cd60b3c6114077801219fc001815f013e2544019808f012204ec3b281490f261e5c03b88ab0e0a0f5c09b84ea81770e1c26b40b7963e06ca05ac50d0cfd02a60e581d70289029614d807b867a3352008c5f52376004401540399f723edc7de80391ef9015e0fa8b0501e501561e28552805b2e3c5cc8583171500067358e3d0bf646ec0058001005a1e3c3c3861b0a52552c286402d800217ec8dd801100160bcc33f93ad1c5a1a3423085290d720532000c0bb0bf646ec0068db9238e502c8c9930d09be02d405485d9000200b402a80570bda0d44adb87750ae223ac90488310eda3ba41538f7880af40140dd812b069e054c404882d00ae029403d82ab0a7e57948c340a59df60a9c7eb4057869e4f3c46f82ef1fad01562ec8db9238e02d4a0580bb01520004016930d1fee01547e3848f2c0245a202ac4df016a36e401c829513623cac0d98531076900b602a802d1efe123cb00906480ab3e342479601210100b68c9802d1eea123cb008fe4805b15c42f28f8b091e580483f4001885217ec8dd800d1b72464c98684df10aa00047c490671fd242248438cc102561af42f28805113223b4260853f0a3a57940d9907d2066029423b80b68003)))) (q (q (ReplayFast.packedGroup 6 0x12942cc403b8d6e01442aa82d506ee119401d890080a31adc004937d015e3d1c20e829306da117c4b08053094a02a2023c06d0012250c005404187020232002c025064200ac00193ad1c5a017c007803500da1adc0048295000a007c0058bab19224df403b86dd00810016007802b00064eb40368009006a00140238cb912860c54a6d80ae808f00940158003275a38b402f800f006a01b435b8009052a002c5d583bd1922102c279804105ce00ee8d8803a8083238c56d403b88be1184252852300810016012802b00064eb4716805f001e005c01a806d0d6e002401d800500160ef403b809505ce46c4083944b0083074ca6840058d6e00240208979015e3d1c05b80048083000c004961b07ca25e4423403b804a0c840158003275a38b402f800f006a01b435b84210362002414a80e11686238c36e8047218e413414e82e9056d0096007803500da00ac00193ad1c5a005c00480210752017c0058293015e4df43528329030e02bc03883a9000600241c08025077a0f842b3803b156e0be460f403b8f9e043c784809c804b2e845de8a5d01d25932007c02b00064eb4716806d001200642fe9421284a46e448e8023001e1ae4012814d03e20dac03f402580da1ae42fe91b9001e36e40158003275a38b402f80230012006448e9421006a0ae4217836b00da1ae4015800303621adc03f88610165005e41e92e3006a4da41568051169201b401d86930056000c1c093ad00be1ae4012802104921cfc048832d15f61f040808523002e01041f28a1a8083269490c81f10282139c19f856c807700ac0018072804b0e2401a4017969200ec080400b907a005401a806d0082002c8e780af04f6211413f806f00ce005c0158003275a0c5435b83810d2207b425385c50bf6469404780a107ca0ef4012817a808300d402083a900da019400a94612bca015202fc06d001200649c284fd1bcd015635880628083005c0158003275a0ca400a805f00da00d415991dd108a002402082b90702505402a81a1011e21843dc806380c620f202ac0a1064a0ef4049405184fa4da2015c06d0012014401a807d00aa03b4015405580da002400c80510cee19d401a807d261a1ac402a86b701aa57d2039c06d0d7200d435b8db90896502c03983e280a301b400483fd081e037c1c080511f3901560f9805480db01b425a4091943e0982045c84712aa153c176896680db01b42fc883d01f612ac1bf850f2916032c253407395560b12036c035006e04c202ec669024900d602e8035096901761da930b00ba256c019806d0d4e00d403986b10d720064010873d0756022c2ee84ad0006028c0cd408b80660f8c225849113b901b635c86b1006a01cc0a683e300664c2c4ad838100da034c22583b5004224ec4fb809b143e02aa039c73f1a1501b600c86750cee02140018347058205a428683dd1f39017635886b92616256c01a80731102017441e806d03d24da406994e90a16346439f8249134a1b8c9ad83bc80db1ae402e8e2d0d6201cc80794e90a161cfc0d589230a6a01b42cc407380e6158c35c930b12b600d41c08033076a0eac01087450896268404895371276106c045895481231cf406e81f7019e2cc2045c0cf12dd01ce35c805d8f0a19dc33a80350032058c04b8887076100d601a930b013e00240688073077a017201ac09f001200d4068807300ba1a24045828d016900d601a8663013e00244a4808b00ba01ca01ac091001200d204dc03300ed022e985829917560ef4900803301ae022c04d40d7813e271c068930b013e0e04039805d077a480414c8033051a035c39e86a7016a12445d540b5aa3a02d206bc09f01ad01ce06882992616027c1c08ebd03d2026c03980d7877a0f844828f09169d0346048803480e729fc4c38b3280bb25b4019809f0f9a271c14791e300161564a048f46806b027c1c0939f0f9a15bc039805d006a107c0688ebd03d208ac59940738ade1f349cf81151cd619fc019930b013e0e041f0829d13ca1e4c3c3956300e63af40f488f3169a146c50c8f4704921dea039c265051e0a2c03992e300d23d1c343405d8ade1f349cf8e6b2616027c02e80d1845e0a3a02ec09f2a0e00cc75e81e900ba02ac5a6405d909254a2015c0df003200ac9868019096a017406a8fa7078203442a481fc81ab1ae441e859b0b2619dc33a8097028614ca068c57718ee15fc59340cd8ec21d7c48c89a8812f19dc33a809681471adc35886750cee1f7c05585b10eca028c0ef899501ad014602880cd01a229a2066ca4f29522942059c3e5053e02ae7a190f5108e11a400090ee80ef2dcc4aa807705d6259a04dc4b5172a00b404d8af10fb602cc3e8409b8006026c5bb87d104622e743ac83e9173a00b49a3409b81562e3404d80bf060624ec9808b948137026c3e883a316c20fdc9ce886710ca23bc473802d24e902ae0558b94816707145b040ab8fa202cc3e880ab16c102ce1cb8b6081572064a2d8af10137000c5ce408d8642556c5db40578f2a0a941518ef8806b2a8c02b8bf71772506c01a405797722fdc20f8397292d00d60018bfc805b00d40018057005902060c3867f00422c8a02bc20d00ae15f43e78a59046a2d7c387809b0f460204046409b80ae15f4387820d0f9e020402b820d0afa1c3c5af8a59046a251414480aa811b248405f408194b2) (ReplayFast.packedGroup 5 0x194019897900624df403e80c508c6325422d85c10f0a1dfc04c852307de01e41c7400781fa000c01b80070596509400680030016002433f804f04d500360018037000e0b24006800b002201ac85689af1e8d004601b8003000e0b2c04393630592003404f800b001200440e080bd042d0046a1280031e8e022c2a48b03240201d43cf4007800600240088007017a03ca008c0370006004400589648023000c14a930b1391003629e800908a200443a6855f0a7a14d400880090aae00dc24a80ad05361a24001800b019a1d8c3b2883d08925174b2780f328a20032008c4510a7a002433f8003001205aa005c5d90015003e00180c0801b09ac00d8198801738f4006940b1cd6000c0088db9261a502427b8045001e002c0638f731e3e0a947ad400f8022007a006cdb9261a0044007940b238e0004735800309be13dc2839409001a005c82f87f30039005e8c98003004a005c8448023211500960018feb1fd2008e154801c802f06041a680171f0e421483c81bd055211a40724017869a060423a82d3210e14fc2a095e520fd003e0088003001e093c3f9400fab66003c986401580060b2a007c24f2816000c007802d00220b2a007c507001e000c00b8023002a00448c740238022462200bc01122a9005635e85ed0a0e137c00791c7009a1aa45838773105a235c3738725002a40a40618181280100562fd86b708b9003e017940b238e000473580030c4e0a9c2f480232b664c3426f8507002e502400a800f0d7a00940268b0727d23292012c24f1fea00e4064899c80470a9c313824f2816007e001801d859600b200bd157230a02e4802400f802a003c7fa902108d20182007c23f11e2003c41440158096454c0309182801f10a409584750fc6016c8a5400b80ae1e6a002c103095e03fc01340038056000c0028c5b0bf601b401a8017271617f42fc866905c20edc422801d002a51e49d68e2d0d6e00241c086b90d62224c0578611062a236c1e5803d15da20445688053107a14ec29e82750dd6147429184df08d6214a002c01f0056000c9d68e2d00da00142fd80230012006448e800f002e00d435c940b015e002c308401f9cd60016012800f0056000c9d68e2d00da002402f803d000a1ae4358803b003e020465c80830aa900ee01a806d0056005c0018e2d275a003c012804700be00f4002803b0d6e108400486a1052a2eac5b98c910cae1b6426f843910e61fa42da86db181a29d40cb8c86807b00ac00193ad1c5a017c0238017006a01b402086b70842000c3508295007656545f19103223e413401e8255265620ac2c187e9223a57446cb909b22160a4c1b6845f0112)) (q (ReplayFast.packedGroup 4 0x129c10581030426473435b800900320084a6d853b01c60944265892b00920b2c71685f6801f002c008800f052a199c35c86b70012000c34085fd0bf2021c01f89790026065426f801703363e7c7bd838724d9005e33386810bf20024001800f010e002c35b85fd007e00444bc8001002600240fe8387149100460078295107a199c35b869100020024001800b0d0217f42fc8087007e224c00883c9017500460048893090e25e41359609066a162c20783fd0ffd003e019800d0d6e0024333846f00061a042fe8aaf1676295c5c28b7f019e08dc2be84930b650036005849700030024001800d2b2e00040718ec715ad003600788fd0a92502c0068003078200442cb80130e11004600788fd0a92502c00683e5080e286a007c003001e1adc16480110bfa06cc294800d002b1ae40144011801e1adc00a400f8d22003c00185f10d6a02944b58665052e01ec8d68010801f000c00791e30023002c071400f8d220034004801900061a2c034810126d219a4295852308ae46b41bd86b90a920534103843307a217f42fc8cfb12c609cc557855b017e003c1b282c0801b002400c80030cee000400686910022038c037862b08e1004600686910cee002400c800300ca00cc35b807d08e200c43158058801b00043ef80090032000cacb80e31d8e) (q (ReplayFast.packedGroup 2 0xd1c29e842f00fa00cc00680b104d5000641e86b90d6e1a440008003001e47342538103001638b400287b700220a4c23d8a3a8023002402180e2800b000441e800f239a1a44253820b0432017471680110016000c35b80090032005413985fd0a7a2b74002840f014d004641e800b0d72000c3488001001e) (ReplayFast.packedGroup 0 0x384b5107a000400580850d6e002400c8003006219d433b86b90d22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33207 : (runProg 6 (evenMask 217) (s33207,get4 s33207 0) p33207).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h76 h86 h88 h90 h96 h100 h102 h104 h108 h112 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s33207 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3397,(R (R Z7091 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z735 15),(R Z4476 u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1520,(R Z5419 u90 90),Z1520,Z1520⟩,⟨(R u113 Z2576 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z159,Z3652,Z7271,Z159⟩,⟨Z952,(R (R Z4923 u76 76) u90 90),Z952,Z952⟩,⟨(R Z1918 u102 102),(R (R Z5779 u100 100) u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u118 (R (R Z2804 u86 86) u102 102) 118),Z6520,(R u118 (R (R Z2804 u86 86) u102 102) 118),(R u118 (R (R Z2804 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u79 Z343 79),Z3876,(R (R Z7528 u24 24) u88 88),(R u79 Z343 79)⟩,⟨Z1167,(R Z5080 u86 86),Z1167,Z1167⟩,⟨Z2169,Z6040,Z2169,Z2169⟩,⟨(R Z3015 u90 90),Z6733,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z579,(R Z4214 u100 100),Z7773,Z579⟩,⟨Z1394,(R Z5274 u100 100),Z1394,Z1394⟩,⟨Z2364,(R (R Z6179 u24 24) u88 88),Z2364,Z2364⟩,⟨Z3209,Z6907,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3460,Z7141,(R u65 Z30 65)⟩,⟨(R u79 Z755 79),(R Z4657 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1659,(R (R Z5522 u90 90) u100 100),Z1659,Z1659⟩,⟨(R u113 Z2635 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3706,Z7334,(R u1 Z195 1)⟩,⟨Z980,(R (R (R Z4948 u76 76) u86 86) u112 112),Z980,Z980⟩,⟨(R u104 Z2007 104),Z5943,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2859,Z6560,Z2859,Z2859⟩⟩,⟨⟨(R Z400 u88 88),Z3990,Z7567,(R Z400 u88 88)⟩,⟨Z1273,Z5135,Z1273,Z1273⟩,⟨(R Z2214 u44 44),Z6070,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3063 127),Z6760,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4264 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 Z1412 32),(R (R Z5313 u86 86) u90 90),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6204,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3235 63),(R (R Z6950 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3528,(R (R Z7205 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4747 u76 76) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1762 u100 100),(R (R Z5568 u90 90) u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2672,Z6436,Z2672,Z2672⟩⟩,⟨⟨Z244,Z3764,(R (R Z7402 u24 24) u88 88),Z244⟩,⟨(R Z1017 u88 88),(R Z4988 u76 76),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2107,Z5978,Z2107,Z2107⟩,⟨(R u49 Z2932 49),Z6600,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z459,(R (R Z4068 u76 76) u90 90),Z7646,Z459⟩,⟨Z1298,(R Z5202 u86 86),Z1298,Z1298⟩,⟨Z2300,Z6111,Z2300,Z2300⟩,⟨Z3108,(R (R Z6794 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨Z691,(R Z4316 u90 90),Z691,Z691⟩,⟨(R Z1471 u31 31),(R (R Z5342 u86 86) u100 100),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2524 49),Z6252,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3258 127),Z6984,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,Z7237,(R u65 Z116 65)⟩,⟨(R Z914 u90 90),(R (R Z4789 u86 86) u100 100),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1815 u100 100),(R Z5615 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2719 49),Z6464,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3831,(R (R Z7503 u24 24) u88 88),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1071 u86 86),(R Z5059 u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2141,Z6006,Z2141,Z2141⟩,⟨Z2986,Z6692,Z2986,Z2986⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4128 u86 86),Z7696,(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1364 u31 31),(R Z5232 u90 90),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2347,Z6136,Z2347,Z2347⟩,⟨(R u127 Z3152 127),Z6828,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z714,(R Z4400 u90 90),Z714,Z714⟩,⟨Z1500,(R (R Z5380 u86 86) u100 100),Z1500,Z1500⟩,⟨(R u113 Z2540 113),Z6316,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3295 127),Z7043,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3417,Z7096,(R u1 Z18 1)⟩,⟨(R u79 Z743 79),Z4502,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5436,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2596 49),(R (R Z6370 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z164,Z3666,Z7289,Z164⟩,⟨Z963,(R (R Z4933 u76 76) u112 112),Z963,Z963⟩,⟨Z1923,(R Z5788 u100 100),Z1923,Z1923⟩,⟨(R u63 Z2815 63),Z6534,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z353,Z3881,(R (R Z7536 u24 24) u88 88),Z353⟩,⟨(R Z1176 u88 88),(R Z5086 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2174 108),(R (R Z6047 u24 24) u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3024 63),Z6737,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4232,Z7837,(R Z591 u44 44)⟩,⟨Z1398,(R Z5288 u112 112),Z1398,Z1398⟩,⟨Z2380,Z6187,Z2380,Z2380⟩,⟨(R u118 Z3214 118),Z6913,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩⟩,⟨⟨⟨Z35,Z3488,Z7167,Z35⟩,⟨(R u15 Z760 15),Z4692,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5530 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2655,Z6406,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z207 1),Z3724,Z7359,(R u1 Z207 1)⟩,⟨Z990,(R (R Z4966 u76 76) u90 90),Z990,Z990⟩,⟨(R u104 Z2066 104),Z5956,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),Z6571,(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4012 u100 100),Z7587,(R u1 Z414 1)⟩,⟨(R Z1285 u90 90),(R (R Z5153 u100 100) u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 Z2223 108),Z6086,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3086,Z6767,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4276 u86 86) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1429,(R (R Z5323 u86 86) u112 112),Z1429,Z1429⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6219,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3244 63),(R (R Z6956 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3536,(R (R Z7211 u24 24) u88 88),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4754 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1773,(R (R Z5573 u90 90) u112 112),Z1773,Z1773⟩,⟨Z2682,Z6446,Z2682,Z2682⟩⟩,⟨⟨(R u38 Z256 38),Z3773,Z7440,(R u38 Z256 38)⟩,⟨(R Z1021 u88 88),(R (R (R Z5017 u76 76) u100 100) u112 112),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2112,Z5984,Z2112,Z2112⟩,⟨(R u113 Z2947 113),Z6619,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z472,(R (R Z4084 u76 76) u100 100),Z7654,Z472⟩,⟨Z1302,(R Z5207 u86 86),Z1302,Z1302⟩,⟨Z2326,Z6118,Z2326,Z2326⟩,⟨Z3112,(R (R Z6800 u24 24) u88 88),Z3112,Z3112⟩⟩,⟨⟨Z702,Z4350,Z702,Z702⟩,⟨Z1481,(R Z5350 u86 86),Z1481,Z1481⟩,⟨(R u113 Z2528 113),Z6264,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3263 127),Z6992,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,Z7245,(R u65 Z127 65)⟩,⟨Z925,(R Z4798 u86 86),Z925,Z925⟩,⟨Z1828,Z5650,Z1828,Z1828⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6480,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3848,(R (R Z7509 u24 24) u88 88),(R u15 Z308 15)⟩,⟨Z1081,Z5066,Z1081,Z1081⟩,⟨Z2145,Z6016,Z2145,Z2145⟩,⟨Z2990,Z6713,Z2990,Z2990⟩⟩,⟨⟨(R u15 Z517 15),Z4142,Z7711,(R u15 Z517 15)⟩,⟨Z1370,(R Z5237 u100 100),Z1370,Z1370⟩,⟨Z2351,Z6146,Z2351,Z2351⟩,⟨(R u127 Z3163 127),Z6836,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z718,(R Z4412 u90 90),Z718,Z718⟩,⟨(R u32 Z1504 32),(R Z5398 u86 86),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2545 49),Z6338,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3320,Z7049,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3434,Z7106,(R u65 Z22 65)⟩,⟨(R u79 Z747 79),(R Z4566 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5509 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),(R (R Z6379 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z179,Z3682,(R (R Z7309 u24 24) u88 88),Z179⟩,⟨Z967,(R (R (R Z4938 u76 76) u86 86) u90 90),Z967,Z967⟩,⟨(R u38 Z1942 38),Z5841,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2840 127),Z6540,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z3918 u90 90),(R (R Z7543 u24 24) u88 88),(R (R Z379 u24 24) u40 40)⟩,⟨Z1235,(R (R Z5105 u90 90) u100 100),Z1235,Z1235⟩,⟨(R u108 Z2178 108),Z6056,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3045 127),Z6747,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4244,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1402,(R Z5299 u112 112),Z1402,Z1402⟩,⟨(R (R Z2395 u102 102) u112 112),Z6194,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u118 Z3220 118),(R (R Z6932 u24 24) u88 88),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3496,Z7177,(R u1 Z39 1)⟩,⟨(R u32 (R u15 Z764 15) 32),(R Z4712 u112 112),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5546 u90 90) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2664,Z6412,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z225 65),Z3741,Z7376,(R u65 Z225 65)⟩,⟨Z1000,(R (R (R Z4975 u76 76) u90 90) u112 112),Z1000,Z1000⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z5962,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u118 (R u104 Z2888 104) 118),Z6580,(R u118 (R u104 Z2888 104) 118),(R u118 (R u104 Z2888 104) 118)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4036 u112 112),Z7629,(R u65 Z437 65)⟩,⟨Z1290,Z5190,Z1290,Z1290⟩,⟨(R u108 Z2271 108),Z6098,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3096 u44 44),Z6780,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z671,(R Z4294 u86 86),Z671,Z671⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R (R Z5330 u86 86) u90 90) u100 100),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2478 u40 40),Z6224,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3250 127),Z6971,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3553,Z7216,(R u65 Z71 65)⟩,⟨Z875,Z4767,Z875,Z875⟩,⟨Z1788,(R (R Z5581 u90 90) u112 112),Z1788,Z1788⟩,⟨Z2691,Z6454,Z2691,Z2691⟩⟩,⟨⟨(R u38 Z267 38),Z3797,(R (R Z7489 u24 24) u88 88),(R u38 Z267 38)⟩,⟨Z1031,(R Z5037 u76 76),Z1031,Z1031⟩,⟨Z2122,Z5991,Z2122,Z2122⟩,⟨(R u113 Z2956 113),Z6659,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z483,(R (R Z4106 u76 76) u112 112),Z7663,Z483⟩,⟨Z1306,(R Z5222 u90 90),Z1306,Z1306⟩,⟨Z2338,Z6124,Z2338,Z2338⟩,⟨(R u108 Z3116 108),Z6814,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z706,Z4366,Z706,Z706⟩,⟨Z1491,(R Z5356 u86 86),Z1491,Z1491⟩,⟨(R u113 Z2532 113),Z6284,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3269 63),Z7012,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z141,Z3632,Z7253,Z141⟩,⟨Z935,(R Z4824 u90 90),Z935,Z935⟩,⟨(R u38 Z1873 38),(R Z5761 u100 100),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2744 113),Z6492,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3861,(R (R Z7514 u24 24) u88 88),(R u15 Z318 15)⟩,⟨(R (R Z1098 u24 24) u54 54),Z5070,(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z2155,Z6026,Z2155,Z2155⟩,⟨Z2997,Z6720,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z550 79),(R Z4189 u86 86),Z7735,(R u79 Z550 79)⟩,⟨Z1381,Z5245,Z1381,Z1381⟩,⟨(R u38 Z2356 38),Z6158,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3175,Z6870,Z3175,Z3175⟩⟩,⟨⟨Z722,Z4424,Z722,Z722⟩,⟨Z1510,(R (R Z5404 u86 86) u112 112),Z1510,Z1510⟩,⟨(R u118 (R u113 Z2568 113) 118),(R (R Z6350 u24 24) u88 88),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3335,(R (R Z7068 u24 24) u88 88),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3452,Z7127,(R u65 Z26 65)⟩,⟨(R u79 Z751 79),(R Z4580 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),(R (R Z5517 u90 90) u112 112),(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,⟨(R u113 Z2624 113),(R (R Z6388 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3697,(R (R Z7317 u24 24) u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z973,(R (R Z4944 u76 76) u86 86),Z973,Z973⟩,⟨(R Z2001 u40 40),(R Z5859 u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2849 127),Z6555,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z390,Z3980,(R (R Z7556 u24 24) u88 88),Z390⟩,⟨Z1256,(R Z5113 u90 90),Z1256,Z1256⟩,⟨Z2182,Z6064,Z2182,Z2182⟩,⟨(R u127 Z3056 127),Z6752,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4256 u86 86),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u32 Z1407 32),(R Z5309 u112 112),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2399 u102 102),Z6199,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3226,(R (R Z6946 u24 24) u88 88),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3517,Z7198,(R u1 Z43 1)⟩,⟨(R u32 (R u15 Z768 15) 32),Z4728,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1736,(R (R Z5550 u90 90) u100 100),Z1736,Z1736⟩,⟨Z2668,Z6426,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z233 65),Z3760,(R (R Z7398 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z1010,(R Z4979 u76 76),Z1010,Z1010⟩,⟨Z2095,Z5970,Z2095,Z2095⟩,⟨(R u118 (R u104 Z2899 104) 118),Z6590,(R u118 (R u104 Z2899 104) 118),(R u118 (R u104 Z2899 104) 118)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4056 u76 76),Z7640,(R u65 Z447 65)⟩,⟨Z1294,(R Z5196 u86 86),Z1294,Z1294⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6104,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3101,Z6784,Z3101,Z3101⟩⟩,⟨⟨Z683,(R Z4306 u86 86),Z683,Z683⟩,⟨Z1452,(R (R Z5337 u86 86) u90 90),Z1452,Z1452⟩,⟨(R u49 Z2515 49),(R (R Z6238 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3254 127),Z6978,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3579,Z7224,(R u1 Z91 1)⟩,⟨Z889,(R Z4780 u112 112),Z889,Z889⟩,⟨Z1809,(R Z5586 u90 90),Z1809,Z1809⟩,⟨(R Z2697 u100 100),Z6459,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R Z294 u86 86),Z3826,(R (R Z7498 u24 24) u88 88),(R Z294 u86 86)⟩,⟨Z1048,(R (R Z5043 u76 76) u112 112),Z1048,Z1048⟩,⟨Z2133,Z5996,Z2133,Z2133⟩,⟨Z2977,Z6670,Z2977,Z2977⟩⟩,⟨⟨Z503,(R Z4116 u76 76),Z7688,Z503⟩,⟨Z1343,(R Z5228 u90 90),Z1343,Z1343⟩,⟨Z2342,Z6131,Z2342,Z2342⟩,⟨(R u63 Z3128 63),Z6820,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z710,(R (R Z4384 u90 90) u100 100),Z710,Z710⟩,⟨Z1495,(R (R Z5375 u86 86) u100 100),Z1495,Z1495⟩,⟨(R u113 Z2536 113),Z6298,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R Z7039 u24 24) u88 88),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨Z152,Z3641,Z7259,Z152⟩,⟨Z948,(R Z4904 u76 76),Z948,Z948⟩,⟨(R u38 Z1880 38),(R Z5771 u100 100),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6499,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R u79 Z334 79),Z3868,(R (R Z7522 u24 24) u88 88),(R u79 Z334 79)⟩,⟨Z1141,(R (R Z5074 u86 86) u90 90),Z1141,Z1141⟩,⟨(R u108 Z2165 108),Z6032,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3008,Z6728,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z557 79),Z4196,Z7756,(R u79 Z557 79)⟩,⟨Z1389,(R Z5269 u100 100),Z1389,Z1389⟩,⟨Z2360,Z6168,Z2360,Z2360⟩,⟨Z3200,Z6898,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z728 15),(R Z4456 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u32 Z1514 32),(R (R Z5413 u86 86) u112 112),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R (R Z6358 u24 24) u88 88),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3359,(R (R Z7085 u24 24) u88 88),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3399,(R (R Z7092 u24 24) u88 88),(R u1 Z6 1)⟩,⟨(R u15 Z739 15),Z4494,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1536,(R Z5424 u90 90),Z1536,Z1536⟩,⟨(R u113 Z2577 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z160,Z3654,Z7279,Z160⟩,⟨Z953,(R Z4924 u76 76),Z953,Z953⟩,⟨(R Z1919 u102 102),(R (R Z5783 u100 100) u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u118 (R (R Z2805 u86 86) u102 102) 118),Z6522,(R u118 (R (R Z2805 u86 86) u102 102) 118),(R u118 (R (R Z2805 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u79 Z344 79),Z3878,(R (R Z7530 u24 24) u88 88),(R u79 Z344 79)⟩,⟨Z1168,(R Z5081 u86 86),Z1168,Z1168⟩,⟨Z2171,Z6042,Z2171,Z2171⟩,⟨(R Z3016 u90 90),(R (R Z6734 u24 24) u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4216 u100 100),Z7783,(R Z588 u44 44)⟩,⟨(R u32 Z1395 32),(R Z5275 u100 100),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u38 Z2365 38),Z6182,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3210,Z6908,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3463,Z7144,(R u65 Z31 65)⟩,⟨(R u79 Z757 79),(R Z4658 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5525 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),(R (R Z6400 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3716,Z7340,(R u1 Z200 1)⟩,⟨Z984,(R (R Z4949 u76 76) u86 86),Z984,Z984⟩,⟨(R u104 Z2009 104),Z5951,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2880 u40 40) u54 54),Z6566,(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨Z406,(R Z3994 u90 90),Z7577,Z406⟩,⟨Z1274,Z5136,Z1274,Z1274⟩,⟨(R u108 Z2217 108),Z6071,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3068,Z6763,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z648 79),(R Z4266 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 Z1413 32),(R Z5315 u86 86),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6211,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3237 63),(R (R Z6951 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3530,(R (R Z7206 u24 24) u88 88),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4749 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1763 u102 102),(R Z5569 u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2673,Z6438,Z2673,Z2673⟩⟩,⟨⟨Z247,Z3765,(R (R Z7407 u24 24) u88 88),Z247⟩,⟨(R Z1018 u88 88),(R Z4989 u76 76),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2108,Z5980,Z2108,Z2108⟩,⟨(R u113 Z2940 113),Z6607,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z460,(R Z4072 u76 76),Z7648,Z460⟩,⟨Z1299,(R Z5203 u86 86),Z1299,Z1299⟩,⟨Z2302,(R (R Z6114 u24 24) u88 88),Z2302,Z2302⟩,⟨(R u108 Z3109 108),(R (R Z6795 u24 24) u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z692,Z4320,Z692,Z692⟩,⟨Z1478,(R Z5345 u86 86),Z1478,Z1478⟩,⟨(R u113 Z2525 113),Z6255,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3259 127),Z6988,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3614,Z7238,(R u65 Z117 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4792 u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1817,(R Z5616 u100 100),Z1817,Z1817⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6470,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3832,(R (R Z7504 u24 24) u88 88),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1072 u86 86),Z5060,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2142,Z6008,Z2142,Z2142⟩,⟨Z2987,Z6698,Z2987,Z2987⟩⟩,⟨⟨(R Z510 u90 90),Z4130,Z7701,(R Z510 u90 90)⟩,⟨(R Z1366 u31 31),(R Z5233 u90 90),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2348,Z6138,Z2348,Z2348⟩,⟨(R u127 Z3153 127),Z6829,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z715,(R Z4404 u90 90),Z715,Z715⟩,⟨(R u32 Z1501 32),(R (R Z5381 u86 86) u100 100),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2541,Z6318,Z2541,Z2541⟩,⟨Z3317,Z7044,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3418,Z7097,(R u65 Z19 65)⟩,⟨(R u79 Z744 79),Z4504,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5447,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2597 49),(R (R Z6371 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z165,Z3670,Z7291,Z165⟩,⟨Z964,(R Z4934 u76 76),Z964,Z964⟩,⟨(R u38 Z1929 38),(R Z5819 u112 112),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z2826 63),Z6535,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3883,(R (R Z7538 u24 24) u88 88),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1177 u88 88),(R Z5087 u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2175 108),(R (R Z6048 u24 24) u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3025 63),Z6739,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z618,Z4234,Z7839,Z618⟩,⟨(R u32 Z1399 32),(R Z5294 u112 112),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2381,Z6188,Z2381,Z2381⟩,⟨Z3215,Z6914,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,Z7169,(R u1 Z36 1)⟩,⟨(R u32 (R u15 Z761 15) 32),(R Z4696 u112 112),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5531 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2656,Z6408,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z212 1),Z3733,Z7361,(R u1 Z212 1)⟩,⟨(R Z996 u24 24),(R (R (R Z4969 u76 76) u90 90) u100 100),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112),Z5958,(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6572,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z415 1),Z4024,Z7596,(R u1 Z415 1)⟩,⟨(R Z1286 u90 90),(R Z5156 u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 Z2224 108),Z6088,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3093,Z6768,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z659 79),(R Z4282 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5326 u86 86),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6220,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R Z6958 u24 24) u88 88),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3538,(R (R Z7212 u24 24) u88 88),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4758 u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1785,(R (R Z5577 u90 90) u112 112),Z1785,Z1785⟩,⟨Z2684,Z6448,Z2684,Z2684⟩⟩,⟨⟨Z261,Z3774,Z7444,Z261⟩,⟨(R Z1022 u88 88),(R (R Z5019 u76 76) u100 100),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2113,Z5986,Z2113,Z2113⟩,⟨(R u113 Z2952 113),Z6620,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z475,(R Z4098 u76 76),Z7656,Z475⟩,⟨Z1303,(R Z5208 u90 90),Z1303,Z1303⟩,⟨Z2327,Z6119,Z2327,Z2327⟩,⟨(R u108 Z3113 108),(R (R Z6802 u24 24) u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z703,Z4352,Z703,Z703⟩,⟨Z1482,(R Z5351 u86 86),Z1482,Z1482⟩,⟨(R u113 Z2529 113),Z6272,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3265 63),Z6998,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,Z7247,(R u65 Z128 65)⟩,⟨Z926,(R (R Z4816 u90 90) u100 100),Z926,Z926⟩,⟨Z1834,(R (R Z5668 u100 100) u112 112),Z1834,Z1834⟩,⟨(R u113 Z2738 113),Z6482,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3849,(R (R Z7511 u24 24) u88 88),(R u15 Z309 15)⟩,⟨Z1082,Z5067,Z1082,Z1082⟩,⟨Z2146,Z6018,Z2146,Z2146⟩,⟨Z2991,Z6714,Z2991,Z2991⟩⟩,⟨⟨(R u15 Z518 15),(R Z4176 u112 112),Z7727,(R u15 Z518 15)⟩,⟨Z1371,Z5240,Z1371,Z1371⟩,⟨Z2352,Z6148,Z2352,Z2352⟩,⟨(R u127 Z3164 127),Z6848,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z719,(R Z4414 u90 90),Z719,Z719⟩,⟨Z1505,(R (R Z5399 u86 86) u112 112),Z1505,Z1505⟩,⟨(R u49 Z2549 49),Z6339,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3324,Z7050,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3436,Z7107,(R u65 Z23 65)⟩,⟨(R u79 Z748 79),(R Z4568 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5511 u90 90) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2621 113),(R (R Z6380 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3683,(R (R Z7310 u24 24) u88 88),(R Z188 u76 76)⟩,⟨Z969,(R (R Z4939 u76 76) u86 86),Z969,Z969⟩,⟨(R (R (R u38 Z1948 38) u40 40) u54 54),(R Z5843 u112 112),(R (R (R u38 Z1948 38) u40 40) u54 54),(R (R (R u38 Z1948 38) u40 40) u54 54)⟩,⟨(R u127 Z2841 127),Z6546,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z380,(R Z3934 u100 100),(R (R Z7545 u24 24) u88 88),Z380⟩,⟨Z1236,(R Z5108 u90 90),Z1236,Z1236⟩,⟨Z2179,Z6058,Z2179,Z2179⟩,⟨(R u127 Z3049 127),Z6749,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4247,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1404,(R Z5303 u112 112),Z1404,Z1404⟩,⟨(R (R Z2396 u102 102) u112 112),Z6195,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u118 Z3221 118),Z6936,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3498,Z7184,(R u1 Z40 1)⟩,⟨(R u15 Z765 15),(R Z4716 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1712,(R (R (R Z5547 u90 90) u100 100) u112 112),Z1712,Z1712⟩,⟨Z2665,Z6414,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z226 65),Z3756,Z7385,(R u65 Z226 65)⟩,⟨Z1004,(R (R Z4976 u76 76) u90 90),Z1004,Z1004⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),Z5963,(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u104 Z2891 104),Z6586,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z440 65),Z4042,Z7631,(R u65 Z440 65)⟩,⟨Z1291,(R Z5193 u86 86),Z1291,Z1291⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z6100,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R Z3097 u44 44),Z6781,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z676,(R (R Z4298 u86 86) u112 112),Z676,Z676⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z5333 u86 86) u90 90),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6230,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3251 127),Z6972,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z88,Z3560,Z7217,Z88⟩,⟨Z885,(R Z4768 u86 86),Z885,Z885⟩,⟨Z1789,(R (R Z5582 u90 90) u112 112),Z1789,Z1789⟩,⟨(R Z2694 u100 100),Z6455,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z268,Z3799,(R (R Z7490 u24 24) u88 88),Z268⟩,⟨Z1032,(R (R Z5038 u76 76) u112 112),Z1032,Z1032⟩,⟨Z2125,Z5992,Z2125,Z2125⟩,⟨(R u113 Z2958 113),Z6662,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z484,(R (R Z4108 u76 76) u112 112),Z7674,Z484⟩,⟨Z1307,(R Z5223 u90 90),Z1307,Z1307⟩,⟨Z2339,Z6126,Z2339,Z2339⟩,⟨(R u108 Z3117 108),Z6817,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z707,(R Z4372 u90 90),Z707,Z707⟩,⟨Z1492,(R (R Z5359 u86 86) u112 112),Z1492,Z1492⟩,⟨(R u113 Z2533 113),Z6292,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3270 63),Z7031,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z146,Z3633,Z7254,Z146⟩,⟨Z939,(R (R Z4864 u100 100) u112 112),Z939,Z939⟩,⟨(R u38 Z1874 38),(R Z5768 u100 100),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2745 113),Z6494,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3863,(R (R Z7518 u24 24) u88 88),(R u15 Z320 15)⟩,⟨(R (R Z1100 u24 24) u54 54),Z5071,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2156,Z6028,Z2156,Z2156⟩,⟨Z3002,Z6721,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z551 79),(R Z4190 u86 86),Z7738,(R u79 Z551 79)⟩,⟨Z1382,(R Z5248 u100 100),Z1382,Z1382⟩,⟨(R u38 Z2357 38),Z6159,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3177,Z6871,Z3177,Z3177⟩⟩,⟨⟨Z723,(R Z4432 u100 100),Z723,Z723⟩,⟨(R u32 Z1511 32),(R Z5407 u86 86),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u113 Z2569 113),(R (R Z6352 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3351,(R (R Z7082 u24 24) u88 88),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3454,Z7131,(R u65 Z27 65)⟩,⟨(R u79 Z752 79),(R Z4582 u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5518 u90 90),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2632 113),(R (R Z6390 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3699,(R (R Z7319 u24 24) u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z974,(R (R Z4945 u76 76) u86 86),Z974,Z974⟩,⟨(R Z2002 u40 40),(R Z5869 u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2850 127),Z6556,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u104 Z392 104),Z3982,(R (R Z7561 u24 24) u88 88),(R u104 Z392 104)⟩,⟨Z1257,(R Z5114 u90 90),Z1257,Z1257⟩,⟨Z2187,Z6066,Z2187,Z2187⟩,⟨(R u127 Z3057 127),Z6753,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4258 u86 86) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1408,Z5310,Z1408,Z1408⟩,⟨(R (R Z2400 u102 102) u112 112),Z6200,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u63 Z3232 63),(R (R Z6947 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,(R (R Z7202 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R u79 Z786 79),Z4732,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5562 u90 90) u112 112),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2669,Z6428,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z237 65),Z3761,(R (R Z7399 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z1011,(R (R Z4981 u76 76) u100 100),Z1011,Z1011⟩,⟨Z2099,(R (R Z5974 u24 24) u88 88),Z2099,Z2099⟩,⟨Z2912,Z6591,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4058 u76 76) u86 86),Z7642,(R u65 Z449 65)⟩,⟨Z1295,(R (R Z5198 u86 86) u100 100),Z1295,Z1295⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),Z6107,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112)⟩,⟨(R u108 Z3105 108),Z6789,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z688,(R Z4308 u86 86),Z688,Z688⟩,⟨Z1464,(R (R Z5338 u86 86) u90 90),Z1464,Z1464⟩,⟨(R u49 Z2516 49),(R (R Z6240 u24 24) u88 88),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3255 127),Z6979,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3585,Z7226,(R u1 Z92 1)⟩,⟨(R (R Z911 u86 86) u90 90),Z4782,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R Z1812 u100 100),Z5591,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2698 u100 100),Z6460,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R Z295 u102 102),Z3828,(R (R Z7500 u24 24) u88 88),(R Z295 u102 102)⟩,⟨Z1063,(R (R Z5052 u76 76) u112 112),Z1063,Z1063⟩,⟨Z2134,Z5998,Z2134,Z2134⟩,⟨Z2978,Z6672,Z2978,Z2978⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4120 u76 76),Z7689,(R (R Z506 u76 76) u90 90)⟩,⟨Z1355,(R Z5229 u90 90),Z1355,Z1355⟩,⟨Z2343,Z6132,Z2343,Z2343⟩,⟨(R u63 Z3137 63),Z6823,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z711,(R Z4390 u90 90),Z711,Z711⟩,⟨Z1496,(R (R Z5377 u86 86) u100 100),Z1496,Z1496⟩,⟨(R u113 Z2537 113),Z6308,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7040,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨Z155,Z3642,Z7264,Z155⟩,⟨Z949,(R (R Z4905 u76 76) u86 86),Z949,Z949⟩,⟨Z1891,(R Z5772 u100 100),Z1891,Z1891⟩,⟨(R u118 (R Z2801 u86 86) 118),Z6500,(R u118 (R Z2801 u86 86) 118),(R u118 (R Z2801 u86 86) 118)⟩⟩,⟨⟨(R u79 Z335 79),Z3873,(R (R Z7523 u24 24) u88 88),(R u79 Z335 79)⟩,⟨Z1142,(R Z5075 u86 86),Z1142,Z1142⟩,⟨(R u108 Z2166 108),Z6034,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3012,Z6730,Z3012,Z3012⟩⟩,⟨⟨(R Z562 u76 76),(R Z4200 u90 90),Z7758,(R Z562 u76 76)⟩,⟨Z1390,(R Z5271 u100 100),Z1390,Z1390⟩,⟨Z2361,Z6172,Z2361,Z2361⟩,⟨(R Z3201 u54 54),(R (R Z6903 u24 24) u88 88),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u15 Z730 15),Z4460,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u32 Z1515 32),(R (R Z5414 u86 86) u112 112),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R (R Z6359 u24 24) u88 88),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3372,(R (R Z7086 u24 24) u88 88),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3412,(R (R Z7094 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R (R u15 Z741 15) u31 31),(R Z4498 u112 112),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R Z5427 u90 90) u112 112),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨Z2594,(R (R Z6367 u24 24) u88 88),Z2594,Z2594⟩⟩,⟨⟨Z161,Z3656,Z7280,Z161⟩,⟨Z960,(R (R Z4927 u76 76) u100 100),Z960,Z960⟩,⟨(R Z1920 u102 102),(R (R Z5784 u100 100) u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2806,Z6530,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z346 79),Z3879,(R (R Z7531 u24 24) u88 88),(R u79 Z346 79)⟩,⟨Z1171,(R (R Z5084 u86 86) u112 112),Z1171,Z1171⟩,⟨Z2172,Z6043,Z2172,Z2172⟩,⟨(R Z3017 u90 90),Z6735,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R Z589 u44 44),Z4224,Z7793,(R Z589 u44 44)⟩,⟨Z1396,(R Z5276 u100 100),Z1396,Z1396⟩,⟨(R u38 Z2366 38),Z6184,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u118 Z3211 118),Z6909,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,Z7159,(R u65 Z32 65)⟩,⟨Z758,Z4676,Z758,Z758⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5528 u90 90) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2645,Z6402,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z201 1),Z3718,Z7350,(R u1 Z201 1)⟩,⟨Z985,(R (R Z4950 u76 76) u86 86),Z985,Z985⟩,⟨(R u104 Z2010 104),Z5954,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z2881 u24 24) u54 54),Z6568,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3996 u90 90),Z7578,(R u1 Z408 1)⟩,⟨(R Z1282 u90 90),Z5137,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2218 108),Z6072,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3071,Z6764,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z656 79),(R Z4268 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1414,(R (R Z5317 u86 86) u100 100),Z1414,Z1414⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6212,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3239 63),(R (R Z6953 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3531,(R (R Z7207 u24 24) u88 88),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4751,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1765,(R Z5570 u90 90),Z1765,Z1765⟩,⟨Z2678,Z6439,Z2678,Z2678⟩⟩,⟨⟨Z250,Z3767,(R (R Z7408 u24 24) u88 88),Z250⟩,⟨(R Z1019 u88 88),(R (R Z4992 u76 76) u100 100),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2109,Z5982,Z2109,Z2109⟩,⟨(R u113 Z2943 113),Z6615,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z462,(R Z4076 u76 76),Z7649,Z462⟩,⟨Z1300,(R (R Z5204 u86 86) u112 112),Z1300,Z1300⟩,⟨Z2313,(R (R Z6115 u24 24) u88 88),Z2313,Z2313⟩,⟨Z3110,(R (R Z6796 u24 24) u88 88),Z3110,Z3110⟩⟩,⟨⟨Z694,(R Z4332 u100 100),Z694,Z694⟩,⟨Z1479,(R Z5346 u86 86),Z1479,Z1479⟩,⟨(R u113 Z2526 113),Z6256,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3260 127),Z6989,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3615,Z7240,(R u65 Z118 65)⟩,⟨Z917,(R Z4794 u86 86),Z917,Z917⟩,⟨Z1821,(R Z5634 u112 112),Z1821,Z1821⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6472,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z300,Z3842,(R (R Z7506 u24 24) u88 88),Z300⟩,⟨(R Z1074 u86 86),Z5061,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2143,Z6014,Z2143,Z2143⟩,⟨Z2988,Z6706,Z2988,Z2988⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4136 u90 90),Z7702,(R (R Z511 u76 76) u90 90)⟩,⟨(R Z1367 u31 31),(R Z5234 u90 90),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2349,Z6139,Z2349,Z2349⟩,⟨(R u127 Z3154 127),Z6830,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z716,(R (R Z4406 u90 90) u112 112),Z716,Z716⟩,⟨(R u32 Z1502 32),(R (R Z5393 u86 86) u112 112),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2543 49),Z6326,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3318,Z7045,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3420,Z7098,(R u65 Z20 65)⟩,⟨(R u79 Z745 79),(R Z4560 u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5472 u100 100),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2598 49),(R (R Z6372 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z167,Z3672,(R (R Z7293 u24 24) u88 88),Z167⟩,⟨Z965,(R Z4935 u76 76),Z965,Z965⟩,⟨(R u38 Z1931 38),(R Z5824 u112 112),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2834 127),Z6536,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3885,(R (R Z7540 u24 24) u88 88),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1179 u88 88),(R Z5102 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2176 108),Z6050,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3035 63),Z6740,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4238 u112 112),Z7841,(R u15 Z620 15)⟩,⟨(R u32 Z1400 32),Z5295,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2384,Z6190,Z2384,Z2384⟩,⟨(R u118 Z3217 118),Z6916,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3493,Z7171,(R u1 Z37 1)⟩,⟨(R u15 Z762 15),Z4704,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5543 u90 90) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2657,Z6410,Z2657,Z2657⟩⟩,⟨⟨(R u1 Z213 1),Z3735,Z7367,(R u1 Z213 1)⟩,⟨Z998,(R (R Z4972 u76 76) u90 90),Z998,Z998⟩,⟨(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),Z5959,(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),Z6578,(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u1 Z426 1),Z4026,Z7604,(R u1 Z426 1)⟩,⟨Z1287,(R Z5174 u112 112),Z1287,Z1287⟩,⟨(R u108 Z2225 108),Z6090,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3094 u44 44),Z6776,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4284 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5327 u86 86) u90 90),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6222,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3248 127),Z6960,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3539,(R (R Z7214 u24 24) u88 88),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4761,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1786,(R Z5579 u90 90),Z1786,Z1786⟩,⟨Z2686,Z6450,Z2686,Z2686⟩⟩,⟨⟨(R u38 Z262 38),Z3793,Z7450,(R u38 Z262 38)⟩,⟨Z1023,(R (R Z5020 u76 76) u100 100),Z1023,Z1023⟩,⟨Z2115,Z5988,Z2115,Z2115⟩,⟨(R u113 Z2953 113),Z6626,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z481,(R Z4100 u76 76),Z7657,Z481⟩,⟨Z1304,(R Z5212 u100 100),Z1304,Z1304⟩,⟨Z2329,Z6120,Z2329,Z2329⟩,⟨(R u108 Z3114 108),(R (R Z6803 u24 24) u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z704,(R Z4354 u112 112),Z704,Z704⟩,⟨Z1483,(R (R Z5353 u86 86) u100 100),Z1483,Z1483⟩,⟨(R u113 Z2530 113),Z6280,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3267 63),Z7005,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,Z7248,(R u65 Z129 65)⟩,⟨Z927,(R (R Z4822 u90 90) u112 112),Z927,Z927⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5670 u100 100),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2739 113),Z6483,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3858,(R (R Z7512 u24 24) u88 88),(R u15 Z314 15)⟩,⟨Z1084,Z5068,Z1084,Z1084⟩,⟨Z2153,Z6019,Z2153,Z2153⟩,⟨Z2992,(R (R Z6717 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z519 15),Z4180,Z7729,(R u15 Z519 15)⟩,⟨Z1375,Z5241,Z1375,Z1375⟩,⟨(R u38 Z2353 38),Z6155,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3165 127),Z6852,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z720,(R Z4416 u90 90),Z720,Z720⟩,⟨Z1506,(R Z5400 u86 86),Z1506,Z1506⟩,⟨(R u49 Z2550 49),Z6346,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3325,Z7052,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3437,Z7117,(R u65 Z24 65)⟩,⟨(R u79 Z749 79),(R Z4572 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5514 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2622 113),(R (R Z6386 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3684,(R (R Z7311 u24 24) u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z970,(R (R Z4940 u76 76) u86 86),Z970,Z970⟩,⟨(R (R (R u38 Z1950 38) u40 40) u54 54),Z5845,(R (R (R u38 Z1950 38) u40 40) u54 54),(R (R (R u38 Z1950 38) u40 40) u54 54)⟩,⟨(R u127 Z2846 127),Z6547,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u104 Z383 104),(R Z3974 u76 76),(R (R Z7553 u24 24) u88 88),(R u104 Z383 104)⟩,⟨Z1248,(R (R Z5111 u90 90) u112 112),Z1248,Z1248⟩,⟨Z2180,Z6060,Z2180,Z2180⟩,⟨(R u127 Z3050 127),(R (R Z6750 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4250,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u32 Z1405 32),(R Z5307 u112 112),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2397 u112 112),Z6196,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3222,Z6938,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3500,(R (R Z7188 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R u32 (R u15 Z766 15) 32),(R Z4720 u112 112),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u38 Z1723 38),(R (R Z5548 u90 90) u100 100),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2666,Z6416,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z227 65),Z3758,Z7387,(R u65 Z227 65)⟩,⟨Z1005,(R (R Z4977 u76 76) u90 90),Z1005,Z1005⟩,⟨(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112),Z5964,(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112)⟩,⟨(R u118 Z2896 118),Z6587,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u65 Z441 65),Z4048,Z7633,(R u65 Z441 65)⟩,⟨Z1292,(R (R Z5194 u86 86) u90 90),Z1292,Z1292⟩,⟨(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),Z6102,(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112)⟩,⟨Z3099,Z6782,Z3099,Z3099⟩⟩,⟨⟨Z677,(R (R Z4300 u86 86) u112 112),Z677,Z677⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5335 u86 86) u90 90),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2509 49),Z6232,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3252 127),Z6974,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,Z7218,(R u1 Z89 1)⟩,⟨Z887,(R Z4770 u90 90),Z887,Z887⟩,⟨Z1791,(R (R Z5583 u90 90) u112 112),Z1791,Z1791⟩,⟨Z2695,Z6456,Z2695,Z2695⟩⟩,⟨⟨Z275,Z3800,(R (R Z7491 u24 24) u88 88),Z275⟩,⟨Z1037,(R Z5039 u76 76),Z1037,Z1037⟩,⟨Z2130,Z5994,Z2130,Z2130⟩,⟨Z2961,Z6663,Z2961,Z2961⟩⟩,⟨⟨Z485,(R Z4112 u76 76),Z7682,Z485⟩,⟨Z1308,(R (R Z5225 u90 90) u100 100),Z1308,Z1308⟩,⟨Z2340,Z6128,Z2340,Z2340⟩,⟨Z3119,Z6818,Z3119,Z3119⟩⟩,⟨⟨Z708,(R Z4374 u90 90),Z708,Z708⟩,⟨Z1493,(R Z5361 u86 86),Z1493,Z1493⟩,⟨(R u113 Z2534 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7033,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨Z149,Z3637,Z7256,Z149⟩,⟨Z940,(R Z4867 u100 100),Z940,Z940⟩,⟨(R u38 Z1875 38),(R Z5769 u100 100),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u118 Z2781 118),Z6496,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u79 Z328 79),Z3864,(R (R Z7519 u24 24) u88 88),(R u79 Z328 79)⟩,⟨(R (R Z1102 u24 24) u54 54),Z5072,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R u108 Z2163 108),Z6030,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3003,Z6722,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z555 79),(R Z4191 u86 86),Z7740,(R u79 Z555 79)⟩,⟨Z1387,(R Z5254 u112 112),Z1387,Z1387⟩,⟨Z2358,Z6160,Z2358,Z2358⟩,⟨Z3196,Z6884,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z726 15),Z4440,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u32 Z1512 32),(R (R Z5408 u86 86) u112 112),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u113 Z2570 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3352,(R (R Z7083 u24 24) u88 88),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3456,Z7133,(R u65 Z28 65)⟩,⟨(R u79 Z753 79),(R Z4634 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),(R Z5519 u90 90),(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨(R u113 Z2633 113),(R (R Z6391 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3703,Z7329,(R (R Z193 u76 76) u100 100)⟩,⟨Z978,(R (R Z4946 u76 76) u86 86),Z978,Z978⟩,⟨(R u104 Z2004 104),(R (R Z5899 u24 24) u88 88),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2852 127),Z6558,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u104 Z394 104),Z3984,(R (R Z7563 u24 24) u88 88),(R u104 Z394 104)⟩,⟨Z1259,(R Z5128 u100 100),Z1259,Z1259⟩,⟨Z2189,Z6067,Z2189,Z2189⟩,⟨(R u127 Z3061 127),Z6756,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4260 u86 86) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1410,Z5311,Z1410,Z1410⟩,⟨Z2401,Z6202,Z2401,Z2401⟩,⟨(R u63 Z3233 63),(R (R Z6948 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3525,(R (R Z7203 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z4735 u76 76) u86 86),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5564 u90 90),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2670,Z6434,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z238 65),Z3762,(R (R Z7400 u24 24) u88 88),(R u65 Z238 65)⟩,⟨Z1012,(R Z4984 u76 76),Z1012,Z1012⟩,⟨Z2104,(R (R Z5975 u24 24) u88 88),Z2104,Z2104⟩,⟨(R u49 Z2920 49),Z6592,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4060 u76 76) u86 86),Z7643,(R u65 Z450 65)⟩,⟨Z1296,(R Z5200 u86 86),Z1296,Z1296⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),Z6108,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112)⟩,⟨Z3106,Z6790,Z3106,Z3106⟩⟩,⟨⟨Z689,(R Z4312 u86 86),Z689,Z689⟩,⟨Z1465,(R (R Z5339 u86 86) u90 90),Z1465,Z1465⟩,⟨(R u49 Z2517 49),Z6244,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3256 127),Z6981,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3589,Z7227,(R u1 Z104 1)⟩,⟨(R (R Z912 u86 86) u90 90),(R (R Z4785 u86 86) u90 90),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R Z1813 u100 100),(R Z5610 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2699 u100 100),Z6462,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3829,(R (R Z7501 u24 24) u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨Z1064,(R Z5054 u76 76),Z1064,Z1064⟩,⟨Z2135,Z5999,Z2135,Z2135⟩,⟨Z2981,Z6690,Z2981,Z2981⟩⟩,⟨⟨(R Z507 u76 76),Z4122,Z7693,(R Z507 u76 76)⟩,⟨Z1356,(R Z5230 u90 90),Z1356,Z1356⟩,⟨Z2344,Z6134,Z2344,Z2344⟩,⟨(R u63 Z3140 63),Z6825,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z712,(R Z4392 u90 90),Z712,Z712⟩,⟨Z1497,(R (R (R Z5378 u86 86) u100 100) u112 112),Z1497,Z1497⟩,⟨(R u113 Z2538 113),Z6310,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3291 127),Z7041,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z156,Z3644,Z7268,Z156⟩,⟨Z950,(R (R Z4917 u76 76) u112 112),Z950,Z950⟩,⟨Z1897,(R Z5773 u100 100),Z1897,Z1897⟩,⟨(R u118 (R (R Z2802 u86 86) u102 102) 118),Z6504,(R u118 (R (R Z2802 u86 86) u102 102) 118),(R u118 (R (R Z2802 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u79 Z340 79),Z3874,(R (R Z7525 u24 24) u88 88),(R u79 Z340 79)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z5076 u86 86),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2167,Z6035,Z2167,Z2167⟩,⟨(R Z3013 u90 90),Z6731,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z567,Z4204,Z7765,Z567⟩,⟨Z1392,(R Z5272 u100 100),Z1392,Z1392⟩,⟨(R u38 Z2362 38),Z6176,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R Z3203 u54 54),Z6905,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u15 Z731 15),Z4464,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u32 Z1516 32),(R Z5416 u86 86),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u118 (R u113 Z2574 113) 118),(R (R Z6362 u24 24) u88 88),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3392,(R (R Z7087 u24 24) u88 88),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3413,Z7095,(R u1 Z12 1)⟩,⟨(R u79 Z742 79),(R Z4500 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z5429 u90 90),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2595 49),(R (R Z6368 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z162,Z3661,Z7287,Z162⟩,⟨Z961,(R Z4930 u76 76),Z961,Z961⟩,⟨(R Z1922 u102 102),(R (R Z5785 u100 100) u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2814 63),Z6532,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z349,Z3880,(R (R Z7535 u24 24) u88 88),Z349⟩,⟨Z1174,(R Z5085 u86 86),Z1174,Z1174⟩,⟨(R u108 Z2173 108),(R (R Z6046 u24 24) u88 88),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3018,Z6736,Z3018,Z3018⟩⟩,⟨⟨(R Z590 u44 44),Z4228,Z7816,(R Z590 u44 44)⟩,⟨Z1397,Z5285,Z1397,Z1397⟩,⟨(R u38 Z2368 38),Z6186,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u118 Z3212 118),Z6911,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,Z7162,(R u65 Z34 65)⟩,⟨(R u15 Z759 15),(R Z4680 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5529 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,Z6404,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z206 1),Z3719,Z7353,(R u1 Z206 1)⟩,⟨Z986,(R (R Z4951 u76 76) u86 86),Z986,Z986⟩,⟨Z2029,Z5955,Z2029,Z2029⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),Z6570,(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u1 Z411 1),Z4000,Z7580,(R u1 Z411 1)⟩,⟨(R Z1283 u90 90),(R Z5150 u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 Z2219 108),Z6078,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3082,(R (R Z6765 u24 24) u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4274 u86 86) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1418,(R Z5320 u86 86),Z1418,Z1418⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6218,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3241 63),(R (R Z6955 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3533,(R (R Z7209 u24 24) u88 88),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4752 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1770,(R Z5571 u90 90),Z1770,Z1770⟩,⟨Z2680,Z6440,Z2680,Z2680⟩⟩,⟨⟨Z255,Z3771,(R (R Z7410 u24 24) u88 88),Z255⟩,⟨Z1020,(R (R Z5014 u76 76) u100 100),Z1020,Z1020⟩,⟨Z2110,Z5983,Z2110,Z2110⟩,⟨(R u113 Z2946 113),Z6616,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z471,(R (R Z4082 u76 76) u100 100),Z7651,Z471⟩,⟨Z1301,(R Z5206 u86 86),Z1301,Z1301⟩,⟨Z2319,(R (R Z6116 u24 24) u88 88),Z2319,Z2319⟩,⟨(R u108 Z3111 108),(R (R Z6797 u24 24) u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z695,Z4340,Z695,Z695⟩,⟨Z1480,(R (R Z5348 u86 86) u112 112),Z1480,Z1480⟩,⟨(R u113 Z2527 113),Z6260,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3261 127),Z6991,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,Z7244,(R u65 Z126 65)⟩,⟨Z922,(R (R Z4795 u86 86) u112 112),Z922,Z922⟩,⟨Z1822,Z5636,Z1822,Z1822⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6478,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u15 Z302 15),Z3847,(R (R Z7508 u24 24) u88 88),(R u15 Z302 15)⟩,⟨Z1075,(R Z5063 u100 100),Z1075,Z1075⟩,⟨Z2144,Z6015,Z2144,Z2144⟩,⟨Z2989,Z6708,Z2989,Z2989⟩⟩,⟨⟨Z512,Z4140,Z7708,Z512⟩,⟨Z1369,Z5235,Z1369,Z1369⟩,⟨(R u38 Z2350 38),Z6140,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3162 127),Z6835,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z717,(R (R Z4408 u90 90) u112 112),Z717,Z717⟩,⟨(R u32 Z1503 32),(R Z5396 u86 86),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2544 49),Z6334,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3319,Z7047,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3432,Z7104,(R u65 Z21 65)⟩,⟨(R u79 Z746 79),(R Z4562 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z5490 u112 112),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2607 49),(R (R Z6378 u24 24) u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z173,Z3680,(R (R Z7308 u24 24) u88 88),Z173⟩,⟨Z966,(R (R Z4937 u76 76) u86 86),Z966,Z966⟩,⟨(R u38 Z1933 38),(R Z5839 u112 112),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2837 127),Z6538,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3886,(R (R Z7542 u24 24) u88 88),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1180 u88 88),(R Z5103 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2177 108),Z6054,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3037 63),Z6744,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4240 u112 112),Z7850,(R u15 Z621 15)⟩,⟨(R u32 Z1401 32),Z5297,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2393,Z6192,Z2393,Z2393⟩,⟨(R u118 Z3218 118),(R (R Z6918 u24 24) u88 88),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,(R (R Z7174 u24 24) u88 88),(R u1 Z38 1)⟩,⟨(R u15 Z763 15),(R Z4710 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5544 u90 90) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2661,Z6411,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z221 65),Z3739,Z7374,(R u65 Z221 65)⟩,⟨Z999,(R (R Z4973 u76 76) u90 90),Z999,Z999⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z5960,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u118 Z2886 118),Z6579,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u65 Z434 65),Z4032,Z7611,(R u65 Z434 65)⟩,⟨Z1289,Z5186,Z1289,Z1289⟩,⟨Z2241,Z6092,Z2241,Z2241⟩,⟨(R Z3095 u44 44),(R (R Z6779 u24 24) u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z669,(R Z4292 u86 86),Z669,Z669⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5328 u86 86) u90 90),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2477 u44 44),Z6223,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3249 127),Z6970,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3542,Z7215,(R u65 Z70 65)⟩,⟨Z864,(R Z4764 u112 112),Z864,Z864⟩,⟨Z1787,(R Z5580 u90 90),Z1787,Z1787⟩,⟨Z2688,Z6452,Z2688,Z2688⟩⟩,⟨⟨(R u38 Z263 38),Z3794,Z7458,(R u38 Z263 38)⟩,⟨Z1025,(R Z5029 u76 76),Z1025,Z1025⟩,⟨Z2116,Z5990,Z2116,Z2116⟩,⟨(R u113 Z2955 113),Z6628,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z482,(R Z4104 u76 76),Z7659,Z482⟩,⟨Z1305,(R Z5218 u112 112),Z1305,Z1305⟩,⟨Z2330,Z6122,Z2330,Z2330⟩,⟨Z3115,(R (R Z6805 u24 24) u88 88),Z3115,Z3115⟩⟩,⟨⟨Z705,(R Z4356 u112 112),Z705,Z705⟩,⟨Z1490,(R Z5355 u86 86),Z1490,Z1490⟩,⟨(R u113 Z2531 113),Z6283,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7006,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,Z7249,(R u65 Z130 65)⟩,⟨Z934,(R Z4823 u90 90),Z934,Z934⟩,⟨Z1871,(R Z5671 u100 100),Z1871,Z1871⟩,⟨(R u113 Z2743 113),Z6490,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3860,(R (R Z7513 u24 24) u88 88),(R u15 Z315 15)⟩,⟨Z1093,(R Z5069 u112 112),Z1093,Z1093⟩,⟨Z2154,Z6020,Z2154,Z2154⟩,⟨Z2994,Z6719,Z2994,Z2994⟩⟩,⟨⟨(R u15 Z531 15),Z4184,Z7733,(R u15 Z531 15)⟩,⟨Z1376,(R Z5243 u112 112),Z1376,Z1376⟩,⟨Z2354,Z6156,Z2354,Z2354⟩,⟨(R u127 Z3166 127),Z6859,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z721,(R Z4420 u90 90),Z721,Z721⟩,⟨Z1507,(R Z5402 u86 86),Z1507,Z1507⟩,⟨(R u49 Z2551 49),Z6348,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3327,(R (R Z7054 u24 24) u88 88),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3439,Z7124,(R u65 Z25 65)⟩,⟨(R u79 Z750 79),(R (R Z4576 u100 100) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),(R Z5515 u90 90),(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,⟨(R u113 Z2623 113),(R (R Z6387 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3686,(R (R Z7312 u24 24) u88 88),(R Z190 u100 100)⟩,⟨Z972,(R (R (R Z4942 u76 76) u86 86) u100 100),Z972,Z972⟩,⟨Z1977,(R Z5847 u112 112),Z1977,Z1977⟩,⟨(R u127 Z2847 127),Z6548,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u104 Z386 104),(R Z3976 u76 76),(R (R Z7554 u24 24) u88 88),(R u104 Z386 104)⟩,⟨Z1254,(R Z5112 u90 90),Z1254,Z1254⟩,⟨Z2181,Z6062,Z2181,Z2181⟩,⟨(R u127 Z3051 127),Z6751,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4254 u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u32 Z1406 32),(R Z5308 u112 112),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6198,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u118 Z3223 118),Z6942,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3510,Z7192,(R u1 Z42 1)⟩,⟨(R u15 Z767 15),Z4724,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1725 38),(R (R Z5549 u90 90) u100 100),(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨Z2667,Z6418,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z232 65),Z3759,Z7396,(R u65 Z232 65)⟩,⟨Z1006,(R (R Z4978 u76 76) u90 90),Z1006,Z1006⟩,⟨Z2083,Z5968,Z2083,Z2083⟩,⟨(R u118 (R u104 Z2897 104) 118),Z6588,(R u118 (R u104 Z2897 104) 118),(R u118 (R u104 Z2897 104) 118)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4052 u76 76),Z7634,(R u65 Z446 65)⟩,⟨Z1293,(R Z5195 u86 86),Z1293,Z1293⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),Z6103,(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,⟨(R u108 Z3100 108),Z6783,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z682,(R Z4304 u86 86),Z682,Z682⟩,⟨Z1447,(R (R (R Z5336 u86 86) u90 90) u112 112),Z1447,Z1447⟩,⟨(R u49 Z2511 49),Z6236,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3253 127),Z6976,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3575,Z7223,(R u1 Z90 1)⟩,⟨Z888,(R Z4774 u100 100),Z888,Z888⟩,⟨Z1808,(R Z5584 u90 90),Z1808,Z1808⟩,⟨(R Z2696 u100 100),Z6458,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z284,Z3823,(R (R Z7497 u24 24) u88 88),Z284⟩,⟨Z1039,(R Z5040 u76 76),Z1039,Z1039⟩,⟨Z2131,Z5995,Z2131,Z2131⟩,⟨Z2965,Z6664,Z2965,Z2965⟩⟩,⟨⟨Z492,(R Z4114 u76 76),Z7684,Z492⟩,⟨Z1341,(R Z5227 u90 90),Z1341,Z1341⟩,⟨Z2341,Z6130,Z2341,Z2341⟩,⟨(R u63 Z3127 63),Z6819,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z709,(R Z4376 u90 90),Z709,Z709⟩,⟨Z1494,(R Z5362 u86 86),Z1494,Z1494⟩,⟨(R u113 Z2535 113),(R (R Z6295 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3272 63),Z7035,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z150,Z3639,Z7257,Z150⟩,⟨Z941,(R Z4894 u112 112),Z941,Z941⟩,⟨(R u38 Z1879 38),(R (R Z5770 u100 100) u112 112),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u118 Z2790 118),Z6498,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u79 Z331 79),Z3866,(R (R Z7521 u24 24) u88 88),(R u79 Z331 79)⟩,⟨Z1129,(R Z5073 u86 86),Z1129,Z1129⟩,⟨(R u108 Z2164 108),Z6031,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3005,Z6727,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z556 79),(R Z4192 u86 86),Z7755,(R u79 Z556 79)⟩,⟨Z1388,Z5255,Z1388,Z1388⟩,⟨(R u38 Z2359 38),Z6166,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R Z3199 u54 54),(R (R Z6887 u24 24) u88 88),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u15 Z727 15),Z4452,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u32 Z1513 32),(R (R Z5412 u86 86) u112 112),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u113 Z2571 113),(R (R Z6356 u24 24) u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3357,(R (R Z7084 u24 24) u88 88),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3458,Z7136,(R u65 Z29 65)⟩,⟨(R u79 Z754 79),(R Z4636 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),(R Z5520 u90 90),(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨(R u113 Z2634 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z194,Z3704,Z7333,Z194⟩,⟨Z979,(R (R Z4947 u76 76) u86 86),Z979,Z979⟩,⟨(R u104 Z2006 104),Z5907,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2855,Z6559,Z2855,Z2855⟩⟩,⟨⟨(R u104 Z397 104),(R Z3986 u86 86),(R (R Z7565 u24 24) u88 88),(R u104 Z397 104)⟩,⟨Z1260,(R Z5134 u112 112),Z1260,Z1260⟩,⟨(R Z2212 u44 44),Z6068,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3062 127),Z6758,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4262 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 Z1411 32),Z5312,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6203,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3234 63),(R (R Z6949 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3527,(R (R Z7204 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4737 u76 76) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5567 u90 90),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2671,Z6435,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z239 65),Z3763,(R (R Z7401 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1016,(R (R Z4987 u76 76) u112 112),Z1016,Z1016⟩,⟨Z2105,(R (R Z5976 u24 24) u88 88),Z2105,Z2105⟩,⟨(R u49 Z2921 49),Z6598,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4064 u76 76),Z7644,(R u65 Z452 65)⟩,⟨Z1297,(R Z5201 u86 86),Z1297,Z1297⟩,⟨Z2295,Z6110,Z2295,Z2295⟩,⟨(R u108 Z3107 108),(R (R Z6793 u24 24) u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z690,(R Z4314 u90 90),Z690,Z690⟩,⟨(R Z1470 u31 31),(R Z5340 u86 86),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2518 49),Z6248,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3257 127),Z6982,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,Z7234,(R u65 Z115 65)⟩,⟨(R Z913 u86 86),(R Z4787 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1814 u100 100),(R (R Z5613 u100 100) u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2700,Z6463,Z2700,Z2700⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3830,(R (R Z7502 u24 24) u88 88),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1070 u86 86),(R Z5057 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2136,Z6000,Z2136,Z2136⟩,⟨Z2984,Z6691,Z2984,Z2984⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4126 u86 86),Z7694,(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1363 u31 31),(R (R Z5231 u90 90) u112 112),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2345,Z6135,Z2345,Z2345⟩,⟨(R u127 Z3151 127),Z6826,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z713,(R Z4394 u90 90),Z713,Z713⟩,⟨Z1499,(R (R Z5379 u86 86) u100 100),Z1499,Z1499⟩,⟨(R u113 Z2539 113),Z6314,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3292 127),Z7042,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z158,Z3651,Z7269,Z158⟩,⟨Z951,(R (R Z4921 u76 76) u86 86),Z951,Z951⟩,⟨Z1911,(R (R Z5775 u100 100) u112 112),Z1911,Z1911⟩,⟨(R u118 (R (R Z2803 u86 86) u102 102) 118),Z6512,(R u118 (R (R Z2803 u86 86) u102 102) 118),(R u118 (R (R Z2803 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u79 Z341 79),Z3875,(R (R Z7527 u24 24) u88 88),(R u79 Z341 79)⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R Z5078 u86 86) u100 100),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2168,Z6036,Z2168,Z2168⟩,⟨(R Z3014 u90 90),Z6732,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z576,Z4206,Z7767,Z576⟩,⟨Z1393,(R (R Z5273 u100 100) u112 112),Z1393,Z1393⟩,⟨(R u38 Z2363 38),(R (R Z6178 u24 24) u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u118 Z3208 118),Z6906,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u15 Z732 15),Z4468,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1517,(R Z5417 u86 86),Z1517,Z1517⟩,⟨(R u113 Z2575 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3395,(R (R Z7089 u24 24) u88 88),Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33207 ok33207)

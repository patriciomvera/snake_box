import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s32422 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 127550328799280) (lf 57349)) (node (lf 8486322024707295297670) (lf 1135002771930857496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998051014) (lf 8855446074954330406990) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986896947) (lf 115455096930384) (lf 7986896947) (lf 7986896947))) (node (node (lf 9740205152083657170948) (lf 107214597963800) (lf 8560199085085080240196) (lf 9740205152083657170948)) (node (lf 855780147877691534) (lf 9150404801462079504412) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 2031840) (lf 945860934235734024) (lf 2031840) (lf 2031840)) (node (lf 16712016057) (lf 7231790286609372577804) (lf 16712016057) (lf 16712016057))) (node (node (lf 1220629) (lf 837765199141748782) (lf 1220629) (lf 1220629)) (node (lf 12416639145) (lf 9150512894450206359592) (lf 12416639145) (lf 12416639145)) (node (lf 1153045214564941984) (lf 108864469516324) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056893) (lf 8117414150532183326740) (lf 1056893) (lf 1056893))) (node (node (lf 121506572181645) (lf 1008919577168183374) (lf 121506572181645) (lf 121506572181645)) (node (lf 125357547602052) (lf 8855446061760190873654) (lf 125357547602052) (lf 125357547602052)) (node (lf 108807751488355205487820840) (lf 882803389875388466) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457327) (lf 828753596270444582) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1204363) (lf 3539297) (lf 7453367412465659838520) (lf 1204363)) (node (lf 57728185999397) (lf 123151745351704) (lf 57728185999397) (lf 57728185999397)) (node (lf 1728595) (lf 8265123247394833252438) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681444) (lf 6789068426640514777096) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13624369291) (lf 136350381572120) (lf 1044943972181082182) (lf 13624369291)) (node (lf 16308953267) (lf 7896134290838605381660) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956382669815962) (lf 860290892316508172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 7305739392490930634764) (lf 2072701) (lf 2072701))) (node (node (lf 12282159251) (lf 1135002774548742190) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109979) (lf 9150666016837537234984) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892547) (lf 860285396503117862) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 828753594659684388) (lf 3219847) (lf 3219847))) (node (node (lf 1319063) (lf 138551552344148) (lf 1319063) (lf 1319063)) (node (lf 1035945575395639430) (lf 1135009369000935482) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 990896933730746424) (lf 1925227) (lf 1925227)) (node (lf 3506491) (lf 8560235097389424853030) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9463472261) (lf 3277173) (lf 1044936275599687736) (lf 9463472261)) (node (lf 127555698237576) (lf 981902372551442456) (lf 127555698237576) (lf 127555698237576)) (node (lf 1089988771729391762) (lf 105012756471820) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986896983) (lf 765686708812726280) (lf 7986896983) (lf 7986896983))) (node (node (lf 1171591) (lf 107212853379100) (lf 1171591) (lf 1171591)) (node (lf 16443220117) (lf 9298167905236374257692) (lf 16443220117) (lf 16443220117)) (node (lf 68725987057693) (lf 105013292859412) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050845) (lf 8117477196528920117260) (lf 17249050845) (lf 17249050845))) (node (node (lf 6107144219) (lf 1135007172595253302) (lf 6107144219) (lf 6107144219)) (node (lf 12685107357) (lf 1116988373153153070) (lf 12685107357) (lf 12685107357)) (node (lf 16443580645) (lf 860285396771553322) (lf 16443580645) (lf 16443580645)) (node (lf 3408153) (lf 1044936275599491108) (lf 3408153) (lf 3408153))) (node (node (lf 794657) (lf 1135030262339436640) (lf 794657) (lf 794657)) (node (lf 6107553867) (lf 119852807913544) (lf 6107553867) (lf 6107553867)) (node (lf 2072817) (lf 891820484734795844) (lf 2072817) (lf 2072817)) (node (lf 3342661) (lf 990889780730806320) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208351879) (lf 3506557) (lf 8117477222917199183932) (lf 11208351879)) (node (lf 1400973) (lf 8264898035527627112476) (lf 1400973) (lf 1400973)) (node (lf 12617996332616565440534) (lf 666607518017028104) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13872528070710259515448) (lf 8560117987306438590472) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1204243) (lf 92369916067880) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 9297978760649094119464) (lf 101717107957911) (lf 101717107957911)) (node (lf 778331) (lf 945837291984273428) (lf 778331) (lf 778331)) (node (lf 2105595) (lf 7748380189865518874644) (lf 2105595) (lf 2105595))) (node (node (lf 33537050976269) (lf 13086916680) (lf 33537050976269) (lf 33537050976269)) (node (lf 1441222253529661472) (lf 927841584031531062) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 16040911015) (lf 107764957872176) (lf 16040911015) (lf 16040911015)) (node (lf 3195173) (lf 1098993765584617508) (lf 3195173) (lf 3195173))) (node (node (lf 1368103) (lf 783718697226534936) (lf 1368103) (lf 1368103)) (node (lf 5033730061) (lf 1117024657037197384) (lf 5033730061) (lf 5033730061)) (node (lf 16040714415) (lf 945864786217418822) (lf 16040714415) (lf 16040714415)) (node (lf 3440975) (lf 891820483057057840) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 155655) (lf 3391835) (lf 1098999263142838320) (lf 155655)) (node (lf 22542605918217) (lf 100061195714584) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092016033906830) (lf 9298276019115222040654) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 134148203995216) (lf 16846332147) (lf 16846332147))) (node (node (lf 1138699) (lf 13086818328) (lf 1044942872669454404) (lf 1138699)) (node (lf 3288719401) (lf 8264979100320919928860) (lf 3288719401) (lf 3288719401)) (node (lf 104576584825608357357895706) (lf 1044909887320743944) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615675) (lf 76971182948364) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182981046451145187346) (lf 927837191689322542) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 136351858475176) (lf 1080956277062533160) (lf 136351858475176) (lf 136351858475176)) (node (lf 827459) (lf 12818448420) (lf 827459) (lf 827459)) (node (lf 8657969249) (lf 8560172037099036901396) (lf 8657969249) (lf 8657969249))) (node (node (lf 8117414157133615939732) (lf 1117005970372755534) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 47834058006599) (lf 963872580610621498) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807751488355205353373736) (lf 945860937054306354) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3195187) (lf 882796791798988838) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1597587) (lf 3342691) (lf 8560172056890246201400) (lf 1597587)) (node (lf 57727649128457) (lf 113255335444504) (lf 57727649128457) (lf 57727649128457)) (node (lf 63227757748243) (lf 8855446079352376918102) (lf 63227757748243) (lf 63227757748243)) (node (lf 13724936103172250566740) (lf 882780298319003656) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1946263563) (lf 756694358065217564) (lf 990902974870585418) (lf 1946263563)) (node (lf 133602945163411) (lf 9150512887853136592924) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332555816989) (lf 891789698409218060) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227619420) (lf 846753701128798220) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14429905047) (lf 100066497462326) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150620029082) (lf 819750794525327406) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925283) (lf 882796792805621798) (lf 1925283) (lf 1925283)) (node (lf 3482023) (lf 1044926379994693668) (lf 3482023) (lf 3482023))) (node (node (lf 1269903) (lf 1080981571400237142) (lf 1269903) (lf 1269903)) (node (lf 40136939708425) (lf 8855419042361449857082) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958123) (lf 882810542942093372) (lf 1958123) (lf 1958123)) (node (lf 3350935) (lf 93463857463338) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 9002956965054864048184) (lf 13221601413)) (node (lf 10994736881380318601250) (lf 1135026961187029016) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 64327672045651) (lf 12818571312) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130791) (lf 882780298319101960) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892706443) (lf 1008895937198424092) (lf 13892706443) (lf 13892706443)) (node (lf 134153036513428) (lf 783718698971414568) (lf 134153036513428) (lf 134153036513428)) (node (lf 8389369885) (lf 105013292957716) (lf 8389369885) (lf 8389369885)) (node (lf 139104664395965) (lf 990868890010124300) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12550643867) (lf 107214866645050) (lf 12550643867) (lf 12550643867)) (node (lf 2072765) (lf 963865983540953134) (lf 2072765) (lf 2072765)) (node (lf 16443547845) (lf 891817740988891178) (lf 16443547845) (lf 16443547845)) (node (lf 3522841) (lf 909834881834975268) (lf 3522841) (lf 3522841))) (node (node (lf 303139) (lf 1135039060579942512) (lf 303139) (lf 303139)) (node (lf 99740291233317385788735498) (lf 138546787287112) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211051) (lf 107758515519556) (lf 7584211051) (lf 7584211051)) (node (lf 3293511) (lf 909828284765110320) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13356032135) (lf 3408255) (lf 1044938474622943292) (lf 13356032135)) (node (lf 26941189349415) (lf 6862972507520915324956) (lf 26941189349415) (lf 26941189349415)) (node (lf 16577650899) (lf 860280996443275272) (lf 16577650899) (lf 16577650899)) (node (lf 136905775554793) (lf 8560136001704948105224) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3422740499) (lf 963877533915988008) (lf 3422740499) (lf 3422740499)) (node (lf 9076653869361651826838) (lf 9150422822457658785832) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827035) (lf 1098983322371915796) (lf 1827035) (lf 1827035)) (node (lf 2056439) (lf 81369229557780) (lf 2056439) (lf 2056439))) (node (node (lf 85837127537679366701088780) (lf 123156241842248) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 581699) (lf 1008906378532159542) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 12818448432) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326245) (lf 828753594659766310) (lf 3326245) (lf 3326245))) (node (node (lf 88859811084653856798556166) (lf 92364614205464) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6241787917) (lf 981897974504915022) (lf 6241787917) (lf 6241787917)) (node (lf 13577380161132323209296) (lf 1044943972181205062) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3211601) (lf 990899676335603760) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138821) (lf 3539291) (lf 891810588123512882) (lf 1138821)) (node (lf 57727649128487) (lf 102260219002904) (lf 57727649128487) (lf 57727649128487)) (node (lf 53331750412361) (lf 1080983764853276756) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880243) (lf 1044950569250971730) (lf 16577880243) (lf 16577880243))) (node (node (lf 2885902347) (lf 13086916632) (lf 9002956971651933814852) (lf 2885902347)) (node (lf 1369155862660497448) (lf 85767544700956) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 138003542139083) (lf 666609717040283660) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599003) (lf 8560036924712169029644) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537312403) (lf 963877534318641198) (lf 10537312403) (lf 10537312403)) (node (lf 67624059232299) (lf 8855401018067335692328) (lf 67624059232299) (lf 67624059232299)) (node (lf 106994141370981130044981282) (lf 120959097602084) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050865) (lf 9002902902068126203924) (lf 17249050865) (lf 17249050865))) (node (node (lf 778273) (lf 119859854393428) (lf 778273) (lf 778273)) (node (lf 98530627489893313900199942) (lf 1116994970222919738) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803301) (lf 860290895269298232) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326259) (lf 891803991053746214) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2483101701) (lf 3342697) (lf 7748524324844804292664) (lf 2483101701)) (node (lf 128105521160359) (lf 1080977167783411736) (lf 128105521160359) (lf 128105521160359)) (node (lf 102158438020455122562727954) (lf 8855446081551400173658) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028069) (lf 1044909887320260616) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537246859) (lf 819744752848519196) (lf 9003002010946742485066) (lf 10537246859)) (node (lf 12416606357) (lf 1116978477548601372) (lf 12416606357) (lf 12416606357)) (node (lf 8389369947) (lf 945860934504169484) (lf 8389369947) (lf 8389369947)) (node (lf 14020088513050675216444) (lf 882782498147827724) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 31337759285257) (lf 107214598209590) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094124061) (lf 837765193034842158) (lf 4094124061) (lf 4094124061)) (node (lf 1876069) (lf 91265841102886) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 111055640854564) (lf 3326217) (lf 3326217))) (node (node (lf 1564815) (lf 1008926176385433690) (lf 1564815) (lf 1564815)) (node (lf 57729796874309) (lf 113255335444552) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943819) (lf 105015977574460) (lf 16040943819) (lf 16040943819)) (node (lf 3473729) (lf 882798990822244394) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764803079) (lf 3506553) (lf 882808886426894396) (lf 4764803079)) (node (lf 11745452171) (lf 6420223628153316507676) (lf 11745452171) (lf 11745452171)) (node (lf 64327135158293) (lf 107764958093380) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880247) (lf 1044909887320358920) (lf 16577880247) (lf 16577880247))) (node (node (lf 9597722761) (lf 1116982328255512604) (lf 9597722761) (lf 9597722761)) (node (lf 31339772796951) (lf 9150368779262130241576) (lf 31339772796951) (lf 31339772796951)) (node (lf 139103322218653) (lf 882810540257738772) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056887) (lf 828743699055018004) (lf 1056887) (lf 1056887))) (node (node (lf 12550627467) (lf 1008913531397734458) (lf 12550627467) (lf 12550627467)) (node (lf 1564855) (lf 1116988373153251374) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 990896932791222314) (lf 7047274567) (lf 7047274567)) (node (lf 3490077) (lf 1098986069003108388) (lf 3490077) (lf 3490077))) (node (node (lf 1368227) (lf 783712100156669976) (lf 1368227) (lf 1368227)) (node (lf 1053962173398212802) (lf 1135024762163740744) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194347) (lf 990899676537126980) (lf 16175194347) (lf 16175194347)) (node (lf 3457353) (lf 1044936275599491120) (lf 3457353) (lf 3457353)))) (node (node (node (lf 40133852209159) (lf 13086818339) (lf 7453376426261984362564) (lf 40133852209159)) (node (lf 25841409253391) (lf 8043564128240474112028) (lf 25841409253391) (lf 25841409253391)) (node (lf 16577650839) (lf 860288693024784392) (lf 16577650839) (lf 16577650839)) (node (lf 16712130745) (lf 7453376393276635529224) (lf 16712130745) (lf 16712130745))) (node (node (lf 12013707411) (lf 1008913530189774888) (lf 12013707411) (lf 12013707411)) (node (lf 3825655833) (lf 981877083783888936) (lf 3825655833) (lf 3825655833)) (node (lf 12987084341976450695248) (lf 12818186276) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2023615) (lf 7231952420594004721684) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736230924) (lf 136350381572168) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630403) (lf 8265069186607118663734) (lf 1630403) (lf 1630403)) (node (lf 66527500754985) (lf 120959097602096) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326247) (lf 909818389160394790) (lf 3326247) (lf 3326247))) (node (node (lf 127005338443943) (lf 1116985074618007576) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535523139655) (lf 1135020364117213262) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194345) (lf 111057050402890) (lf 16175194345) (lf 16175194345)) (node (lf 3162451) (lf 1044943972181000240) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 846777890384609336) (lf 1138823)) (node (lf 31339370061861) (lf 113254932742168) (lf 31339370061861) (lf 31339370061861)) (node (lf 7583965257) (lf 1135030259721961556) (lf 7583965257) (lf 7583965257)) (node (lf 9224480056519836713138) (lf 1098999268176199772) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476770955) (lf 123156241842200) (lf 7748542346939895201862) (lf 11476770955)) (node (lf 11289920813158002606098) (lf 1080949679992668188) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956933029675210) (lf 860280996711710732) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 76971183046668) (lf 16846250203) (lf 16846250203))) (node (node (lf 3691192343) (lf 1008913530592428078) (lf 3691192343) (lf 3691192343)) (node (lf 103916399648923) (lf 9150566937645734903848) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876163) (lf 134153237332004) (lf 1876163) (lf 1876163)) (node (lf 17248952545) (lf 1098959680724140052) (lf 17248952545) (lf 17248952545))) (node (node (lf 188431) (lf 131948912214083) (lf 188431) (lf 188431)) (node (lf 127008023109831) (lf 981886979388637242) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080992019110461608) (lf 909832140437930040) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3522871) (lf 9002920926362240368678) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 8117477220718175928376) (lf 4630618117)) (node (lf 127555698237606) (lf 123151745450008) (lf 127555698237606) (lf 127555698237606)) (node (lf 133605092909203) (lf 9298239996915272777818) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135043461982863588) (lf 7453232278088559411208) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1171471) (lf 107212853280796) (lf 1098999263142838352) (lf 1171471)) (node (lf 16443138197) (lf 8265123215508996046876) (lf 16443138197) (lf 16443138197)) (node (lf 68725987057749) (lf 1044940126306500620) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599005) (lf 891789697402585100) (lf 16980599005) (lf 16980599005))) (node (node (lf 10330428900450345582600) (lf 1008913531129298998) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1423205656064114716) (lf 927837185985019950) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7852564549) (lf 1044940128051331110) (lf 7852564549) (lf 7852564549)) (node (lf 3277077) (lf 134148203610148) (lf 3277077) (lf 3277077))) (node (node (lf 270365) (lf 1135026963804553306) (lf 270365) (lf 270365)) (node (lf 12101424440460528091144) (lf 1080977167783411784) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16980517099) (lf 1044940129527726140) (lf 16980517099) (lf 16980517099)) (node (lf 3178821) (lf 1044928579018293290) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9597689991) (lf 3375485) (lf 9002893916859104002108) (lf 9597689991)) (node (lf 129205167055019) (lf 7600815248872875294748) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327135043605) (lf 127556167467103) (lf 64327135043605) (lf 64327135043605)) (node (lf 2039929) (lf 7305739390291907379208) (lf 2039929) (lf 2039929))) (node (node (lf 9530605704) (lf 819747502097350696) (lf 9530605704) (lf 9530605704)) (node (lf 11437233557518980268054) (lf 819747496795750440) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 138553297944732) (lf 909808494965243924) (lf 138553297944732) (lf 138553297944732)) (node (lf 1007711) (lf 1044916484390027284) (lf 1007711) (lf 1007711))) (node (node (lf 1286173) (lf 1135009371618508858) (lf 1286173) (lf 1286173)) (node (lf 8657510449) (lf 9298239972726016966702) (lf 8657510449) (lf 8657510449)) (node (lf 16577798375) (lf 1098971775352168490) (lf 16577798375) (lf 16577798375)) (node (lf 3440927) (lf 1044946171204288548) (lf 3440927) (lf 3440927))) (node (node (lf 1315106069458231330) (lf 85767544340504) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 5436432453) (lf 1135026961187029064) (lf 5436432453) (lf 5436432453)) (node (lf 16040943823) (lf 1098986069003329604) (lf 16040943823) (lf 16040943823)) (node (lf 3244363) (lf 909830483788398640) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740061028098481635332) (lf 107213658325016) (lf 8560181070686570725444) (lf 9740061028098481635332)) (node (lf 11142328842871013425166) (lf 6863008536317934354460) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1835222) (lf 891817738707189768) (lf 1835222) (lf 1835222)) (node (lf 16712114409) (lf 8560199052099731406856) (lf 16712114409) (lf 16712114409))) (node (node (lf 12013756563) (lf 1134999476013858856) (lf 12013756563) (lf 12013756563)) (node (lf 8120639529) (lf 1134999473396187176) (lf 8120639529) (lf 8120639529)) (node (lf 12987084341976450596896) (lf 105015708942372) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105473) (lf 7748461254658811691028) (lf 2105473) (lf 2105473))) (node (node (lf 121508719730843) (lf 113262784577614) (lf 121508719730843) (lf 121508719730843)) (node (lf 5704851525) (lf 1116992771199762486) (lf 5704851525) (lf 5704851525)) (node (lf 66528037642281) (lf 134148203995184) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244331) (lf 6936777503711955402790) (lf 3244331) (lf 3244331))) (node (node (lf 6715398561535624495238) (lf 95662343831576) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131405532717255) (lf 9150548944137946316878) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986913395) (lf 1044946171204460618) (lf 7986913395) (lf 7986913395)) (node (lf 3293523) (lf 1044946171204288560) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 134148203872304) (lf 155653)) (node (lf 1384489) (lf 837769590141796376) (lf 1384489) (lf 1384489)) (node (lf 999912930287337614) (lf 9150593980134220103758) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8255332403) (lf 120952655151184) (lf 8255332403) (lf 8255332403))) (node (node (lf 11342520455) (lf 102265520603160) (lf 9002920942854914785348) (lf 11342520455)) (node (lf 1071961176664260774) (lf 9297978754052024352796) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1794139) (lf 990896930509520904) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360888) (lf 747674506507878412) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15944596496403) (lf 878304193596047406) (lf 15944596496403) (lf 15944596496403)) (node (lf 16711622839) (lf 963862685006069800) (lf 16711622839) (lf 16711622839)) (node (lf 843877) (lf 108858027065380) (lf 843877) (lf 843877)) (node (lf 8658034801) (lf 9002857866071852417044) (lf 8658034801) (lf 8658034801))) (node (node (lf 121508719730837) (lf 1008919579315667022) (lf 121508719730837) (lf 121508719730837)) (node (lf 125357547602052) (lf 9150593966940080570422) (lf 125357547602052) (lf 125357547602052)) (node (lf 108807456308923179341512744) (lf 891817741525762098) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3506479) (lf 8560118003799113007142) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1335435) (lf 3162467) (lf 882806687403638840) (lf 1335435)) (node (lf 57727112224777) (lf 131948912115736) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033618231379) (lf 8855419057754612645974) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936103172250681428) (lf 747672307484622856) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 13624500363) (lf 136352529055768) (lf 1098987168514834502) (lf 13624500363)) (node (lf 12550824083) (lf 8043708243428550230044) (lf 12550824083) (lf 12550824083)) (node (lf 1810525) (lf 882810539720867852) (lf 1810525) (lf 1810525)) (node (lf 68727732084797) (lf 7453313345080875483148) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14429642899) (lf 1135014320159031342) (lf 14429642899) (lf 14429642899)) (node (lf 138001260044443) (lf 9298239969427482083368) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892515) (lf 860288695038050342) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 882796790993436708) (lf 3285391) (lf 3285391))) (node (node (lf 1319055) (lf 981902379597906006) (lf 1319055) (lf 1319055)) (node (lf 8486466157489704943750) (lf 8043744288718243676218) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960491) (lf 1044940129259290680) (lf 7449960491) (lf 7449960491)) (node (lf 3522875) (lf 9002956955159259398182) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000343173) (lf 3309941) (lf 1098979471933440056) (lf 10000343173)) (node (lf 1400875) (lf 1008923970718318616) (lf 1400875) (lf 1400875)) (node (lf 1089990970752647314) (lf 105013293342740) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986798679) (lf 8560054936911655288840) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433743) (lf 963877533110681628) (lf 1433743) (lf 1433743)) (node (lf 103366442500244) (lf 9298239962830412316700) (lf 103366442500244) (lf 103366442500244)) (node (lf 8389369941) (lf 81370236092436) (lf 8389369941) (lf 8389369941)) (node (lf 17249050813) (lf 8560199054298754662412) (lf 17249050813) (lf 17249050813))) (node (node (lf 6107389979) (lf 1135014320695902262) (lf 6107389979) (lf 6107389979)) (node (lf 16980091067) (lf 1135002771931070510) (lf 16980091067) (lf 16980091067)) (node (lf 15638241477) (lf 860290894329774122) (lf 15638241477) (lf 15638241477)) (node (lf 3424537) (lf 882808885621522468) (lf 3424537) (lf 3424537))) (node (node (lf 1319069) (lf 1135030264486920288) (lf 1319069) (lf 1319069)) (node (lf 7181295691) (lf 123151745450056) (lf 7181295691) (lf 7181295691)) (node (lf 2072805) (lf 909834889686761540) (lf 2072805) (lf 2072805)) (node (lf 3162439) (lf 846777889042399280) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355835527) (lf 3539325) (lf 9002920938456868274236) (lf 13355835527)) (node (lf 1548429) (lf 8855193845887406506012) (lf 1548429) (lf 1548429)) (node (lf 12618104422856248672278) (lf 105012487553032) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872496543863466164280) (lf 9002839845076273135624) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1812111379) (lf 107213658587176) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 837761894499958824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778327) (lf 990873288258060308) (lf 778327) (lf 778327)) (node (lf 2105591) (lf 9002758786880050085908) (lf 2105591) (lf 2105591))) (node (node (lf 51129237020685) (lf 117658683621448) (lf 51129237020685) (lf 51129237020685)) (node (lf 1441222253261226016) (lf 100061195862070) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 16577781959) (lf 107758515421232) (lf 16577781959) (lf 16577781959)) (node (lf 3227941) (lf 1099005860212703268) (lf 3227941) (lf 3227941))) (node (node (lf 30239724216359) (lf 819747494782369816) (lf 30239724216359) (lf 30239724216359)) (node (lf 6241738765) (lf 1135039055815114824) (lf 6241738765) (lf 6241738765)) (node (lf 8855513644349823500462) (lf 990900782491205702) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3457359) (lf 909834881834975280) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 155659) (lf 3440987) (lf 828760193340211250) (lf 155659)) (node (lf 57727112241189) (lf 981884780365135896) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465225) (lf 1008923970718318676) (lf 5436465225) (lf 5436465225)) (node (lf 16443662547) (lf 990907379560972370) (lf 16443662547) (lf 16443662547))) (node (node (lf 2885787659) (lf 113260637044760) (lf 1098986069003206724) (lf 2885787659)) (node (lf 62125695688745) (lf 8855274910680699322396) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510733439179) (lf 1098983321566609416) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255135803) (lf 1044912086343516172) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182981044251920580612) (lf 927848737299611694) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1531963) (lf 1116985074618368040) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 6375997476) (lf 876647) (lf 876647)) (node (lf 1056881) (lf 891794095449096212) (lf 1056881) (lf 1056881))) (node (node (lf 8117414157133615939724) (lf 1135020366734786638) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 56630151028807) (lf 981886979388538938) (lf 56630151028807) (lf 56630151028807)) (node (lf 136905372803303) (lf 990896933328093234) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227955) (lf 7748515307749944885286) (lf 3227955) (lf 3227955)))) (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 9002893914660080746552) (lf 7158066364012550996100)) (node (lf 57728185999369) (lf 963883575726948376) (lf 57728185999369) (lf 57728185999369)) (node (lf 102158438020456222141603906) (lf 9150593984532266614870) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028083) (lf 891787497707962376) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1206980094170578948) (lf 878294296783290396) (lf 1044946171204337738) (lf 1206980094170578948)) (node (lf 133603213598867) (lf 981870486714220572) (lf 133603213598867) (lf 133603213598867)) (node (lf 6241869909) (lf 909832137485139980) (lf 6241869909) (lf 6241869909)) (node (lf 14020102025499227619388) (lf 8117414146134136815628) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 963870385950048390) (lf 107214598111286) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150619963546) (lf 7600878309163263246382) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990851) (lf 891817740720455718) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 101158828245028) (lf 3211529) (lf 3211529))) (node (node (lf 1564827) (lf 1135024764781297750) (lf 1564827) (lf 1564827)) (node (lf 57729796874311) (lf 8855446063959214129210) (lf 57729796874311) (lf 57729796874311)) (node (lf 2056427) (lf 882808887433527356) (lf 2056427) (lf 2056427)) (node (lf 3375425) (lf 990885382684278826) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221666949) (lf 3408249) (lf 9003002001051137835064) (lf 13221666949)) (node (lf 10994736874783047434250) (lf 1080987063388209176) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51132995624981) (lf 105015306608690) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130775) (lf 891787497708060680) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745222791) (lf 1008913529384468508) (lf 11745222791) (lf 11745222791)) (node (lf 134153036562580) (lf 783718699776720936) (lf 134153036562580) (lf 134153036562580)) (node (lf 139103322218715) (lf 860285395295158292) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980353213) (lf 1044912086343876620) (lf 16980353213) (lf 16980353213))) (node (node (lf 14698127515) (lf 963877535123947578) (lf 14698127515) (lf 14698127515)) (node (lf 16980091037) (lf 981880382318870574) (lf 16980091037) (lf 16980091037)) (node (lf 1892455) (lf 105014769614890) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 107757508788260) (lf 3375389) (lf 3375389))) (node (node (lf 319523) (lf 1135043456478969976) (lf 319523) (lf 319523)) (node (lf 129207314800843) (lf 981902372551442504) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211023) (lf 945863686705791044) (lf 7584211023) (lf 7584211023)) (node (lf 3342663) (lf 101160438923312) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7305658333200028598407) (lf 3506559) (lf 1098981670956695612) (lf 7305658333200028598407)) (node (lf 26941189349391) (lf 783712101901647900) (lf 26941189349391) (lf 26941189349391)) (node (lf 14430134423) (lf 105012487651336) (lf 14430134423) (lf 14430134423)) (node (lf 16712130805) (lf 7305793433487435923464) (lf 16712130805) (lf 16712130805))) (node (node (lf 5570453523) (lf 981877088682983464) (lf 5570453523) (lf 5570453523)) (node (lf 9076653868811560468630) (lf 9297996775047603634216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827031) (lf 1098959680724262932) (lf 1827031) (lf 1827031)) (node (lf 2056431) (lf 945837291111579668) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663781805736280084) (lf 123158389325896) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 614467) (lf 1080963973643829302) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 6375997488) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 846767993437683750) (lf 3162407) (lf 3162407))) (node (node (lf 88859811120682653817520134) (lf 963862685005709336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241689613) (lf 1008919572671791182) (lf 6241689613) (lf 6241689613)) (node (lf 13577380161132323209264) (lf 1098987173548294214) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3244369) (lf 1044942872669356080) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 7231970454783723536440) (lf 1204357)) (node (lf 31338833174537) (lf 981886979388424216) (lf 31338833174537) (lf 31338833174537)) (node (lf 62127843434569) (lf 1117012562409111636) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846315731) (lf 1098993770618060882) (lf 16846315731) (lf 16846315731))) (node (node (lf 5033517067) (lf 117658683621400) (lf 9003002007648207601732) (lf 5033517067)) (node (lf 1466419) (lf 963856087936204828) (lf 1466419) (lf 1466419)) (node (lf 121510733373595) (lf 105012755988492) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980598971) (lf 828739301008605196) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537312389) (lf 981880387217866798) (lf 10537312389) (lf 10537312389)) (node (lf 32439015923739) (lf 9298122875837170237480) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892581) (lf 120952655151140) (lf 1892581) (lf 1892581)) (node (lf 17249050849) (lf 7748542319452104507412) (lf 17249050849) (lf 17249050849))) (node (node (lf 221207) (lf 123156241842260) (lf 221207) (lf 221207)) (node (lf 98531217785703672605851654) (lf 1135009369000837178) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835899561) (lf 882810542673657912) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359031) (lf 8560181054193896308774) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 8560181064089500958776) (lf 4630585349)) (node (lf 128104447402121) (lf 1117005965339246616) (lf 128104447402121) (lf 128104447402121)) (node (lf 102158438020456222074355730) (lf 9150593986731289870426) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980582645) (lf 747672308155727880) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537246853) (lf 878301993364799516) (lf 990907372917112912) (lf 10537246853)) (node (lf 16443187379) (lf 1134992876326518812) (lf 16443187379) (lf 16443187379)) (node (lf 6241869853) (lf 945832893937762316) (lf 6241869853) (lf 6241869853)) (node (lf 14020102025498824769596) (lf 8117450174931155845132) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10330320810210796666888) (lf 963877534855512118) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8389107771) (lf 837765193840148526) (lf 8389107771) (lf 8389107771)) (node (lf 7852597349) (lf 945860936248999974) (lf 7852597349) (lf 7852597349)) (node (lf 3293453) (lf 5369102372) (lf 3293453) (lf 3293453))) (node (node (lf 8191210140627507527822) (lf 1080983768276009050) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 44535120437257) (lf 963883575726948424) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943787) (lf 103360469008444) (lf 16040943787) (lf 16040943787)) (node (lf 3506497) (lf 8560172049193664806954) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617368583) (lf 3539321) (lf 7748515319844572790844) (lf 2617368583)) (node (lf 15772016811) (lf 6715371533333206204444) (lf 15772016811) (lf 15772016811)) (node (lf 64327672045637) (lf 108864469721158) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781975) (lf 1098953083654111240) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805682313) (lf 1134996726765027356) (lf 10805682313) (lf 10805682313)) (node (lf 65424767508519) (lf 9297942731852075089960) (lf 65424767508519) (lf 65424767508519)) (node (lf 138553499295962) (lf 882786897200971796) (lf 138553499295962) (lf 138553499295962)) (node (lf 1056863) (lf 882786895388770324) (lf 1056863) (lf 1056863))) (node (node (lf 14698111115) (lf 1080966176089964602) (lf 14698111115) (lf 14698111115)) (node (lf 1564847) (lf 1135002771931168814) (lf 1564847) (lf 1564847)) (node (lf 7047274535) (lf 990885382885965866) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 108857020432420) (lf 3522845) (lf 3522845))) (node (node (lf 1400995) (lf 837755296490422296) (lf 1400995) (lf 1400995)) (node (lf 981897982089117834) (lf 1008926169741606984) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194343) (lf 1044942878508122180) (lf 16175194343) (lf 16175194343)) (node (lf 3490121) (lf 1098979471933243440) (lf 3490121) (lf 3490121)))) (node (node (node (lf 22541666164741) (lf 131954482479139) (lf 891820483728162884) (lf 22541666164741)) (node (lf 11142049619144025096206) (lf 8264925057125391384604) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 9076798001593970114710) (lf 860290892048072712) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283625) (lf 891787498379329544) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161191059) (lf 1080956280485314600) (lf 14161191059) (lf 14161191059)) (node (lf 8120639543) (lf 1008898681950765096) (lf 8120639543) (lf 8120639543)) (node (lf 12986944728738600452128) (lf 6375735332) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1958111) (lf 7305739396888977145876) (lf 1958111) (lf 1958111))) (node (node (lf 86322065875085) (lf 136352529055816) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663171) (lf 8855364996966898057270) (lf 1663171) (lf 1663171)) (node (lf 57731273269289) (lf 120952655151152) (lf 57731273269289) (lf 57731273269289)) (node (lf 3424553) (lf 91264834207782) (lf 3424553) (lf 3424553))) (node (node (lf 100616656707719) (lf 1134999473395925016) (lf 100616656707719) (lf 100616656707719)) (node (lf 61028331806791) (lf 8043744299713359953998) (lf 61028331806791) (lf 61028331806791)) (node (lf 17248952553) (lf 945866978798223434) (lf 17248952553) (lf 17248952553)) (node (lf 3195219) (lf 1098987168514752560) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 8560136028093227171896) (lf 1204359)) (node (lf 26940786647049) (lf 5637734424) (lf 26940786647049) (lf 26940786647049)) (node (lf 7584096337) (lf 1117024657037197396) (lf 7584096337) (lf 7584096337)) (node (lf 2007157) (lf 1098999263142862940) (lf 2007157) (lf 2007157))) (node (node (lf 13624254603) (lf 123158389325848) (lf 8560199086184591867974) (lf 13624254603)) (node (lf 11289920815357025861650) (lf 1116978477548503068) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8191345281055680184474) (lf 76972189679628) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 990868890009862156) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838675991) (lf 1080959579020197934) (lf 5838675991) (lf 5838675991)) (node (lf 138001394393267) (lf 8855446054063609479208) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876131) (lf 134148203995172) (lf 1876131) (lf 1876131)) (node (lf 1157563659344281824) (lf 8560235087493820203028) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 778263) (lf 131954482479188) (lf 778263) (lf 778263)) (node (lf 1035945575865442498) (lf 1008908577555513402) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1117020816129425576) (lf 105015709139000) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3277113) (lf 990883183661285414) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2483200005) (lf 3506545) (lf 8560199078488010473528) (lf 2483200005)) (node (lf 127554691580040) (lf 131948912214040) (lf 127554691580040) (lf 127554691580040)) (node (lf 133605361344659) (lf 9150666047623862812768) (lf 133605361344659) (lf 133605361344659)) (node (lf 2023543) (lf 747672310303211528) (lf 2023543) (lf 2023543))) (node (node (lf 3154239499) (lf 927831143905607708) (lf 1099005860212703312) (lf 3154239499)) (node (lf 12685090965) (lf 8855419025868775440412) (lf 12685090965) (lf 12685090965)) (node (lf 53332555767837) (lf 1044912086343999500) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980598973) (lf 8560181039900245147660) (lf 16980598973) (lf 16980598973))) (node (node (lf 1269787) (lf 1080971125167358006) (lf 1269787) (lf 1269787)) (node (lf 1548475) (lf 95663149350958) (lf 1548475) (lf 1548475)) (node (lf 7852564517) (lf 1098983323579875366) (lf 7852564517) (lf 7852564517)) (node (lf 3293461) (lf 846777889042399268) (lf 3293461) (lf 3293461))) (node (node (lf 6509830173) (lf 1135026965952036954) (lf 6509830173) (lf 6509830173)) (node (lf 12101532530700077023240) (lf 1117005965339246664) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1974507) (lf 1098983325056270396) (lf 1974507) (lf 1974507)) (node (lf 3195205) (lf 1098971775352045610) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10134560903) (lf 3391869) (lf 891816085681651772) (lf 10134560903)) (node (lf 8633913991695749628042) (lf 756690504942682140) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12544308438262509879316) (lf 134153237332063) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 66528440393833) (lf 7453313342881852227592) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10738581644) (lf 878301994170105896) (lf 10738581644) (lf 10738581644)) (node (lf 11437512781245968695318) (lf 8264961092519480180776) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 138553499295900) (lf 105013293219860) (lf 138553499295900) (lf 138553499295900)) (node (lf 974959) (lf 1098959680723779604) (lf 974959) (lf 974959))) (node (node (lf 15944730714125) (lf 1135014320964337722) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441184869865881632) (lf 837769591081353270) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 15638257863) (lf 105015306240048) (lf 15638257863) (lf 15638257863)) (node (lf 3490079) (lf 1098989367538040868) (lf 3490079) (lf 3490079))) (node (node (lf 10773348921001831055364) (lf 1008892084880637976) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6241787979) (lf 1080987063388209224) (lf 6241787979) (lf 6241787979)) (node (lf 16040943791) (lf 909835989198389318) (lf 16040943791) (lf 16040943791)) (node (lf 3391821) (lf 103359462211632) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9740205152082650513412) (lf 95668450738200) (lf 9002902928456405270596) (lf 9740205152082650513412)) (node (lf 96218744414351) (lf 819740898920677404) (lf 96218744414351) (lf 96218744414351)) (node (lf 16644833494) (lf 909832137216704520) (lf 16644833494) (lf 16644833494)) (node (lf 16712114361) (lf 990866690986868744) (lf 16712114361) (lf 16712114361))) (node (node (lf 14161240211) (lf 1135014319756378152) (lf 14161240211) (lf 14161240211)) (node (lf 8120639513) (lf 927833887852838952) (lf 8120639513) (lf 8120639513)) (node (lf 17248821469) (lf 105015977410596) (lf 17248821469) (lf 17248821469)) (node (lf 8658067577) (lf 8117396136133673811988) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506840682645) (lf 963883583041880142) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926681115941660810297348) (lf 1135007169977679926) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129453998121) (lf 860288695843356722) (lf 62129453998121) (lf 62129453998121)) (node (lf 3260715) (lf 6936804525309719674918) (lf 3260715) (lf 3260715))) (node (node (lf 8486322024707362447522) (lf 95663149137944) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 113813078204559) (lf 9298122896727891165262) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255348851) (lf 1098989372571549770) (lf 8255348851) (lf 8255348851)) (node (lf 3342675) (lf 1098989367538040880) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 286725) (lf 3490135) (lf 990907372917112880) (lf 286725)) (node (lf 26940786663461) (lf 100060390408216) (lf 26940786663461) (lf 26940786663461)) (node (lf 1071978770998050958) (lf 9298167932724164952142) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7718199347) (lf 127550328922192) (lf 7718199347) (lf 7718199347))) (node (node (lf 11342520453) (lf 107214866432024) (lf 945863679390908484) (lf 11342520453)) (node (lf 1071961176664260750) (lf 837755297430192156) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 67626072694859) (lf 990866691188293640) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056315) (lf 882782497342259212) (lf 2056315) (lf 2056315))) (node (node (lf 46731190542357) (lf 95668450951214) (lf 46731190542357) (lf 46731190542357)) (node (lf 136901614297257) (lf 981877083783987240) (lf 136901614297257) (lf 136901614297257)) (node (lf 876645) (lf 111063492804644) (lf 876645) (lf 876645)) (node (lf 8658034785) (lf 7305793440084505690132) (lf 8658034785) (lf 8658034785))) (node (node (lf 6936696433977169445004) (lf 1080977171206242382) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 125357547602052) (lf 9298239977124063477814) (lf 125357547602052) (lf 125357547602052)) (node (lf 108807751456828358694338600) (lf 105015306485810) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3244337) (lf 7231970444888118886438) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597579) (lf 3228003) (lf 7748515317645549535288) (lf 1597579)) (node (lf 31339370061833) (lf 136347495497752) (lf 31339370061833) (lf 31339370061833)) (node (lf 63227757764691) (lf 9150566962934502342742) (lf 63227757764691) (lf 63227757764691)) (node (lf 13724918087124272316500) (lf 74770012209160) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 7453250302387237781643) (lf 138549404860440) (lf 9003056051943247773766) (lf 7453250302387237781643)) (node (lf 16308986035) (lf 8265069172313467502620) (lf 16308986035) (lf 16308986035)) (node (lf 6510321755) (lf 882782499154460684) (lf 6510321755) (lf 6510321755)) (node (lf 70926889558077) (lf 828739302619283468) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 12282159239) (lf 837769597188259894) (lf 12282159239) (lf 12282159239)) (node (lf 7010609527555859234970) (lf 9298275998224501112872) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990891) (lf 860290894061338662) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 909818389160312868) (lf 3293443) (lf 3293443))) (node (node (lf 1564833) (lf 1008923975214694486) (lf 1564833) (lf 1564833)) (node (lf 44535120453701) (lf 8265105217603160948794) (lf 44535120453701) (lf 44535120453701)) (node (lf 8255266859) (lf 1044936275599810616) (lf 8255266859) (lf 8255266859)) (node (lf 3178813) (lf 9003056034351061729318) (lf 3178813) (lf 3178813)))) (node (node (node (lf 13221568645) (lf 3342709) (lf 8117513249515194957880) (lf 13221568645)) (node (lf 32438747488267) (lf 1080981565829988376) (lf 32438747488267) (lf 32438747488267)) (node (lf 8929206034056095482002) (lf 12818571300) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 828737101985349640) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695887) (lf 981874339434151964) (lf 1695887) (lf 1695887)) (node (lf 134153036562610) (lf 6715398561528040243240) (lf 134153036562610) (lf 134153036562610)) (node (lf 6241820701) (lf 860278798225293332) (lf 6241820701) (lf 6241820701)) (node (lf 16980549853) (lf 9002920912068589207564) (lf 16980549853) (lf 16980549853))) (node (node (lf 10537361555) (lf 107214866546746) (lf 10537361555) (lf 10537361555)) (node (lf 139100906021021) (lf 927837186387722286) (lf 139100906021021) (lf 139100906021021)) (node (lf 2007269) (lf 882810541734133802) (lf 2007269) (lf 2007269)) (node (lf 3473689) (lf 103359462211620) (lf 3473689) (lf 3473689))) (node (node (lf 15100813469) (lf 1117024662070427760) (lf 15100813469) (lf 15100813469)) (node (lf 5302214667) (lf 131948912214088) (lf 5302214667) (lf 5302214667)) (node (lf 138554573144292) (lf 909834883244310596) (lf 138554573144292) (lf 138554573144292)) (node (lf 3211591) (lf 882806686598234160) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208417415) (lf 3359103) (lf 945859281344397372) (lf 11208417415)) (node (lf 12617859212) (lf 9150341751067296202780) (lf 12617859212) (lf 12617859212)) (node (lf 12618104422856248573974) (lf 74773166325768) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259417144) (lf 7231970428395444469768) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3422724115) (lf 927848736896958504) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 837761895305265192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778319) (lf 1044940126843371540) (lf 778319) (lf 778319)) (node (lf 2105583) (lf 828743699055116308) (lf 2105583) (lf 2105583))) (node (node (lf 51131384569877) (lf 117660831105096) (lf 51131384569877) (lf 51131384569877)) (node (lf 1597507) (lf 963870381587365942) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 108864469516336) (lf 16577781927) (lf 16577781927)) (node (lf 3260709) (lf 765703199339659302) (lf 3260709) (lf 3260709))) (node (node (lf 30239724199943) (lf 92363808899096) (lf 30239724199943) (lf 30239724199943)) (node (lf 6241787973) (lf 1135043453861691464) (lf 6241787973) (lf 6241787973)) (node (lf 1974385) (lf 990900776048754758) (lf 1974385) (lf 1974385)) (node (lf 3490127) (lf 107757508788272) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473755) (lf 7305793456577180106802) (lf 77978150488493595035746308)) (node (lf 31339370061863) (lf 1116992771199516696) (lf 31339370061863) (lf 31339370061863)) (node (lf 6510223439) (lf 1080981565829988436) (lf 6510223439) (lf 6510223439)) (node (lf 16443662515) (lf 990907373118521426) (lf 16443662515) (lf 16443662515))) (node (node (lf 5033271307) (lf 113262784528408) (lf 8117513256112264724548) (lf 5033271307)) (node (lf 7583703087) (lf 9150422815860589019164) (lf 7583703087) (lf 7583703087)) (node (lf 138003542139091) (lf 1098953083654496264) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599027) (lf 7231871351402665394188) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182981046450943836164) (lf 95668451049518) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 33539064487979) (lf 1134999473396285480) (lf 33539064487979) (lf 33539064487979)) (node (lf 942183) (lf 115461539381284) (lf 942183) (lf 942183)) (node (lf 1056865) (lf 7748524305053594992660) (lf 1056865) (lf 1056865))) (node (node (lf 270363) (lf 1135020368882270286) (lf 270363) (lf 270363)) (node (lf 43435608825863) (lf 1008908577555415098) (lf 43435608825863) (lf 43435608825863)) (node (lf 132506789404841) (lf 1044940128856637490) (lf 132506789404841) (lf 132506789404841)) (node (lf 3277107) (lf 8560172046994641551398) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1089541) (lf 3211625) (lf 7453376419664914595896) (lf 1089541)) (node (lf 89464347826477860678582280) (lf 981897974504865816) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 102157552558725185994768402) (lf 9298167937122211463254) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712114419) (lf 909801896485879816) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537246859) (lf 783715955829489692) (lf 1098989367538090058) (lf 10537246859)) (node (lf 8929061901273685835922) (lf 1008892084881096732) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605909) (lf 909804096918732812) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658288700) (lf 7305793435686459179020) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 31337759301653) (lf 927848737836482614) (lf 31337759301653) (lf 31337759301653)) (node (lf 9224227823600260169882) (lf 819750795330633774) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990819) (lf 909832139229970470) (lf 1990819) (lf 1990819)) (node (lf 3260681) (lf 103358119936036) (lf 3260681) (lf 3260681))) (node (node (lf 1237135) (lf 1135024766928781398) (lf 1237135) (lf 1237135)) (node (lf 44535120453641) (lf 9298167921729048674362) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925323) (lf 891817742196850748) (lf 1925323) (lf 1925323)) (node (lf 3408193) (lf 6936777505910978658346) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1105927) (lf 3424633) (lf 7305793462074738245692) (lf 1105927)) (node (lf 10994736881380117200906) (lf 1117024657037197336) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327135158341) (lf 105015709261880) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130743) (lf 74772159791112) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892706439) (lf 1080953531236483100) (lf 13892706439) (lf 13892706439)) (node (lf 1499191) (lf 7895990182247599030312) (lf 1499191) (lf 1499191)) (node (lf 123709890977949) (lf 860288693830090772) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872513900345000124) (lf 1098955282677628940) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12550627475) (lf 981891933633462330) (lf 12550627475) (lf 12550627475)) (node (lf 16980091037) (lf 1008901980485746734) (lf 16980091037) (lf 16980091037)) (node (lf 7449944167) (lf 93464864358442) (lf 7449944167) (lf 7449944167)) (node (lf 3391773) (lf 945863679390810148) (lf 3391773) (lf 3391773))) (node (node (lf 352291) (lf 1135043458626453624) (lf 352291) (lf 352291)) (node (lf 120410416439435) (lf 1008923970718318664) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584210991) (lf 945863680263340100) (lf 7584210991) (lf 7584210991)) (node (lf 3375433) (lf 945857082320945200) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1122313) (lf 3539327) (lf 9002956967253887303740) (lf 1122313)) (node (lf 61026184060971) (lf 7600842270470639566876) (lf 61026184060971) (lf 61026184060971)) (node (lf 16577650887) (lf 860285394489851912) (lf 16577650887) (lf 16577650887)) (node (lf 136905775554745) (lf 882780299124572168) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10134659219) (lf 981891932425502760) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 927833887450136616) (lf 1515577) (lf 1515577)) (node (lf 1827023) (lf 105014500835364) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 990873288056373268) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736280076) (lf 131952334995528) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 680003) (lf 1116992771199664182) (lf 680003) (lf 680003)) (node (lf 62129454243913) (lf 115461539381296) (lf 62129454243913) (lf 62129454243913)) (node (lf 3211559) (lf 882796790993518630) (lf 3211559) (lf 3211559))) (node (node (lf 100617059377319) (lf 1008898681950502936) (lf 100617059377319) (lf 100617059377319)) (node (lf 1495245659191197708) (lf 1080977167783460942) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 13577380161132323012656) (lf 1098987168514957382) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3293521) (lf 1098986069003108400) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 7305757431078695960632) (lf 1335429)) (node (lf 57728185999399) (lf 1080966172666970136) (lf 57728185999399) (lf 57728185999399)) (node (lf 62128917192783) (lf 1135026961187029076) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846315699) (lf 1098993765584724050) (lf 16846315699) (lf 16846315699))) (node (node (lf 9597722763) (lf 117660831105048) (lf 9003056050843736145988) (lf 9597722763)) (node (lf 11289668611578869858322) (lf 981870486714122268) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 138003542139035) (lf 76972189581324) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846315739) (lf 882782497342357516) (lf 16846315739) (lf 16846315739))) (node (node (lf 85771907383428) (lf 981891932828155950) (lf 85771907383428) (lf 85771907383428)) (node (lf 11585104750433446281242) (lf 8265123222106065813544) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1925349) (lf 127556167467044) (lf 1925349) (lf 1925349)) (node (lf 17249018097) (lf 9002920916466635718676) (lf 17249018097) (lf 17249018097))) (node (node (lf 221199) (lf 123158389325908) (lf 221199) (lf 221199)) (node (lf 98531217821732469624815622) (lf 8265069188806141919290) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803241) (lf 882806688410271800) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424567) (lf 909818389563260966) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3375473) (lf 9002902921859335503928) (lf 1409392645)) (node (lf 128105521160329) (lf 1135020364117164056) (lf 128105521160329) (lf 128105521160329)) (node (lf 133605361377491) (lf 9298167939321234718810) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712114405) (lf 6789149491433807593480) (lf 16712114405) (lf 16712114405))) (node (node (lf 1155205) (lf 837759151358033948) (lf 1098993765584617552) (lf 1155205)) (node (lf 12685041813) (lf 8043744272225569259548) (lf 12685041813) (lf 12685041813)) (node (lf 68725718605853) (lf 990896930777956364) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599029) (lf 8560172032700990390284) (lf 16980599029) (lf 16980599029))) (node (node (lf 10330428900450345598996) (lf 981884785264377910) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723570860061) (lf 8855274920576303972398) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258181) (lf 990896932522786854) (lf 7047258181) (lf 7047258181)) (node (lf 3178773) (lf 120952453464100) (lf 3178773) (lf 3178773))) (node (node (lf 1318945) (lf 1080983770423492698) (lf 1318945) (lf 1318945)) (node (lf 57729259970569) (lf 981897974504865864) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250187) (lf 945860937725395004) (lf 16846250187) (lf 16846250187)) (node (lf 3522881) (lf 891806190077001770) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617434119) (lf 3187075) (lf 8117450201319434911804) (lf 2617434119)) (node (lf 12550758539) (lf 6862945485923151052828) (lf 12550758539) (lf 12550758539)) (node (lf 51132995510293) (lf 115461539487826) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 6936804508817045258248) (lf 16577781943) (lf 16577781943))) (node (node (lf 87970460827784) (lf 1135014318951071772) (lf 87970460827784) (lf 87970460827784)) (node (lf 30239992635415) (lf 819747495990444072) (lf 30239992635415) (lf 30239992635415)) (node (lf 123160135155868) (lf 891817739512496148) (lf 123160135155868) (lf 123160135155868)) (node (lf 1007735) (lf 909808493555646484) (lf 1007735) (lf 1007735))) (node (node (lf 14698373275) (lf 1080971125435793466) (lf 14698373275) (lf 14698373275)) (node (lf 4094107697) (lf 8855446057362144362542) (lf 4094107697) (lf 4094107697)) (node (lf 6912794663) (lf 1044940128319766570) (lf 6912794663) (lf 6912794663)) (node (lf 3359007) (lf 1044943972181000228) (lf 3359007) (lf 3359007))) (node (node (lf 1466531) (lf 85766739034136) (lf 1466531) (lf 1466531)) (node (lf 1053955576127045770) (lf 1080983764853276744) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194319) (lf 1044942872669577284) (lf 16175194319) (lf 16175194319)) (node (lf 3539273) (lf 882808885621522480) (lf 3539273) (lf 3539273)))) (node (node (node (lf 40133852209157) (lf 89620666875928) (lf 7748524331441874059332) (lf 40133852209157)) (node (lf 11142328842871013457958) (lf 8855220867485170778140) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 16711950551) (lf 882810539452432392) (lf 16711950551) (lf 16711950551)) (node (lf 17249018101) (lf 8560181037701221892104) (lf 17249018101) (lf 17249018101))) (node (node (lf 12013723795) (lf 1080971124227833896) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136281) (lf 1080956277062434856) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450695200) (lf 105015306240036) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958079) (lf 7453313349478921994260) (lf 1958079) (lf 1958079))) (node (node (lf 121506572230805) (lf 138549404860488) (lf 121506572230805) (lf 121506572230805)) (node (lf 1728707) (lf 1008906378532257846) (lf 1728707) (lf 1728707)) (node (lf 62129454227529) (lf 127556167467056) (lf 62129454227529) (lf 62129454227529)) (node (lf 3162411) (lf 1044926379994775590) (lf 3162411) (lf 3162411))) (node (node (lf 127005875314855) (lf 819750793317302296) (lf 127005875314855) (lf 127005875314855)) (node (lf 100949364644900102929465358) (lf 8265105228598277226574) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753663541480) (lf 990902975072010314) (lf 140753663541480) (lf 140753663541480)) (node (lf 3227987) (lf 111056043720752) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 9002857885863061717048) (lf 1335431)) (node (lf 57727649128485) (lf 117653516124184) (lf 57727649128485) (lf 57727649128485)) (node (lf 62128917192777) (lf 1135039055815114836) (lf 62128917192777) (lf 62128917192777)) (node (lf 66528306159701) (lf 1099005865245966440) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13624270987) (lf 131952334995480) (lf 945864778902536262) (lf 13624270987)) (node (lf 12550856883) (lf 1134992876326420508) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956933029675162) (lf 860285394758287372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 1098955282677366796) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838659603) (lf 1080971124630487086) (lf 5838659603) (lf 5838659603)) (node (lf 102816351084699) (lf 9150593959243499175976) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925351) (lf 860280998456541222) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 9003056024455457079316) (lf 3162371) (lf 3162371))) (node (node (lf 10551960966120767406094) (lf 136350381572180) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 963883583311200390) (lf 1080966172667183162) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1117024664621465768) (lf 101161445752888) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3359035) (lf 1044926379995037734) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3539313) (lf 945857082321141816) (lf 4630683653)) (node (lf 1044936279962468488) (lf 136347495596056) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1089990970954113218) (lf 9298240000213807661152) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147479) (lf 8560036922513145774088) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301985295) (lf 927848736091652124) (lf 9003002015344788996178) (lf 5301985295)) (node (lf 16443220153) (lf 9298140883638609985564) (lf 16443220153) (lf 16443220153)) (node (lf 8389402717) (lf 1098983321835044876) (lf 8389402717) (lf 8389402717)) (node (lf 17249050869) (lf 909804095912099852) (lf 17249050869) (lf 17249050869))) (node (node (lf 1946378251) (lf 1116992774085738550) (lf 1946378251) (lf 1946378251)) (node (lf 12685107357) (lf 1008901980485648430) (lf 12685107357) (lf 12685107357)) (node (lf 6778560549) (lf 1098969576328912934) (lf 6778560549) (lf 6778560549)) (node (lf 3326229) (lf 882806686598234148) (lf 3326229) (lf 3326229))) (node (node (lf 270361) (lf 1080987066810892384) (lf 270361) (lf 270361)) (node (lf 12101532530700077006856) (lf 1135020364117164104) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 2072811) (lf 1098981670956818492) (lf 2072811) (lf 2072811)) (node (lf 3260741) (lf 846774590507466800) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208302727) (lf 3416479) (lf 8560181066288524214332) (lf 11208302727)) (node (lf 12684976269) (lf 7895963154052764991516) (lf 12684976269) (lf 12684976269)) (node (lf 12544308438262509764628) (lf 860264503768612872) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 70926621122665) (lf 828737103596027912) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10738581640) (lf 837761900606865448) (lf 10738581640) (lf 10738581640)) (node (lf 11437512781245968597014) (lf 8855256902879259574312) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1826911) (lf 81370236452884) (lf 1826911) (lf 1826911)) (node (lf 974943) (lf 747678905225494548) (lf 974943) (lf 974943))) (node (node (lf 33537051025429) (lf 113262784528456) (lf 33537051025429) (lf 33537051025429)) (node (lf 1441222253529727024) (lf 837769591886659638) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 15638257831) (lf 105015708942384) (lf 15638257831) (lf 15638257831)) (node (lf 3522847) (lf 120952453726244) (lf 3522847) (lf 3522847))) (node (node (lf 10773348921001831055364) (lf 1080949679992307736) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5436432397) (lf 1117015860944044104) (lf 5436432397) (lf 5436432397)) (node (lf 16040911055) (lf 108864469598278) (lf 16040911055) (lf 16040911055)) (node (lf 3359055) (lf 990895278289027120) (lf 3359055) (lf 3359055)))) (node (node (node (lf 79791760605869319544422404) (lf 107214061027352) (lf 909834882237677636) (lf 79791760605869319544422404)) (node (lf 131403384971431) (lf 819740899725983772) (lf 131403384971431) (lf 131403384971431)) (node (lf 2031830) (lf 105012487913480) (lf 2031830) (lf 2031830)) (node (lf 17249018089) (lf 1044909887320621064) (lf 17249018089) (lf 17249018089))) (node (node (lf 14161436819) (lf 819750800632234030) (lf 14161436819) (lf 14161436819)) (node (lf 66524279021593) (lf 7896134297435675148328) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101304993) (lf 107764957872164) (lf 15101304993) (lf 15101304993)) (node (lf 8658067569) (lf 8560117993903508357140) (lf 8658067569) (lf 8658067569))) (node (node (lf 121508719763613) (lf 981897979403911246) (lf 121508719763613) (lf 121508719763613)) (node (lf 15302435010) (lf 8265105215404137693238) (lf 15302435010) (lf 15302435010)) (node (lf 66527500509225) (lf 860290894866645042) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359023) (lf 7231952430489609371686) (lf 3359023) (lf 3359023))) (node (node (lf 8486285992611741450374) (lf 1008901980485435416) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131405532717199) (lf 8265123242996786741326) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852679251) (lf 1098989367538212938) (lf 7852679251) (lf 7852679251)) (node (lf 3391829) (lf 115454224498736) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 548869) (lf 3359067) (lf 1098993765584617520) (lf 548869)) (node (lf 31338833174565) (lf 927841584031383576) (lf 31338833174565) (lf 31338833174565)) (node (lf 1071978770998018190) (lf 9298239990318203011150) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577896691) (lf 134153237332048) (lf 16577896691) (lf 16577896691))) (node (node (lf 92368171745412) (lf 10939334680) (lf 990899676335702084) (lf 92368171745412)) (node (lf 1071961176664227982) (lf 837755298235498524) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 104576584825608357357961242) (lf 1044940126038065160) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615707) (lf 909804095509135372) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182728842672787832836) (lf 107214061240366) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16711622825) (lf 1008898681950863400) (lf 16711622825) (lf 16711622825)) (node (lf 942181) (lf 111057050353700) (lf 942181) (lf 942181)) (node (lf 1056889) (lf 882786896194338836) (lf 1056889) (lf 1056889))) (node (node (lf 8117288054694580748428) (lf 1080977173353726030) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630279) (lf 102260219117626) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487591464) (lf 97862910869554) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3162419) (lf 7453367402570055188518) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1335443) (lf 3260771) (lf 8117450199120411656248) (lf 1335443)) (node (lf 57728186064937) (lf 138546787188760) (lf 57728186064937) (lf 57728186064937)) (node (lf 63228026200147) (lf 9298140915524447191126) (lf 63228026200147) (lf 63228026200147)) (node (lf 13724936101522781798484) (lf 828737101985251336) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1155085) (lf 138551552344088) (lf 945866977925791818) (lf 1155085)) (node (lf 16308920467) (lf 8855364982673246896156) (lf 16308920467) (lf 16308920467)) (node (lf 68725987057755) (lf 891817738975625228) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329235005) (lf 8117396131735627300876) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429642887) (lf 878304194132918326) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029098) (lf 6863008546213539004462) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925315) (lf 882810541465698342) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 91264834125860) (lf 3350935) (lf 3350935))) (node (node (lf 1269911) (lf 1008923977362178134) (lf 1269911) (lf 1269911)) (node (lf 57729259987013) (lf 8265123232001670463546) (lf 57729259987013) (lf 57729259987013)) (node (lf 7181262891) (lf 1098983324787834936) (lf 7181262891) (lf 7181262891)) (node (lf 3277117) (lf 846770192460939306) (lf 3277117) (lf 3277117)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 8560235107285029503032) (lf 10000375941)) (node (lf 10994520702000933650442) (lf 1008926169741606936) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 51132995625029) (lf 105014769737770) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130803) (lf 846751500763267080) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745222795) (lf 981891931620196380) (lf 11745222795) (lf 11745222795)) (node (lf 134152768077972) (lf 6862972514117985091624) (lf 134152768077972) (lf 134152768077972)) (node (lf 68725718556701) (lf 860280997248581652) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980549821) (lf 945832893065330700) (lf 16980549821) (lf 16980549821))) (node (node (lf 10537361547) (lf 927848738104918074) (lf 10537361547) (lf 10537361547)) (node (lf 1548445) (lf 8855364992568851546158) (lf 1548445) (lf 1548445)) (node (lf 1876165) (lf 882798991828877354) (lf 1876165) (lf 1876165)) (node (lf 3490073) (lf 891820483057057828) (lf 3490073) (lf 3490073))) (node (node (lf 1843361) (lf 1135039058432458864) (lf 1843361) (lf 1843361)) (node (lf 7181393995) (lf 136347495596104) (lf 7181393995) (lf 7181393995)) (node (lf 1957999) (lf 107764957970500) (lf 1957999) (lf 1957999)) (node (lf 3260743) (lf 891813885987192880) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355901063) (lf 3383707) (lf 990895278289190972) (lf 13355901063)) (node (lf 1433647) (lf 9297915703657241051164) (lf 1433647) (lf 1433647)) (node (lf 14430134471) (lf 860278797419986952) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710125199416) (lf 846751502105542664) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5570207763) (lf 107213658685480) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 8855274917277769089064) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843423) (lf 1044916484390510612) (lf 1843423) (lf 1843423)) (node (lf 2105535) (lf 882786895388868628) (lf 2105535) (lf 2105535))) (node (node (lf 85835946946058649289785356) (lf 119859854393416) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 565315) (lf 981884780365283382) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 111057050353712) (lf 15503777959) (lf 15503777959)) (node (lf 3309861) (lf 801731996492890150) (lf 3309861) (lf 3309861))) (node (node (lf 88859811120685952419553314) (lf 927833887449874456) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5436383245) (lf 963883575726997582) (lf 5436383245) (lf 5436383245)) (node (lf 62129454063665) (lf 1044943978019749958) (lf 62129454063665) (lf 62129454063665)) (node (lf 3539279) (lf 945863679390810160) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 882803388868755506) (lf 1106053)) (node (lf 26940786663433) (lf 102259413696536) (lf 26940786663433) (lf 26940786663433)) (node (lf 7583965263) (lf 1008926169741606996) (lf 7583965263) (lf 7583965263)) (node (lf 16577880275) (lf 1044950575089516626) (lf 16577880275) (lf 16577880275))) (node (node (lf 5033287691) (lf 10939432984) (lf 8560235113882099269700) (lf 5033287691)) (node (lf 7583703081) (lf 927827290380369948) (lf 7583703081) (lf 7583703081)) (node (lf 121510733439131) (lf 860268902083624972) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599019) (lf 747674509326467084) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182981046451145187332) (lf 107214061338670) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 33539064422427) (lf 8265105207707556298792) (lf 33539064422427) (lf 33539064422427)) (node (lf 942187) (lf 115455096930340) (lf 942187) (lf 942187)) (node (lf 17249050873) (lf 8560181044298291658772) (lf 17249050873) (lf 17249050873))) (node (node (lf 270351) (lf 117660831105108) (lf 270351) (lf 270351)) (node (lf 98531217821735768226848834) (lf 1080966172667084858) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136904835915945) (lf 1098976173398679602) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309875) (lf 9002893904764476096550) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1409359877) (lf 3309929) (lf 891813886658396216) (lf 1409359877)) (node (lf 101716168335497) (lf 1008919572671741976) (lf 101716168335497) (lf 101716168335497)) (node (lf 102158438002440724053245970) (lf 9298239994716249522262) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980549875) (lf 74772159692808) (lf 16980549875) (lf 16980549875))) (node (node (lf 1155211) (lf 878297595318222876) (lf 9002956974950468698186) (lf 1155211)) (node (lf 12685090995) (lf 1080949679992766492) (lf 12685090995) (lf 12685090995)) (node (lf 51133398294557) (lf 76972189941772) (lf 51133398294557) (lf 51133398294557)) (node (lf 14020102025499227422780) (lf 7453367388276404027404) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 31337759301641) (lf 100066497560630) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548349) (lf 8264961095818015064110) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 105014501179430) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 107756703318052) (lf 3293449) (lf 3293449))) (node (node (lf 1564823) (lf 1008926174237950042) (lf 1564823) (lf 1564823)) (node (lf 57729259986953) (lf 9298239979323086733370) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925291) (lf 909832140706365500) (lf 1925291) (lf 1925291)) (node (lf 3440961) (lf 6936804527508742930474) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617319431) (lf 3449251) (lf 7453367414664683094076) (lf 2617319431)) (node (lf 12550791339) (lf 1135039055815114776) (lf 12550791339) (lf 12550791339)) (node (lf 46734814781461) (lf 105015977697340) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880279) (lf 945830694041813000) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892968591) (lf 1080971123422527516) (lf 13892968591) (lf 13892968591)) (node (lf 31339772796967) (lf 8264925063722461151272) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103053766813) (lf 860290892853379092) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056891) (lf 9003001976861882023948) (lf 1056891) (lf 1056891))) (node (node (lf 14698111123) (lf 1008908582051905594) (lf 14698111123) (lf 14698111123)) (node (lf 1564859) (lf 1080959575597416494) (lf 1564859) (lf 1564859)) (node (lf 7986815079) (lf 945860936517435434) (lf 7986815079) (lf 7986815079)) (node (lf 3440925) (lf 1044942872669356068) (lf 3440925) (lf 3440925))) (node (node (lf 417827) (lf 756690501989793816) (lf 417827) (lf 417827)) (node (lf 129206509461643) (lf 1080981565829988424) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449731119) (lf 990899682979577924) (lf 7449731119) (lf 7449731119)) (node (lf 3424585) (lf 990893079265738800) (lf 3424585) (lf 3424585)))) (node (node (node (lf 22541666164743) (lf 107214597963811) (lf 9003002003250161090620) (lf 22541666164743)) (node (lf 61026184060967) (lf 783712102706954268) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430036119) (lf 801715506838388744) (lf 14430036119) (lf 14430036119)) (node (lf 16712130793) (lf 8560172030501967134728) (lf 16712130793) (lf 16712130793))) (node (node (lf 10403094675) (lf 1008898686447255592) (lf 10403094675) (lf 10403094675)) (node (lf 3825655849) (lf 92364614467624) (lf 3825655849) (lf 3825655849)) (node (lf 1843297) (lf 105014769303588) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 1098959680723877908) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663780156267462668) (lf 131954482479176) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1614019) (lf 7896134305132256542774) (lf 1614019) (lf 1614019)) (node (lf 66527500755017) (lf 115455096930352) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227943) (lf 891803990382477350) (lf 3227943) (lf 3227943))) (node (node (lf 96218610196615) (lf 1080956277062172696) (lf 96218610196615) (lf 96218610196615)) (node (lf 1695823) (lf 1117005965339295822) (lf 1695823) (lf 1695823)) (node (lf 111225898279995991730552880) (lf 111063492853834) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3342673) (lf 108857020432432) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 7453331383668640809016) (lf 1597573)) (node (lf 57727112241161) (lf 1116994970222805016) (lf 57727112241161) (lf 57727112241161)) (node (lf 6510223433) (lf 1080987063388209236) (lf 6510223433) (lf 6510223433)) (node (lf 16309182643) (lf 1044956066809110620) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403029131) (lf 119859854393368) (lf 909835981749305414) (lf 10403029131)) (node (lf 11289920815357227327522) (lf 1008892084880998428) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 138003407855819) (lf 860278797688422412) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315707) (lf 909804095509233676) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237015) (lf 1008901984982138926) (lf 1237015) (lf 1237015)) (node (lf 11585104750433446215706) (lf 8855419032465845207080) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1990885) (lf 127550328922148) (lf 1990885) (lf 1990885)) (node (lf 17249018081) (lf 1044916484390387732) (lf 17249018081) (lf 17249018081))) (node (node (lf 778267) (lf 131952334995540) (lf 778267) (lf 778267)) (node (lf 98531217821735768159698950) (lf 8855364999165921312826) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117024664621465828) (lf 891817741928415288) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506487) (lf 8560199068592405823526) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483134469) (lf 3457393) (lf 909828285167910968) (lf 2483134469)) (node (lf 101166412513416) (lf 119852807913496) (lf 101166412513416) (lf 101166412513416)) (node (lf 120410953375891) (lf 9150666044325327929434) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980549861) (lf 7231871349203642138632) (lf 16980549861) (lf 16980549861))) (node (node (lf 1286285) (lf 89620667236380) (lf 1044956066809086032) (lf 1286285)) (node (lf 16443220147) (lf 8855401011470265925660) (lf 16443220147) (lf 16443220147)) (node (lf 6510321749) (lf 990868890211549196) (lf 6510321749) (lf 6510321749)) (node (lf 139105067245789) (lf 9002893890470824935436) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10330428900450345598984) (lf 981891933365026870) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8389107741) (lf 9297996778346138517550) (lf 8389107741) (lf 8389107741)) (node (lf 7047258149) (lf 990883183862710310) (lf 7047258149) (lf 7047258149)) (node (lf 3195157) (lf 127550328537124) (lf 3195157) (lf 3195157))) (node (node (lf 2214830105) (lf 1117012567442522202) (lf 2214830105) (lf 2214830105)) (node (lf 57729796874249) (lf 1008919572671742024) (lf 57729796874249) (lf 57729796874249)) (node (lf 15772246187) (lf 990896933999181884) (lf 15772246187) (lf 15772246187)) (node (lf 3547567) (lf 990885382684540970) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 3219847) (lf 8560172059089269456956) (lf 4765048839)) (node (lf 15772115115) (lf 756690504137375772) (lf 15772115115) (lf 15772115115)) (node (lf 64327672045589) (lf 120959097626716) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577650871) (lf 7231952413996934955016) (lf 16577650871) (lf 16577650871))) (node (node (lf 87970460827784) (lf 878297596123529256) (lf 87970460827784) (lf 87970460827784)) (node (lf 65424633258023) (lf 7600878305864728363048) (lf 65424633258023) (lf 65424633258023)) (node (lf 1135030266232520860) (lf 891794096455729172) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007727) (lf 945837291111481364) (lf 1007727) (lf 1007727))) (node (node (lf 8043618171440365453450) (lf 1116994973108994106) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 3825606689) (lf 9298167915131978907694) (lf 3825606689) (lf 3825606689)) (node (lf 16040927463) (lf 1098983323848310826) (lf 16040927463) (lf 16040927463)) (node (lf 3408159) (lf 111056043720740) (lf 3408159) (lf 3408159))) (node (node (lf 1315073083908046852) (lf 927827290380009496) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1053962173196812426) (lf 1117012562409111624) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194287) (lf 1098986074036666436) (lf 16175194287) (lf 16175194287)) (node (lf 3162443) (lf 891816085010481200) (lf 3162443) (lf 3162443)))) (node (node (node (lf 40134926082057) (lf 107212852920344) (lf 8117459212916736180292) (lf 40134926082057)) (node (lf 11142328842871013457934) (lf 9297942725255005323292) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 16644833494) (lf 882780300131205128) (lf 16644833494) (lf 16644833494)) (node (lf 141303956283577) (lf 909801896888844296) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14161207443) (lf 1116999921246863400) (lf 14161207443) (lf 14161207443)) (node (lf 3825541145) (lf 1116985074618269736) (lf 3825541145) (lf 3825541145)) (node (lf 106390194929471084095471648) (lf 97862910623780) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445859000902036996286) (lf 828743700665794580) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506572230797) (lf 138551552344136) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 1080963973643927606) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 134153237332016) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195179) (lf 1098969576328527910) (lf 3195179) (lf 3195179))) (node (node (lf 127005875364007) (lf 837765192095219736) (lf 127005875364007) (lf 127005875364007)) (node (lf 100949364644900102929432590) (lf 8855401038958056620110) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1990771) (lf 1044946177043005514) (lf 1990771) (lf 1990771)) (node (lf 3277139) (lf 990902974870536240) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 7305793459875714990136) (lf 1597575)) (node (lf 31338833158153) (lf 119852807815192) (lf 31338833158153) (lf 31338833158153)) (node (lf 12396716473473078771784) (lf 1135043453861691476) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 68727597867093) (lf 1099005860212703327) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11476885643) (lf 131954482479128) (lf 990900775847329862) (lf 11476885643)) (node (lf 12282388627) (lf 927827290783072284) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029609626) (lf 860288693293219852) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 7231952416195958210572) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838921751) (lf 1116988376039227438) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109995) (lf 9298167911833444024360) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990887) (lf 105014500917286) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 91262686642212) (lf 3187075) (lf 3187075))) (node (node (lf 1319067) (lf 136352529055828) (lf 1319067) (lf 1319067)) (node (lf 1035941177349128326) (lf 1116994970223018042) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117024664621449384) (lf 945860937456959544) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3391803) (lf 1098969576328790054) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3178869) (lf 990893079265935416) (lf 4630814725)) (node (lf 1044936279962468488) (lf 138546787287064) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 981902380672499858) (lf 105012488036360) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147447) (lf 7231889363602151653384) (lf 8121147447) (lf 8121147447))) (node (node (lf 1171595) (lf 89620667334684) (lf 9003056058540317540434) (lf 1171595)) (node (lf 16443187349) (lf 8855446047466539712540) (lf 16443187349) (lf 16443187349)) (node (lf 6510321693) (lf 1098955282677751820) (lf 6510321693) (lf 6510321693)) (node (lf 141304224719069) (lf 7748542315054057996300) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3959660571) (lf 1116999922186387510) (lf 3959660571) (lf 3959660571)) (node (lf 16980091067) (lf 1080959575597318190) (lf 16980091067) (lf 16980091067)) (node (lf 1908965) (lf 105014769352746) (lf 1908965) (lf 1908965)) (node (lf 3375385) (lf 101160438923300) (lf 3375385) (lf 3375385))) (node (node (lf 6509830169) (lf 1080987068958376032) (lf 6509830169) (lf 6509830169)) (node (lf 1663051) (lf 117653516222536) (lf 1663051) (lf 1663051)) (node (lf 1974501) (lf 891820491177246788) (lf 1974501) (lf 1974501)) (node (lf 3293509) (lf 97861903990832) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355786375) (lf 3441021) (lf 909830484191166524) (lf 13355786375)) (node (lf 1548459) (lf 8043537106642709839900) (lf 1548459) (lf 1548459)) (node (lf 1761367) (lf 860268901815189512) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 7748461248061741924360) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10738565256) (lf 878304193193394216) (lf 10738565256) (lf 10738565256)) (node (lf 101717107957927) (lf 9150404808059149271080) (lf 101717107957927) (lf 101717107957927)) (node (lf 794719) (lf 945860935041040404) (lf 794719) (lf 794719)) (node (lf 14093889000144529899614) (lf 7231871355800711905300) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 33537319477269) (lf 10939433032) (lf 33537319477269) (lf 33537319477269)) (node (lf 1441222253529727008) (lf 8855274924974350483510) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 16040911047) (lf 105015977410608) (lf 16040911047) (lf 16040911047)) (node (lf 3178789) (lf 127550328799268) (lf 3178789) (lf 3178789))) (node (node (lf 1315106069256880132) (lf 1134992876326060056) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6241738821) (lf 1135030259721961544) (lf 6241738821) (lf 6241738821)) (node (lf 16040911023) (lf 108858027147334) (lf 16040911023) (lf 16040911023)) (node (lf 3408207) (lf 1044938474622779440) (lf 3408207) (lf 3408207)))) (node (node (node (lf 9740205152083657170950) (lf 100066497314840) (lf 8117477227315245695044) (lf 9740205152083657170950)) (node (lf 131403384971407) (lf 8855256896282189807644) (lf 131403384971407) (lf 131403384971407)) (node (lf 16644833494) (lf 74773166686216) (lf 16644833494) (lf 16644833494)) (node (lf 17249018041) (lf 6789068428839538032652) (lf 17249018041) (lf 17249018041))) (node (node (lf 7748434236364146507923) (lf 878301994572759086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511308765289750265880) (lf 8855364989270316662824) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 17248821409) (lf 107758515421220) (lf 17248821409) (lf 17248821409)) (node (lf 8658067553) (lf 9002839851673342902292) (lf 8658067553) (lf 8658067553))) (node (node (lf 103914386137229) (lf 981897981551394894) (lf 103914386137229) (lf 103914386137229)) (node (lf 13222035588) (lf 8265123229802647207990) (lf 13222035588) (lf 13222035588)) (node (lf 108807751488355205487820872) (lf 882810542271004722) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3440943) (lf 7305739406784581795878) (lf 3440943) (lf 3440943))) (node (node (lf 8486322021408760414342) (lf 1080959575597105176) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405532684431) (lf 9150566958536455831630) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679219) (lf 115461539381328) (lf 7852679219) (lf 7852679219)) (node (lf 3424597) (lf 120952453726256) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p32422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d740ce47558eb20672392c75503390036392800c8e3b1c74006448789c2121a231c4e308c51186271846088cb138c23243f789ca0fda218c36d086113d626f84f489e3137c27844f389be13ca8cec1c1233946361a7918c87070dbc1c1517d83a245f28c1c1d3230545d61a79174a2ff0dd48bf511d8e1a44728aac5a722a944de1b99136a24b0dcc892512986e644a288bc369222d0e061b78380a1d70d4c87551c1809243628dfc04b06fd0a0e1a98282881313b4204438586e60e1224cc4e909310df61b7837c87a70dcc1e943d186e60f42201c4ed080510062768400880f13b420342e586a20b92174c35105d10bae1a882ea887b0dd421e432d869e0cb2193c34f064d0c961a7832483ff07440ff41fb83a207ea100c1d1040111161ba8444887f0dd421f41f983a207e21d0c371074111ce275847285c70d4417142e786a20b9a156c1d50559096e0e9825a87470dc41d1439f86e20e7a1cdc37107350e761b8839c87ab0dcc1ea43d786e60f5a221c3750885128627484a0893b13a424e449b89d2126a24fc4e9093d14062738500a3430dc48d0517b86ea45ea882c351220946f602490daa377012c3fb51b98bae17d28dbc0dd00c207f28dac135236720643a1c84f0e8546c60618280a35f123c0d947578eae06728d6c03d06f51dce4278772a3571e5c402c81f10091e564278794a35301840d951a7849e0c92771c62506f61efc4214ee19dc23b8a8d2c73b1085468e2b2855d0d05468603485670745031e06580c700550dee1b3837aa33f148400f81fca33b137c38684f489771c3425d8105230244c48cc5171866246727c5cf8b13ca0bc456a4f8b85ee45c2220c37508813b868cf8ee108b23e2a8cfc451089a3b7a8cec4bb2309466e1a980c321d546660dc8331027e05aa847c45908a2423a8cbc153232b02fc0d951938a7e166a8c8c1bb104205ac3a9c7b70ea546160e09184a31f050c3458423090d4636349832689f3137c27c4383808a0e0a8c5c55d0b3546262e985d10a5d461e40c884d909e21328c0c4df037612ec27a506d85f20bec17989e2a0b30be417d88788883185c2204a0da3022832058c14701620612771cee31f46113c7c74f039e0641b42279058a00f3fb4777844f200d110607e844091ef23dc17b88a2a30b137c38684f522420d828c1c3730b6e14ba194c34f0651460617b82f115bd283650682ef13e145fe0798442a2fb01740ff517b89d213ac21e51798aca158437b4299839e0a628bbc37501e611028bac693065145ce1ba8440a2e30bbc502472f90261cba8b7c8e505ee22328b6c043010d45ae1748125010d3fee1b8855b073d3fce7f98ffb07e2400a8b4d07b21060fc4845516783a215740fd432b869e0caa8b2c34f0d260caa8b1c149031545860e180b701b50a1e1a98286a2bf14d42c2515d8506176e2ef85db0a5d456e1da853506f545661f483e707ba41fa8abc34f0c1218341935155839a024c12647bf90261efa8a9c0e70076114487f90f902151cee409873a8e7b1ea439e51518a3a147c34f50cf8ace433a8a7c53f0aba44ba202c4e7018a10128a6c0c301b5452e380835ea29300c40ef5147a25e1c3c37b5145838e44b23c3c0930495037e42a878681b3037c0d180d8a287031406b51418436083c791513f9e5e08247b6513d8a5e18ac2e2513b8e561eea89cc02b21a60aa4173513781360f4a89ac4eb21aa00ac0a281b28efb219c3be5133834a06c406b5131902e1d3642e874ca25f1a3c346852ea25b030c06e512b9e663dcc1048e4c83fb07440fe512981360f52867c1d1219d449e0a084888fb313b406787d8a24b026c1eb512389be070488e84f722431ecc40ec81f1039447e177911d83820d8a88dc4e9069e1a7437b438180960e0288cc45901ca04320eec53703b9445e2aa80570729445604f85230a42147412d814d0055444e104911183b6443e03d910d8ec21cae42b872aa2172004433873ea2131c7c3dc5107843a076a0efc1c903bd441632b812905cd1f5e3eb88550ebd440e2f985f10ded440622880e7021943fe29d81dea1fb06ec0ce84f50eaa219c40a50fb821a43e63b2873990661ce287bc6690ce61bda87ac6a10b7a18842fb852ea1e7046c31e90f1826e1994877c747103e2142876c1a303420a1c37782e8a1d7175c14350e9823218fc16e86650f26219c42450e78cde439633e86f6a1c7026c2d683d509da101c37286eb0be2438636685c4a1bf0dcc2db80a307a9437629785e30c121bda416c0ef01da06ca3ecc5e108090a161a982848ee313b420247278e4e1dc23e4c8130f911f0e42a87d68e3f1c7c3e14005800a000c3ec47f786de43723bac8550ee91c8e39187f6800f001c00087f58aa20e4a390c72110591f6618685ff05351e36391878c8f8b1c843e2437f86de0dfa3c4c7d9108e1fd23b6c76d10ae1e2286ec5490705436e1b7854307010a061a982808eef1db442b87768ed721543b550d986de0e0286bc78b0ef3211c3bc50d58246049c01550d3824a048401550d18a7e17d2867c06903fd43363ce886710b11ca640d8729106e17b2865c083010a00aa864c1d1003e148410050c788a6111c82441db8392076a837c6e70dc20524194506386e60dbc82c906307be41ba862c4190836103c5db50c380c201940d9438580920e12860c1c106bd) (ReplayFast.packedGroup 6 0x4b4e07d80f703652af625e84bf094a2af24efc4bd097e277a968c04302294b3e25e84bf096e2aca966c0110032021a965c705248706fc92152c982920cf40c252c7869e05240d952c5899a1402961c5e1019e101a958c11f25614b060a183168f3f1e7c3d65275868a49d28f1c1c123c549de26881c522c5167e41292768b3b1674289859ea283137c08d914109f14ace2f092b2a57f09848e452bd8d0e1aba3f1c7e310354aee25c81bf257313d48ad86aca2bb1bfc8ae52b7818e0a1a95ac37506e6126a959c0cf050d4ac632282daa48b49143f052af8eb21f9a956c14f03654aae37086e5093e4aa60d48770a54f1d4c0b65213827e1a24909816ca54b1d0c3aa52a38ea61ab2950c25105094a7e3ce8725062a045c14982e6a53b0504243529b8352127a94cc24f2393033c8e4528ba51608da92ac1c524a949ae1a7926aa52f010c89f802aa52b456c27a529383520372948c04506fd4a3e3a187af06c5475e033846f0ac60e8209cc1b7020a04e48eb8168a36706ec08291b3230147860e091e0a51b0554194528b81ba0904060858d040214bc32890eca513200c40c52879cfa38bc1058e3aa50b04140b452839012205a940c36124ff05b493ec7510f6548ee91d837aa4031c4c90051359002205427c4147828a051c86540b3816644d292bc13f24ad49ee0a281470055495e19a9256a4f3046409b47df90121f7a93bc8350bd949d60a49164a4e713e48d9d1b302713a6e74d8e9507be3a5a938c64f0ded49be1e0926d8b9e0fd2935c6970652184630886f6a4d3173c13b52678b0a49963908760a4c7498c1f583e31fc5498e7f483e11fed4866127921903524592930c13f066205b292fc3370e020d8292ec81924b71f3c1dd525989821bfc27b52578d120c5a92ac7190a0143ae2eb80c30bea43ac06e525386f241f2928c1c10e1a13e2927c70106c24936357924b90821eb2924c7d1103543ae11990eaa48f07b417481ad21d549164018464a48713e48d98136a48301241bf523f80da078411d520989d6482291ec1db24771da43e0523986f20f0483e52378d160f042445235810a02d406c523386be475409b5231a1a60ba2917c0bd07ed48b634e84a0a457098c06c52298b7e14ba913c0b5015e00aa912c38924471914910c11f08c9487634b921ca43f030406e521d829a0aac19652178b9a0a3490b521b818648661278284a42f47b441e85eca42b1bf426481410d0e0f0435791f50911484e35787538ea6218a908c1c7241f031406e520d81864582905c05d03f945768ae84f6a413195c37b52078aba07f2902c54706f9480e08d8136a40307142688500a38b175406285f521a2471420351ff8296127a8fec451210947ee2b383a0a3f306a406b51f78d0e12228fac7d310c1473e8e785eca3e7055434e849ea3e304140b551ef8e9220428f6c1b923cd47ae8f191e98f66207427c51e78e160d828f2c0c30509478e3868360a26344c40b651cb8186472a8f0c70d06c2477e89084f6a3bb20dc2f751db9fd20f9c74d51d98b960e241fb483d8f6a20f28ebc74d0e81473e8e784f8a3ab1d1c3d951d387120eea8e8c423090d473e40e883aa39b030c12791cb8bae0a128e4c5e10509471e2e78278a38b156c2cd51c38a860df28d3c7230f79465e3438486a31f0f847a5516b9032200c231515d8d5e456e4208816a2a7085c79b514f8f6620748ce51418e4a205289fc05900b606ca89ec19d104d44e62ea8406a24f14e4771511f8d0e20e288cc5d50be93ce679785391e71444e37f84c109e9441e2268ee68f431e8437f84c1103a13d287fc7a3104143f605380d8a1c714fc87150f58b8643d2876c351227143a62a2913ca0b3137c87e4a0d86a245aa47bc35322b921b6018911290d7450489f486985ea43a2433c34f234d2196274919690bb13848c7485b8066456a42bd05911ed21568368a0c909f07448a748478392454a3c3c5a70f0d20e627091268feb0694876436986d21fd240fc03b21fd204e29d81de83bb07240ee480f8e1a447a3dbc03d22310f2629b9106852b073c14a41d78392075a124c1cd049109360e6824c84970734125436b86d60f2227bc4df09ed0e3e1b4838e872b0da41ca41eb839607aa0f3c1cb03cd07a60e581e883b307240ec4247839a091a14dc1cf05350a5e0e78296885f0db4217439186d20e421c9c36907250e5e1b4839688570db4215443386da10ca216c36d08591226270848887eb13941fa47598f6e1d623dac7b70f691e8e3db87a28f331edc3cc47498f6e1d220cec81f03391d4640f87508fcb207c3f247d3903e203a3d4c81f0fa51d1e40f87468ed31ea43b447318f521cc23c8c7a90f210036409800c8fdb204c3f6473390261cca3fcc8130ff120de41c88368fc720e43f147d190721f423c0c8390f011ffe42787fe9007213c40147cf909e1f3a420c85d10b5202642e88088ffb21743fe47db90ba1f6a3cfc85d0f3d209643388248e4b219c392480790ce201a400c86710011f7643387dc8f3b219c3ce479390ce1e4a419c83310811e9e41987a68f3720cc3cd47eb908e1faa3c2c8470f091fa642b87e88ebb21543ae471d90aa1c723f8c8550fe11b7e43686de905321a436f482790d61b7a412c8650dbd1446413851090472094288475d904614423adc8290a2106763ad819c8eb3)) (q (ReplayFast.packedGroup 6 0x18e29bec0e101ca0ab467a537986a221541848cf89a4333b46808d1506a20d4c9bc9371060e318c0fc81fb1a6a003c00c801b0a3a147c67a834f06a6096c67781cf00a20e9c2a8836726fa1ee438f8393072a0fbc22f83d522e6341468685a71a414df61b3885b26fa19ec68c537d88a6113422c8d111a1a330422181150916060468283e119254de632c8ced1a02345437a86e706a21bc41a98cf90d061514319937918c60174100851d26f717d42e25379874e00cc028822b267220bc397807aa6d700fc9b581daa6ef014403e53758d8e4dce1aa8daca60b00ec098821f2609376e1309353194e0f846ed5371845e4c7a9b7c1d926db49942c0536b8ec21c8499c5363a476076a69ac34f06a20d4c0fc81fb003634d29b0c09904b531ee28e854b22520fbc1c9436999da0d441a981f903f64c7c02680190a3a31e463d83d5074e0fbc1b4535f99da0d441a9854b0aa2080402e8c78a6a70d3c1a993518b6e028c12d53458062077287cc73b021934ee16186c90c7134d628f82ac9a6714dc93381dc9a5f443403e4d2d89ca02f40ce4d2781ca43e2692c75f0e3e0da2691c7f90ecd3486302875c9a3f00343b34ced86a20d4c662c56700d2080264bc5ad2249041e08393511a4d041e0838d3507ca34ba083cced26a2349c29e803f03be1d7c3f88d2f020e33141f383d9192e34b42d6912504c6120c2458d251a3e34cc1aa8d23057e0ac469d8d21268a11340758430a6a3041c8df8cc4a67f119c23c532d8d42136a995c4d3264318cc2404d39a476077a633c551071d2a060c08114820f4cac0838d3b08b211446938d3326c61d7c38f93511a722a0428b837f2522004c633933f22e534ae245912495034cac083932d1a75041e995935319da00ec5408d2b1a6a1154693854907064c843b3873b020e058c8e08c969a572a04995935319da00ec9b1875f0ece037c39d81070a8a34ac15e82b30cf634946908331053617dc9af8638a6bb119c9abc05f074134ae69193630ec21c84995810119da0df4693853d089e34cc305934f05861b249ae86391a72196411093391a56119c8b9801b0742152c1bc858495034cac5408d3508aa349c68ec54906f92a069958a811a721b149ab4a81950219ec67682bd1a4a0d44184820326221d7c38f936b18ce151406f82b31a424cac9a9936d1a66181414d844f061a349c9b08d1ca6db182c99f863908f6132c21e536b8cf64cac9978d2708aa113c69a8d3326d3182c9b3c6c526ab151431c4a81a6560404691813118ce4cbc6938455089e34d46998a81269e0b0a540c13118ce0bec17882f7265604149a98ced06a24d8c364875f0ec24d5c06f87211a724da429b850d0b0a2a0431a83831a4e0ec46974a81868e2a02995d35326c61d7c06f8765106633b401d87670e760434085932b26ce4d5469d5369857a0adc6918d2105e20a629b3c1b9268a189c31283370e020bec692835f1a461ebc15787951a424b7c14c5355a6aa34d42a286c526ce319c995935319da00ec9aa8d3526c61d9c39d810d02b21efc3af87f10706349c1bd84d9090634bc1d883d91a7234b433c848b0c7234cc2fb8430a6cf33b401d935326c61d9c39d810b021a1d7c06f81311a460af4159867b1a4a348431c833126cb17dc14d532b99da14c429e932aa6c733b401d81df0a6214f4693838326414d5667681c926c634ec40f8ced26a600ec9aa8766a6c74d4c676803b26c6319c99087670e760434085816502624d92990cc6719da4c8498853659a4a0af4691536399da00ec9978d270a7a4d8c3b381dea6c733b49a9803b26ab1cec9aa810ca6c30d3c1a985af06fe004412d535582c605949aa535fa6be34940b286c51a694d7e36484c51a694d762a0844f1a664d6e33c93598c1618e29abc5410cf218e43058d33089e4caa9aacd2504c6325a9a2c5ff268a34829a9c0e701ca34cc9a78d20a6a311648e18d26a69f0d3c1a8934d81fa185c156534b8b5a17129a4c54307054d1e13182caa68b0d3c1a885f70bfa0ab407e8d32a687012c86d51a5821646943125341a64e076a87cc10b21f2077299fc45f08ce34ac99ec3af0aa201441ca533b8076042c87c81daa6730e9c2a8915ea66f119c8bb533588ce4cce2ad83a0a6631814075842ea65f15241c1532d88b24cae1be8d26a653077c993c625264b20cc3b253238bfe1892990c21b1a3d45ae22a844f22d6467298fc35106a64c7602e81f8a6371a2441253198f261eaa98bc51f073e185298ac1d303a20a0a30ac43908e5184630a8610a6271a2435752a18056031c95053118076075a987c54923814c3638c930b838e1402984c285050e094c0f8852ea4db02f493653078c7a046c232530580fa44340ed52b98dfe4ae209ec0bf018200aa054c0a9027a05b2981c13f26031a2418a52ff8686459297ec65505d54bee322811f05b94be6260816ca5ef046c31e8462a5eb132490952f39fe20ea47f552f185264bbe30d82c8a5db087c79b52eb8a7a0dea974d2e925d63d0410d8fd0a5d708a41118f2aa5d33914730821d1c4d4b9e25e9213866a484a14fd0d300560a7c17352e585460ca2971c41d08222a9a970c415153144c689884f4a5970bd496552df85ea046431f82dca5bb15f443452db825211ca96cc68722b94b5e0df8136a5ab18f433052cb82324b2a0a2c1450309) (ReplayFast.packedGroup 6 0x31e42c0805d0bca08041c9c51d0b890da6101822104464c7c63842dd820e481416e865919da0d441a99371060e07ec2a58369023a088c33d8c8a823b00fc08e436986a6041c1a8830703f6144c9b8920519da36fc6eb8c750c66088c1d7882e85bb196467686e706a21bc41a9861b0d064dc418381fb0a960b746df8c7504460ebc933934485bb33b401f8369023b076c9b5876118f21c841da915e81d3041c9028007039204742c28367007e0da40ed875f0ece1d8438f80df0e5e1efc3908831076a216c22c8453089a0e4c6f0915f0b06196c32e861d0eba17249c882ed020e33b46298ddb19aa352415882bb0b4a360c6d686df061a1e6414d829701d20b726f0c35106a6152c100804d00f50e4e30d8ced06a20d4c1c9854b0aa2080466a8de31bc2003c00d934f18d30b140c1811487270ed48af85830cbe365c0288393081e366a418c007007e0da40ed87610e42186c676835106a64d7c418805d26e20804289851d0a3e4e0c63485e51a6b0d242e24c698b02160c32f83a71b2d20c69af803f03b61d843908ced18f20e9c2c18c6b0bce31f21b4c03f06ce07241a7835106a6080c11181f903f64c7c69a935f00321474636825b0bfe31a40ef875f0e3e1d742d383688b0b4814083883103b2041c67692051b7e15443b087210b0a16042c1865f075e364c9b88c748b0b1d84390810719da48146df85510c360d441a985e5270216141d78c7500ba4dc410085130a3a147c2e2834927070b2c9bc82c4a7031d9c397810719da36fc32f85771b264dc463a803127214dd66768dbf0aa207642e287610bca1c842c0411d820e4814676835106a604749ba8dbf1bae0ebc2a28c7500ba4dc46b082011b26147c31c86c726ff0d546d4537599da0d441a983a7076a37ac63c854500ba4dc46b282011b2e147c9ba86389a7300fc69c48318406088c98f8c74905f041c67692051b7e15441a8835303b21d9c3b0872f0e42160c2f285c50a3a0804026805d18ea00c403d411d820e4814003882f023a20c49bec76903b120be1a882030442088c98f830918e104760839205000e33b408e8dbf0aa2160c9be8c75006220ba9bec107240a375c2f287c10d8e36a49b88d6119d30d546c9482f820e481400381d90ece1cbc67693911b7d1f062a286390a4a17121c7cd931b5248141aa8d60823b041c902800719da00fc0ed87670eca1efc3d3837b023a37ac6ed8d490f82335415c82c1071e360c6d68de3061a131426183388f83151422784551bc2378c305937e823b041c9028007007e076c3b387bf06f61d7c38f836703920d441a9855126d6160c2f287c10202113c22a882f05da4dc408e804d00a208046458c830a26147436285c4823b1c0c1c983950b96103c31e92d510a220143f28463033204741fa83c5001920be2f2810706a20d4c9c185130a3a17141a482cb05861b149a78e0a8f8317940839205000e00fc0ed87670e5e1d7c38f835106a64e443e08c5f19d201749b8854519920804666851d0b8a1b1c1aa8cce8f831f049b882bf19151f062f2835106a61f0402e82010a26147428f85c506924de4162838f105e179c1f28d70905f0d441a9805d0402147c9bc82c5071e1474676882f1b4235c41aa8db6a6f30d3c1a88d2181e20ab2417c6f503620f7c1f5882f080e44a46f7482f99564d4c13247c199160e3c64183df04820da2398d0ef0269001e6768cfd1a2a34041d38d21000e1f043e5871f0e621ee49c08cc1105e4e2468c482fa6f233b468083a704064ce432f8cf926e2318c01993908f8333f46908d15000e33b468083a70aa220bc660803d27021f0439e8731271e344422a93790406160c9be8d19271633e49b88c632723014403d537d8bca3444660834f06a20d4c2a293910402147428f85c50d8e33ec0b2937d02194e46101804d00ba01ec631538f99fa348468a800719da34041d3855106a20d4c9c78d190a8a1b1431c851f0a4a07ec2e282030bca160a9c7c82f198233f46908d15000e33b468083a70aa211649c5938f19f120be67e8d211a2a001c6768d01105e34449c88cf9071e346432f9339040608ac98f8c62a72333b46808cfd1a2a0e9c2a8938fa6e2318c0288395271b117c23e482f99da34041d3882f27123464229837b0f7a20cc9c58cf905620aec67a8cfb0bfe1a9c313538b86a2197c99c82ef16f14e2615f82c1270b33e463dccfb06aa33c2417cced1a020e9c9c241cf85823462003cced1a0234541d3882b105e1c7c3df93811982073c6888c7b1a32114c1bd8039000e0f7c64983ef1a0a4e1e2d6912898f733b4680835106a643240e88545270a0dec22383df07d634346828c930c1603cc2d6809b008e14bc015804d18f54e166768d0106a20d4c00080390066324c631805d040231ec1ef8d04839f33b46808d15074e20bc3df9381198220ac0e78d19071f15149c241cf8e3e33b468083a70aa20d9c37681ab06a20d4c0e7885b06f6318c0008039000e01749b883951926080467c845f0a3e31ec32f91771a0a12841e08c12839f1c7c1b3844d1a1a4d3c67a81cf0bfe1d746768d0106a20d4c9c382010a3e45dc8bf845f09160e3c1e18d04a70f1684026801907260fbc1e183d51a094e161a88353057e1b1431c851f270707ec100805d04814e0601e837b089e116422a8d0d1a324da4688537f8d8a))) (q (q (ReplayFast.packedGroup 6 0x17dc28f80f105724d3c0d88107197232c465e844d0c4a196441c8043047b458408a4107856a0ac49bc85250bee03c415c934f05260754023823d088e31f466f81070c4e27d46a186a7150235424fac00706a20d4c6768d911abe09a417982fb13e933b62fb86270cb200fc29585170a3e001c0e588130d4e1d7c3ba8ced04d20d543c38da31b32166c04d90ca99db011c5408d70820f041c6dd83551aed337e1a7835326c131f69a782b901e2111c9bc85250bee1bb40d5862518fa127470c912507be37ea63ec0471501111e0238447008e33b211ec04705624de42fb80f105724d3c11e8c7d19be33b622684531502382a66fcc7d008e111e70984471502386263ec03f18fa076c3b387bf06f618946458cdb8766381a63ec007040e0824638423d8cb20ac49bc85170a3e20e411e4c6b846e215211ec00703c20d446d1823d20d920e600381e10b0708dc2cd43c7a69e001c1058c7d007e0f1c15c937901e217dc292851705620ad40ee87650ec220cc3908c6b008e001c2a986ed0dce20e42c185e5022a06048704cd5889a1892635ccb1197a31ac64f4839876215ac37386f10d06001c0f08239107131ae2268c5d8cbe189241cc35110aa366a1e3cc7d007e001c10583c703ba1d843908839000e154c2c18cdb0bce332241cc3b119b50f1e63e803f06ce001c2a9820b269e072c0ee875f0ece1d9439d87bf1066317422c885b06f60ec46ff87f101ce17f4880810b0eba10bc21886250c4e06dc08d83c70d0e12cc41c865f23de04da62ec03f000e082c0ee87670f7e0d9c2b5934f03c20d3c1a88c6b196232f4227860d10b60ab462e801300360acc11c808698d700fc003820b03ba1d9c3df8c6b18ea4d3c6a7844f06f60ec46a54c6b807e001c10581dd269e31ac3b08721000e154c66a85831bfe179c6b64cd5876237fa635c7670f7e0d9c00385530ad60d3c1a880e7089e216c1bd83b119aa0ab470382b70566006c009800703c208e40438c7118e60d546354cd58bee18341b3800703961d7c3f8875d0862169c2418c971bf531f6003820b03b2328c3b1878518ea351463e8d61000e082c641c269052131f66b085e71b8d31e61348d6098eb0d3c1a985af26c1318e28f820098a7179c2c146df8c1645ca2c2c54121b1041e6d382b91af5003e1a783530b91001e083835106a64814003916704660da400786df18a6161401f803318c516162c28cf11a320b041aa8cfa8b0b14f41a883530aba08040269167040608cc67681db0ece1cbc2c28d6518d635dc1d4807d0cf231b617882fb16d9161629e835106a6459c10181db0ece1cbc1a8835322ce08cc2c28c8b05820d441a9916704660d54639458586a20d4c2ae8201009a459c1018ced18da16146f54c6d99da31b41d482c126e531b61a883530aba08040269167040601ea629c6df001e0da46b08dd705824dfa418c52504b51b7e007836906a20d4c2ae8201009a459c101823319da1b7c6df8cfd18ea33440188131106201f4395876103ad20be33c85968e5b039c63e46df86a20d4c8b3823304621574100801b009a080c676872d0a7a00fc36f8c5f18a6335236fc03f0a7a076c3b3873b0e5e1efc417837b0dbe042c07280e718fa01e463646df82621b7a417c455089e31f4417813118f2320a63ec34f06a24d3c156860d1c2520be01f853d03b61d9c3978455105e113c03c8c7999021b2616182c70a821b249ad482f9bc6320c1d493768e5b0d441a99167046608c41018ced1a02318c6608d19075200cc098854126ee1cb439c861d021611542278d111a1a19e49a7860b1a75187607280e719ea4d3c686400f86d20d441a9855d040201348b38203046208cc676800f105e14e430e8d0118c633041d48033026211649bb913b06f5187629c861b007e076c3b387bf18f218740988cd507520dec2268cdf269e0b1a63cc539007e076c3b3872f0e7601e462f8459021603940738c6d269e320230ecc5f08b21872417ccfd18ea334429d80310262076c3b3872f00f1003e1b4835106a615741009167040608cc417800f19f920c61d68dc6801f358400d800f106204540bf937e906314ec63a803103b61d9c399801b001e328c41880ab02b20452418c08b011a35149a98dc2905f0d441a9855d040201348b38203046633b429c882f1062114c6888c831bc600fc629c3a9222120c629c861d0f320ea41d98ddc8c3b14e46318c79007e076c3b387bf0c3a0dea417c35106a61574100801b001e459c1198a8122651e66019837b227601ea36fcc790c3b0e9463e45c984ca16bc12d4585875201ea1b4c35106a6459c1188d9306a20d4c8b38231046631c467c803f040633b46cb83a90aba0804026853d2221001e902800701d303a429b853519f903a66e9853d1a29001e902810719da001c0748dd31bce00fc1b49371190e01441d49111190e086c6ba43699b4633b46f386e70de20da4643805107524c1467285850d060b046dc83551ae916166d18351048221521b4cda306a20d4c02e8d750402144c28e82dd0b8a0d241aa8db885bb1bd437385f4823b11cc23f40e9820e48140038ced0dce0d44378835301d2196416e86830a8a18cc1b4811d1b7e20bc9ba83af0a3a31d402e8200823b0da4676835106a600fc0ed936b0ec21c842c2806d023a152c12081fa8b0b33b41a8835326be) (ReplayFast.packedGroup 6 0x3344003834f034a06ac1a98c750d8a35146e78189061a059463c8a68812300fc29e82c30592077c3b3873b0122332c05d815f089e11546c481e51b15057e6658007069e0d4c33d854502be1b1431c860b1b12356c0738269021a2ccc19a8b5282bf332c00381a503560d4c6c5818902ca29bc1348d5a817731d46a04091807e14f40ef875f01be1dd430d80bb01220e3c186815f0492091c287848780160a6a0afc6c9000d024601f853d03be1d943d3875f01be1dd400380e508aa121c18682950536143c2fb8249049a09a413880910a8a19ec31c82ed0d420ce4082815f0e5a1b1462b448798ea11542278d4f1aa20796305815d8cf64d9a05dc53d007e1cf40ef80e506ce1d7c3b3873b021a057c0ae81650662037c176800703960d3c1a8835316ba2ccc14d82d505ae07940f183370c0a180c38e8ae5174202ec1838b9f0e0e198482c885117361f4c0ce848718ae132c5cc473d800e0d3c1a98c75198e0c3459986c984d2332230ec7070cc20d8c284c7b510a5073e0478cfd1926073c30e8cf50d9233042848cf9057e346439e8539008e33ec376834f0dce0c343bc80e10f1604540c086cd17411e2e1a786a71a22060419b8a868ef30c342ff829b0f1e1e2c06f87f90ef220fc3d2473d808e1cf23d2c6270d4e34448aa8d05192e120c24584311a191b2667d8cf919ea06940d5810105921b240ac81890cf61e9435088388eb71e443ad4839807a039463a854519de18e418685f70c160a6c686878f089e43e23d2c0e518ea15143628cef0c720c342fb83390536037c3d246c98c3633ec67c86c90cf61424003834f06a20d4c186883914d229e4546826905ae1c1c33088530f6a274c0de836290730c341a78353020a057c0ae89f7188a001c1a7835104d209c4501872d800e0d3c16a819d0f66285c38383628d9333ec003834f06a631d4677830d19e209a4599461d84c6324a0e7cc930c3a31ec3648d0d089e11340e78cc08d9331ec67a8007059e0bb40f0835106a620e466084551a221b2468a825d0e5920e6023817f0f3303cc08a473d889a114c6868d1101e62a02396c21519de33c411c82691589187667a8007059e324c63a8cef0c3a0c341318cfa8c3b0d3c1a88b5c8b43156c9ae451183ce143414c43c785da098c161408f811e0f1c68c82b3056e4e121e3c08f19260f1c284cc7519dd0f1e047934f1a1a17f41e38c9319fa113430e937919820d3c1a882ad01c2006c2848627007a144464b848308621fec39e810d04c60cdc67d45119a0a0f646844509889a17f41b38007039620fc41987750fe210bc218845f090614448928d050a121e1a288c0070396168428e851107421554680461da69e343422685fd0a4a337c677861d0f32189c41f87f10862120c8928d050126169c3964799a69e3434226852519be33bc003834f06a633c4131826919f60ccc599461d8c3a330415882b527091cb63ba8cdf19de001c125850984d233c2223c76b03d10f1e04783c70a7233f21e3c08f269e0d3c1a88cfd1a32183415682b901c23434660844f007a14d429885070a12001c0e5834f06a21834156801b056e33ec68a8c9318ea33bc1e387350fe210bc218845f0906325c68280930e3a015c9998d00878f04340b28c7d1a21023e9a78007011e141c29880e90a7a14ec6e58dd705660ae43068d9319a2081c39693110ebe1fc41e3844b18fa373a1e3c42f08be19e423e41af868e0b2a083c20903b5023e083808f035e323c3cc82b7199e0d54664438f98ea331a0d7c08f071e041c1e3934f0b0620e40d7844f08aa383c7098e0b0a82183463e41af800e00fc10381db0ece1cbc22387630f0a1efc0d7837a8e5b038439641af800e081c62f81af000e14943068cdf1c0e35dc6ab8419190506be02082ed000e07841a78351055a006c0438239108e19e41a78351055a00a49a781d5035e1bc42a08c6b0ab63206239847c98d714bc2dd859698bf0bb400381e106a2321c645867918d5211e13193829073186c3ccc2ed268d160e0d881a501b5023e1c78107078e20e401f934f108e317c2c1879908b2076c3b387bf06f6023c64083b31bfd023e0ed875f0fe2039c04785fd09c610ba3ccc2b3269e001c7098c8b089e013c66d87988b0700fc00381e11b4631346cf8c71089e023c02787991b4e0ea42a08d970cf2156c2c14c5f908e00fc9a78c5f1b4631346cf80e7089e023c6d385410c1a0adc0ed8d910ece1cec08681651b4231f636286790c71317e01f934f0566312462c8e0f1c3a023e04781da908f3394666884718be312611a835113eb1a0418448478362069403680dc9073001c1028cc9000e081441c8d770566357241cc007040a00fc9a781df1ada3124047438f820e328c1c78cd0811f17f422880e706da001c0e5875f0ece1d943f8873b106610bc218910102161894313863d02361a1c25a8141036e1bec33290f310a2013c3e9819d0e3a023c2444447809e04c403c438f871e31d46a2438f800e3584102803b269e372c0ed876510661d9c39d875f0fe21dd407381cb0dea06c413487871b860e3c22885fd108e44043128627085e10c40a0863d0236120c34384b50912202c401913708ca0e1c203438f9ac2375c15b82b319d236a2083c3c705620ad41c782b1000e00fc08388450ed2076c10282071ab9041e15893790a2e)) (q (ReplayFast.packedGroup 6 0x4484851525f8e1a47a48515259823235f291ecd830186178a91bc63f0cc9485e1588184a3f7017c7fd51f982920ca240dc81b106e17a28f7c6810b39477613e85e2a3b3070c0c24d0d80be0e7a62fc0e51a1905b6302816c90a3317c42851ada62a4a828d5c5db261145ee0df9272a28306fc8a050ed8a5643b262ec53318b90a5e04782968adf00fc2b7478f806e1e3a8a7c4a725b1349e01d8d26a27714d49b5513983764be289bc6ff257544d638592169b8f155c6e3489583762252891c03b03b5341629a8d04a1f702f493750f9828648da879c41323b137ae1198dea9b3304946cc46158c9e1852870c335260543060e292c4a17706e492f50a58376496242dc36710b5207e0e4881ea1471c34860506d818a44e27c8c1d103a63b8e7dc82691f393a6e0cf81a901b539d62a885531f2139ce73989590662234a739c333066e22d2735c3ab07623d1a445c8870816222a709d2e90432089c7184e0f89160f5a6fdc05f22d937ae2a086792315379e2ab85590ded378e31f82da9bc3093c5464ddd829612726edc5210a32165a6e7c0670739372e00d8123262d371e2d4853f0a5d36fe2af839e9b6f018c0d94d9983e60ba26cbc22504564bb26c8cdb71b2236641d78d969b2336dc6c88e6d075639ba6dbcdbf1b3236dc6cb4dbf9b2239aa6dbcd99076e41ca6cbcd97211136661d98d989b5f0e9c1d88f529b5b36b41d383a5217536b685283b12145369e2a981e89b330ed41d490a09b2f0edc1d690789b23364473e83a71ce536461d883a51ce93626003820b040e368a14bc2971945360e27680c5036535f60de81349af7118c8d592b0912b12a427a4893912622542974c2b89be138c6154d578bea08ec2e982009aa317642974d4f8a02067c0d1849f0dd61dc26a5c70d2245352630686389a87028424983d689d313a49564d41838e036a69dc1bb02d534660dc92609a23467414788210f6a4472686c5ff0531342638281bf226a4bda682c3a72359340601d90fb03b533d6400884899df093c97f47c98f921d9a676c57d0c491de622886248ae72c6c2088afe8ae314dc10e877918a515be281850d0ade3b8c1bd8571247915be281850d0ade15cc9a04cdf8442076a66dc03f26c51e1e0e682690f0d314e29b821d18a5333e2fe862490db013c4364ccd806e0f22665c0eb053533262a9804f042e07a2663c605059e0a62660c36d089a216a65ec1c10e1a453c1b14cb58e7e04da658d2af07e932ae021822f194f01740434ca1869a062a64fc22103b9327627384eb08f132662ff8626991f13ac2768c56991730741468b52990f106c5184c83909a199263ec0bd24d131ee41e85e898f347743d84c6ba4961ab262fc60b22f5315e02f839c98931bfc3594b9988ca0ebc3324a8d8d3a05541954a81a4c63a6a53cc1d10471285e03491fa94070cfc8ba49d3a5c64b845474851a5a645ca423c19f23f120e602b81e88f87043421887358fe21cd23d3c69109311e96329852e8f1f058487d81de8f1716b41ea45b78b6e0f5a3bcd26503b51dbe18384808edb1204396874f8e2a1bda39ec14b09411cb6240864b08f11b2611193448c07195c96d4345868a49da288c25502a20c920b6c0eb053605b40ef438f80760c34072824d0ef61dd43c6875f0536141c0ef433983d20a443c2876e852f0a5c64e42d7840a076a14bc2970582328214bc2bf007e14f40ef875f0eea037c14b8c990ed6001c64f82cf040e0b5c14c850d0bee18140f58cb100ae4cdc65342d783a6001c00480eb03d632c42a5855306ea182c65c85410b5e14ba14bc007061a0a5c16782bf193d0a5e14b82950a1e002c126424985361edc19a8626848b1c1c048c35f0a121982006c091001a01520e5c53b0bfe076c14c816d81be1d7a0b2c1650ebe076c283850305321db40f341658ed6037c288405584c6328a006c091039e098c647808f193a003412f8c98801b0394620853d007e0d9c19780070492003464f82bd197a17fc0b2820b1a4e076c3af87670eca037c39d8833021a189c0db84c902d9003600381cb069e0d441a982cf040e2d7459681db062609a41388245068e0d243b3800d14fa2dec02a81b924be1c943d5424981ca14f401f844f08aa11646588cb5197a182c12482bd193d092600382cf040e076c3af876b01be1f0c14c82950a1e14340f381eb048a013402b8ca708ce0e7421e83ef0906122c1b58caa83cb06e4940416d85320a6c167831302da49f48a541658a7a00fc00381cb103e17fc072875f0ece1d9406f873b10660a6414d87b70216189c31282cf05ae0c4c0db84c90df605b4332884d0e9d02ee29e803f03bd02460e7808f012236a405d8ca082bf34b441340bb999e00fc29e8d7d01ca02ec3af87670f7e05946398c751a861dd400381cb058631246dc8d5f04d21e1c6d785ad02be0dec1d88db082cb31d46a18367000e072c027871d012636bc2d6815f06f60ecc6d8415f889e11546da8d2b1b6d02ee00381db040a357a048c1cf011e02446518c9d191e00fc29e80e503be1d7c3b3876501be1cec3d382c3059202ec14d85f70cf615149b38639196a1a840b2833881770394198810d089e115465881e5196902460e7808f012233446bf82c3059202ec63a85451a8a0c346b080e5000e0d3c1a9820504d24c44563875f060e037c9b286388177) (ReplayFast.packedGroup 6 0x1bd437586f30dca1bbca1b9103048212040e383011aad50de94993ff0b521bd4a1b8d8328b7071c24042d982320b62542c33315092d5e1468b56a8b30dcc9fb9457818a100a641c707190520e61348838a22300c4888545580ca50b2a29cbe105f6288aa28cd99053d513e2d9825aa7d315049f4544d838602dc06a544b8abe0e6a930c1a124c150d62899434a89308ec12083012859511e0348dbea837288417d8bdc96cb046c08c8b64a1db366487648b7925222dca0d8974a87b26242058972a46f2224205888c9f3f3e7c0de866312e223449fd899c8cc71c1c1af87af109a48dc331892f0c3e25027cfc1d3111e2294450887b0c3e3e7a9ffc1a127fd50de2f19437287950bea178bdaa88b2a64a21c28d14d551065e2828d167550fe2ab943d8ac208eaa1dcb41051a2f82a1cc53f27d150de37a86eb0de61b946f393e9286b14542f15433894213629fbc52127ed50b637a86eb0de61b94a1654318b620f52a17c28d1679025604b80950365018e031839ea85b45e4100542b886a11caa14d0b7074e427a949c19f2525509e14e8a03284b069c173521d8052009c90e9188a81f17442e985d50dd61bbc0d481ad0182503c196542380420452a10ce9b01b6036405f808507aa045407984a0a7d7071c2e985d50dde350474d80d9035a02fc68693eaa83f4f6416453eb88e60dd42ea86f50de61bbc8c490d51b964faa9fec1a127f92e6617d8b98a83b0beca0250cda19a4c4a82cc4a902824162411c78510451cc63988664a8371bec0db81050c3e500aa0cc11b25d9505e17682e4a3f30a948fc54158c5e1862a09c40b27f550463778d99220a04a4a07cdbf27b211caa06c06d026538ee71d821b1e4d0ee61c4811b245e1f843a187cf100604cc1dc844f08c11f8e20883890fc613e29c7c5570b311f8e3f1922e9b5b36b49c7540b81b249046c8540983a208da284c1b9066e452c28493e4a4a7102c92954078a3e14942f14b99823618f40de8707066e452c91987af100621345cc53ed89ca43e434593eca66706dc999835ea80b04140de8337098e452c999c7af0f661d0c3a89332a807046431f93b6a51b0a94946540185ce0b9409281fca7ff06b406e53fd835a036a9fdc10506f23c1a9fcc1c727c6011c04280d8a7ef149c2f151378d1244da9fac149067a4fce14e8328a7e307440ea82e4a30f461c3315333a66604d29f7d31b0d120cd442c86aca7db202441453eb827a06ca9f4c5570b2d443e018910f0d91116e30d845a9aa317746a853e7854a0ca29f2c6fb0c3e19829f1c6f50de64f864168114a7bf372c86553dd8292280a9cac57727294f6e0238114a36b1b94377830723694f660ea83750c2e14ba96ac2a105cd499e0208086a36b18b4341509b837e04148da91809a13046c68492d508a2499a333c1d303a246c2331c6670da2198a709ce13044a4ba2738ce7121360ed483853d38dfe4f4a9ebc3330d124f5630f86aca7a712f427853d186f23e241348fb08fbf43e43ef90faa79f12840d3847296732cf42068b38a79b06fc08c93b4a79702f4922c11f24891d4e3a9816aa7930de4205838920e54f1e08d9232a78b102c5f753c383c208e294ad2952625355e06e80c11aad497e17d925ea48b0e243229244a7830de48394e3d843a081471e53bfa08240bc1d39022a77b039c6804dad9b5a42541d5907aa7774eec7af82051f3946de90591b6a75f12f40df93aea77708741088f269e5308a4107821b1e5149a61839268a773133c8ff53b78e6219829dad1b509e54ece14e9104a7633ee41da8fb09f7704a41754f9f9f7609a47cf53afa52a3122231c11f08c546468c884f6a75b0ab416353ab874a3d3a40dc41d10354ea6280819f0939491692283f6a74f12ac1e0907ea74b108c23153a39b5e3d7a9d0c1c31b05442e8858136a73f130419b9120a73b0c04165539b8782429a9ccc5e90f52474a9cbc415103706fc40d539585e648da9c9c1ed27230c0411c4fb59f6a0e9c7d8538f9b5a422a6d7cdaf1e954e2e14e8a02a7130a749c28a02a7034e04114821d1c5d4e160d382eaa70704646f153819ebe086c73e51df8e1a477c851537f8e1213e29bcc70909e14dd6265849ea6e738bc7a583b51ebd4dc62089262a6d71544699481b8e12206c27c52a5a54a04d29b2c70d24854d8e07c81b2a6bf03149af53618e121074921535f812e026c6c192bb08054d6e2aa8396a69f00c436483af00a2443a877c13721de19829a3c12905d14d1601f81da888f111c3af47a98f5220ea41cc55510714d060dc818d866e452a0b8c141254e4af20b7c16f031a05c2999c19302d54c7e1cf80cb05014c6696c80690bc236fa98bcb6b05e2288a988c14d21954c2608c9232a607089c97cc20d1e514bb63839232a5c727bc1788adca5c304541634e23844a08347115233837a48ca96fc05b08e54b6e0aa832ca5b301a40fe52c59c46084471845738ae62bd2937c707037a49ba7a9ce2f1ea63d2a95dc06708de0e82956c63f023244f2950c05d00b60baa940c705037e13e293bc119248507a63bb81e8a4e71e5497d525ba4b61f827a9c3a91ea51f361c491d308ca20043e6526fa5be4c641af52698dca1bbc31a85930d05492692484f899070d7c64187aea4bf06f492f5267a36a13e2932c38908c9498e0e0925ea4c306b406a5121a33a)))) (q (q (q (ReplayFast.packedGroup 6 0x22e2716d2871c8638dc1058e2d07b238a271bce3907b238da10bce69042e088c7934e699ebe08247ce4e439cde0f6473c4e419cd238fc72183b11c8139a69d883b71f653996a448e691cca0ec47335489a9120edc1da9050a913415c1d99068a6df07549b7548780a2013c7b754858c2e48e2a3cc3a91fdd50ae23c942b09a93fc6a4294791fd60e947f854859fca3fbc1d3900098f343143858c7923d92a9e20c840b154d520e09f81e4a903069c23c84d5091e11caa3fd3bf07620eac80f547d820a06dca01c2f5280551de969843ea82b106c5f053f9a18a2f6a451c1bd037227523fad47111450d2e37586ef282904761a5920d27f20d2c061834904ca09f408e83010fea036aa1cc70b06c504761a593f906920994128824f0cce177c2eb80d90106021487f80290a560ab408e8235287218cc162411d86964fe41a482650cce177c12885e101860364042808321fe0dd468686ef28ee35049fe811ca8e30beca3854478c660b2a03ac075026d17b638585eca7f30d2ca2393f904c246c4119947709014fe6a2380d30696030c372850127f21b2c3628261059608bc8d854478696178433385df0dde45149ff9235015e09848d881ef288e43fc1ba947b88e611e2883cb6b082a2d821a5c5c106953fe67f583d91ff13bae8838eeaa8f30eac1d88fe0a87f06f409951e997020bc45255175a3d244721a5c5a9287e0d2c8b080b7017e0364132917504b550fea1f83070c660d2491a946985960b14a24c0f1022950fea1c943f0902020c91a8349038e51a413293fd22ea4652a1fd44904764a4ca1f81f328b646a296bc11925ad51de37286ef060e413a7d9c3b31f6513ce39484f290ff0bec179887ea8eb07048f5c70d23d551ce37286ef209f18cc34145eb8e1617ac41e91e6975b055c0d94ac195820f941ed904e958341841ec905493b707040de81b913b52a265608333066e2a22560cbad06622b02a35c689027e1d4a92bc0a704c91d4e3a986aea1ff0d2437586ef00564f3c31782a7059203cc30c4b79a14a43fc92b493f8aaa51aa451c93f114528f651e82f116f146be8d782caa8df50d49f5545587c240daa12c51705594ae630f84b9257147d6380833321f247d4989542189921abaa08c8590d5d503e0e9826483d7015c0f54171899205c28f8c4c723e143368669256a47f18fc17a8c830ad6046417a923ea51b1bac372862f0d9a4a3426a4c15899212cc2628c14a4df157c1ff839aa47f49bc91f92eca7d716a42e253df86760caa9e8c1c109f14f3e2d493ad8b8614ba9b7d249005546a637a86f328aa46a4100535b89de120291cc0fd0885398e73183a9205546be19d93aca1431bac377833b1f3f0a74a1283289f230d1c1624ee380ae4d6a6e5c19f0a01355e2f89438999713642804ca18ea205ba45bc3371905222e15086188cc717fc665438b871632846ab80b7010a198c23e84810b7e4faa331c1d3068e09921c6c347022206121c5cca10baa17442e985bf071a0e2c65084811aae020ca16847d010a0dfc2ea866303a621ec443888f11164f42331d30d010a0dfc2df81c7010617546df85d127d602bc8948ee31b96223491b8889112e48e4448438b994216fc2ea85d10ba60e2c1c6d41108f90e2e1c582fb08fa0e2c6ab80831942120404285bf0baa36fc1c685c1038e4c342e885d509b222dc77193ea8cb74e8c29d81d8871b3284240847d0716355c986808506fe16fc0e380830baa36fc2e8865b0b8213647718d4127d602fc0e9878b04ca06f4197838d0cc5196e650848108fa0e2c6ab8083285a4c34042837f0b7e071c2ea8dbf0ba201b437a86eb0de6171c37785c1220613647718d4127d650840e9852d04ca503c31c8707037a0cbc6d68f9f25da516432d819b02321eac4a0931b12493b8e37a86f301a244a4756846b235d3ab637586ef279d372e2ea86ef27be46221c6c3ab076241c41ee8eac8717328424085bf0baa355c04280830dde11f41c5897312e20e321c5c47d194212042df85d51aae021404186ef071651bc49f838da7d646246e59226871732842ea838b0b82102ca39438b9942120423e8d57010650b4042837f0b7e17546df85e504061bd437586f30dde170488193a328e64dbc8508f9d07160e3419c86eb0dea1bcc37791031dc63e449f5536f9cea14dc9b7547397de3024a028aa8a8230c04a08547185e6220249fc2f1127d51be178893ca7ef03148b05115a8ce1202650c5a91aae12040e39115016e519c9fb943528ba051c2e284d1194151ae02b8338a22b12046ab8083010a51a4a3394350b5234d42d48083010a51a4a3385e327ee071c9fe9114a8d3071c37280d104c651aca3485010d8a07549f182c8a22b021404186eb04ca465488a946f065151a60e386f50de61b94068826328d650dc28092270d8a51a28bac34904ca50dc74d946f22e94a5626092948a230cec14e85109dc7098477152178292485c194546f83aa095415190caa8db15142e2546b8b521bd437980d301a2098c2e294370a3615149139469905a4924164544f8c5e0a8416252498dea1bcc07a9362a32b1bd4379944f24924652988c1512621519e0e39465818a036aa31c70b06bd5186173822f05d5492604f944e877749241dd545f83aa03e4865545d8a4614a42f148b7916e257aa2cc70706bd50de1b894589aaf) (ReplayFast.packedGroup 6 0x2d8e37586e50d9a13440e3811d00d607f417685c71d363c6ca338a03293e0ac42208ed916c62cec0f1945c9e13047403581fd0dde0c249c48f1a9673047403586eb06922f7496681570b522ce40e1921704b60992775c41916352ce60358481060619642e1811d06924a445ee81fd259a43fc0ab85a905da01b435089db258a50dc77582651d36096c501928d05264f3c6a8855f167236b47a193bb27465264a4b865b0a760b6e08c8765026e20cc39f86210f2617e416d4eeb80d601b437586e50d9a128c7f392c5023a4b3487f943704ca16a412d8ff1251a157c9e74ed79dd60ec476b8f08a00f106460b4fe793b632f45108a9716d22f0c5ed8105023250e48ea943e97bb030c0ab8d4117b93b7e7b08edf18f13e1602193e29ec30e941d8905c97bb01ac2ef85e11a1a1bac37283490d9a047496681570f1648343338e9b27fa170c2d486eb0dde50ac5ee8017279d3d0e20c8417081630021adc13723aa0d6a798c55f07f234320fec05d03f93af61ef8ebc9dcf12cc25f8c0e954f2a9c9bc472988361ca2769cee702c23b4a78ecb33066229ba78dd3fd232a0992743ce8907b23a1a784d0bf089e3c72777d14d03f93b5e22684591dae082c78d4eeb9dc23d34769820b211e425276dced71ec23b6a76bc44d08b23b5a76fcf851e86082c82b4ed39da63b7c1058f089dcf3a34742820b1d693b667f38eeb200d2eb6a518fde96070fa41f58fe48de71bcc77784531dcd1bce22b84551fd9055e03582ed00da047437a86f30dca171c37780a700820344069808721fe006400d913f00ba017c09d94810a024804265837f27c6128c36586c5192e39a40ab82c9175a09849c482a5052648e423a91b11e620a2c6d68b031daa3b8410282111db13b56144828f169d2c0ea4c949714ba06dc08c81370e7e1d043c9874d25624a14581428ba90e4eec1458ee1040a3b52145cbc505162cea798cff1293e3cc47fccf332002082c7b94f319ff251741058f3107b23cbaa2ed45d1ed9528e796820b1ed5527e57a8a57221e527aa40c06b023a0104043805f01a61bd4379913f0dd61b943779321069202dca4086cca9430a245a34b39a90e4eec1448b3894bb297452c840b14ad297652e8a5714a229649e58a52a93f06e441e5379951e103c54c4e51838e450a5c1c2ef05f22e0a394c7090e524de20fdc56103f52d56144828f16a913ce38484f29c7b38f4728549d95ee0bcc56a549b95ee0bec4f2549993de0a344f05497958a0a3456e483d907a50e2a4ac29d2319524e301847aa3bb15848ee549186f215dc1e09080a91f0414999548d837e4ed206bc0c301ad522e41e91e6a9132b6c1798b1ca90701dc09b541f8afa15ec60d483d907a17b2962c015283d05b6186816c80d701ac06c4f2988a6449a71ecf291c7a4b12a3ccacb051a2c2291dc0bb0a7a00fc91d4f638a723d8a77fcef11dfe113477c4e33843e38caa2ec3d91ee1502e16582df05914c66226912683fb15840fe52878aa6082c6994f399e7214ec29e8feca0934a1c22c844f20914a1e815845120493d862278f60a2a7011c3cc4e51a2a639449438e24a2a74c648a98f1ea633088c1048f74a5e739441108e249fcf401c22884591fcd4a1e111820b1c653d6e2fe86269db3423c76c4ed59daa3d367a68ed308a23d4276ac3d91daa11647ad4e4b9c963f949438e489c974bcc94383a51c954bcea3c8e4ca50f0eb41d98fe080d71704035524995da1034579406b823a43fc1a4806aa1ff155c71cc53f0b3138de573833114c52b3e58d828d159d21ae435828f05122472435c8f5051a235a10bc2171c9a40041da8fe4842f085c1d883b71c91085e72883b31fd501ae9ff929310d616a408e86eb0dca49042e18261016a02bc05b92ff042e068c87f878b2492502c71b8e390b521bd437586f30dca1b149798bdd283e00ac8bc806aa493157c98c9248a1ff04744359241016a02bc05b826125264bfc10b81a327fe1bac37285e1286e4a1c2018e390bba17842e185a90d8a34aca0f8d5121fe0d2c15081fb00d5507e01381d5022a0b22943c5dd0b8616a437586e507f22f7471cd3210d992f7636284d525e6128408a941e842f4ffc94985a9023a1bd437586f30dca171c06e8d830182030c3c58dbf286e51742f1940b005645e497986cd0c6638e410b93f9250e443c4e9833117b938e6a178e39290d4bce36284d5094203cc07e82c8a4df4ffc94980dd1b06018a435c6e5038e21ac36285009c5b38b47288e4b074e3922716d2f3075e0ed47f0486ba482071c2d4811d0dea1bac37986e50d9a132c64b948308ea4a4c9ff914501ba49bc6c185e3281645e443594871e5238b2a43cac9051a2bd2435cc972482085c7fc910f1c5a21ac11183d91e61443e57a840f15d9085e7268f332002085ca43910ea49346c42f14bad8dea1bcc9f182c905964924184829d05c22eb2a41c6eb0dca1b3426581c70dea1bbc94993ff228a03746c19437280e51740608dbf244e3204079923905914ec61989482a50f43145c74fb39f3a25a420d896c9f3b105c20c89bc9cdf0c241578fba9cd317648929456842f085c9434c79883231e2721d0231cba0ed48204c7995fe27bc584941314c52f7671c8bdd17b62a5c2bc8c789c7338b471c8217177310345dc4e399c5a106c10b4e37928a22244b589610976)) (q (ReplayFast.packedGroup 6 0x145c29883e51a2600fc70d8e0d07924cdc67184590ade15c46b943c9807e379463387cb0ed20f246b940ed87ce359c70a80690e6a14c464a9101089a386c6fe802d006600f43f987c518ce0f6428d85190a2a13746228c651986340c683805f013644a401580ed19d544066b38c950a2a343c69583d91a0d359e70a80690e6a0f9c1ec8531007e386c28b851509ca137c05d8d390ebe1d9c22c871f0fda319c880841f0bce359c6958d6ea20332cc64893371951385603487351c29387e2708bc09c2b14c470f803f1c360f9470a4e1b889a386a70fc53f1a2d38561f383d91c29386e1bd91a71bf9385628a853f1976385c6fc8d2b1c2137f627084e30bfa10aa39ac5150a2614fc39a83b307620e946448de91a1a4aec62c83e707ca0f6465d8e171bf2346c24991249bdb348c0ee47358a7e37541d58dc1076e31dc6de8ca50a264d5c2338dcd0bfa343402f92bb018a1cd46b18dd90ff61da46668cfe9bb31384271843301c2039c9688cd299db33b40ee47358bfa314428d851909c213742718159038606cc93d802d0086334c228842b0e6a44026dec0410a26343402f92bb18a2146c28c851509ba36f46e880d31a360254015814f07b644946e24dbd8082144c9ab84671b9a343402f92bb18a2146c28c851509c2137467580c501a6346c3b88d63012a17542f3802b01de053c66984511821346e0698d8299d744941fd849301a606ca40fc81f19a633ac8a48c7699d701040c0811517ba32fe10181d8991b026c0154c5b82f61e62034c06918b648146ec83b10a7e387a62dcc5b240a376262dc06918b613741d983b1074a0f9c1f283d9191a387c6f68cbf1c3637f42ad91fb07f24d5c2d68c9708da124437b91030d821712034c06919d6138427192051bb200f41f383e507b232fc70d8dfd0b5a34ac70a80e7089e10b439187bd1a360dea633c4e509c6319a6c7c221224535e68d38d589a3714f468d4d5989c2138c073842c80d301a48df8dd89a7b03cc015416d85f64eda034cd1b0a7a4f8464694ab00d237b40288d7904364442034cd1b27c23234a568d3d00d20dc40e8803f0a7a0f9c1f283d9197e386c6fe80470136325c015848b04c609840788e151b7a35640b68d8ea7c34f841f38cbea7c3010c62d84dd07ca0f6470d8dfd030216b489480c501a64f82a57c41f0fd71fac3b154ad8a7a21b4a55c3b70766387c9a18dd8a953181414c42d78a7a0b5a944c7690d9111969bf928908c9529e38484f6a3bf07048ef54a58c5618c46a854a386a2193437b52298b7648a2a4fc5d7247916de05185b6a90301a4a40549d8b22162c2975487818a1b9420350c3a1860802a40c567073d4ca629d9328a64b4c940ef460f8c26183c37b54738c9e1bdc30984729d9f3b1476783df1d6d51762ae81fea86f182430386f6a85730b41998ba4a38f02f48e353e3a396098478453cf8a7e165a8bac70b038210748ba46498c92191c29753bf865e0b2a9d6c5bd27594ee638c85f4a713046c31e870706c61ebc3a18803109a35f497b84510cc14e0e2ca824088771b6c2f740818876128203fc081000201fa784c0c31a813b5e76b8f090442085478f52d5a5aa2bba9bcc39b28964dd62b186f6a68f379c2cb5035a5be1672731ce63206948be50b82870bc2512a063d3150056031c02e82869f07081410c8f829e2f48bc78b52e59fca3ffc22a8ee8a5bf08dc2ae8596a5b3147c03146f38de63fa480484591dd93b5e7e88ed71e554b56585857716114ac67f49005089e3bb21c6c1a3035202dc8ec838d022604f2946c1e31ed54a160e09174a47b165438a85f4821f14f422780e7267504260878003021148e62ad85989a3f347c0eb483b8782172c37e84b10d0e17a441d87d30fca12240ca83f494a329441468a628aaf155c4174a5586662952917cf07074e3c2a90bcae30662295a8fcc0a326a24b940154ac386662b0a5aac27d03f92b3e5aa8acea3bb116491d5033a77e51fc81483a5206547561468ad08b6716cc8ee51538302454a8cac69126e943fe34b91f8a1c7194496a50bf85ea4e0a847c5cf245d417634893b89ff3195c9a34fe78ace4b6230ac1230c293b7e1b990e299631394658411d823a3b840ab94731dbd3dd602f92de9dbf01ac0ab86e51dbe120279bca0d10a93c6e37a8e9b247a036a784cf75040e3cda5b6d49d05f20bbc5b64a0d941a0ba402093fc9dbf4c2c90086cb0d8a3b7c162804328913b862f890fe9dbf1b2c36282ca9daf082c7b44ed387d60f947524c798cbe400a5eec0130036021a0abc5c102ad1dce1f283db1fc508b611687730f5d2d8e4d489b50846266a59fcaf508362bca59cd3bb1ff1007600a801d010d297602f8dbe8cb73ccc91d8fe485b70f647ea41578dca055c362930b26410a2ea43828f05122cfa0abc11d00d64b3487f81570b520bb403686a10dd61b942e383490d9a4a445ee81fd1672071c26884cb07ae2d8c7848659060611d474d8f1b28ce280c62b8293056211041458c791b5a4eec9d19499292e297432d853b036e0b6a75dced71dc12d8e2d4811d00d64b3459c86eb0dca0d2436684cb07ae071c9488bdd21fe055c784830308ea3f9c62b8ff116c531e663c8aa71dbe3b4c1d283b11d7605847874b638dd61b94366806b1fce134408e81fd05da171ca4f8b631ff13f9e2ee935728ad) (ReplayFast.packedGroup 6 0xce1e8837309ca138c26f83fd0916124439387a517ea2f341fc80330e9e267620c8c288e9f138c26f89a501da137423f86490e9d00ce00580ed00d21b9c5f4837d26ae00ca3d2c4930922122c1e8800b01da01a426e84fd09f60df43d283fb07f22fa495d9357036600ce628899d006630fa5f4c4dd0ab6158c62c86f68f4b13741cd93790ab63162393c51d07960e6a1fec3d10b5a138c27084e517e60fec26f8c21224a35021e8c373001603b427084dd09be16b41fe87a517d20f441eb80110046027486c8dd518a21fac62984070e4e13f45e984191862070c88186b909ad314e27084dd09be1b9437585d5268e11d4622cbd3188310646184be987fa16b44b448438ab6101a3d2c3fd0b5a210c3d2896981420f5a4b1c6dd0322066c36990f0911f1bbc1fc847290870ff427e81c309a91e961fe85ad07a21e94233884303621bd420348438f4a11ac2d684dd0366027470747a587fa16b403484e109ba44941e88969089a0f9c5e08c41074a32a4393c46f07f606ca238c4e509c22fa21fec5ad001601a426e848b0922124c3938539111e0f3442184fd09f611d4266847118b238444b1800b1c2231641b980ed09ba005462290d503660fec1fe847328e61e92622c0690a72002c01680431c3620e61d98c8888e30dcc076806909ba11c400a87eb107200b4021899d268e175437b499d8a72315461f83b31c3520e600a87eb21aa045423980f10ab620e2238c37701da13741f3800d268e175437b84711b05258e673803d1c360f9c1d283b3197637a4644846f19d5210e44783cd00d203b400585ad0e4e1244245896308b211346708e1118aa210c4b4c3e71965210e26e84df0302011c26d85c110d2210a4b1c06900161c9c1bb848b07ce25a44b18e111bfa1fec3b480bb1a2d25a626f834f188231d40478c4718962e6c131830d189d258e1b985ad092203b426f89930fd61374881892f982e10645e1488f80d203b400585ad0e4e1244245837309ca137426f83d52252008c1f38cbb188232cc3f5844d220617142658bea9073186429747359bce14ba393c491091616b41b9800b01da01a426e872706fa37546288dcd08a2334c39a84fb08ea13349a387f907aa175437b87eb002b005401381148ff30044a1147358e6a1fe439a80ed0016122c1be8c511baa12442d6837309ba137c1e688691072210a434cf9d12d1210e1b987eb21aa11cc2ad83f921ca165a41ccc5100163754076806909ba00540168cff0a76171436093471bce196499290f48ff3139426f90c518011cd624885ad001603b41be8dd50e6a314426e85d50ed91cd6628837309ca137426f89810fd6440a393c4910e4e1cd23f5c5590c9e14ba39ac00b01da139426e84df17d61204325837d1786375462884190cfa1bdc2ea8c168e4f124424585ad001603b403484dd09f611d41be8dd518a237349a38de71bfa166c3fd82030e4e31446ea837309ba1b4c8818d630c9e195c236852f230624bc6e0899d111e351c41c8868887b119c2458e0f0a4a10f2005d2050015107e6a88401080e026c066802a879316b4297407b81da0df2005c00b00f601a429983d90ff20f9c1f28843083e1fa422c853307b21fe404d841f0b5a0dcc1e48d2b1a1e1fac6b743c989c638346718d731a26011c07985e70e6a0f24642805f08ce258c01547e98fd234e468947e98b5a34ac69c8d0e883f14cc27284df089a386c6fe803f0fe633cc3f4841e90870f643fc85ad09ca137c65b8843196611346fe87f30fd2326c20fc5e7083d210e2458e0f0022008404e80a11882137470f843f08b211ac6488c5b03651fe63fc83e719591fe61f28533014e341c01f8e1b24761c8e22c87228fdb189c3e3c7f910851c8e6568df51be6454c66c436b89ca138404985a706d518962ea840480f7002c67f862518ee1b2467f8223006201a43af87670e3e1cbc6338dc10e4637342338a171a52013c03d47238ece1cbc3af87f109c2138c2fe8433001201ea312ccff001618946e68cc318891896034853309c2138c2fe862519a61fb46e08c670f961f1c3b487230866000c0758cdf1b020ac46ca46258bfa14cc27284df08a200ec6fe87fb0fe61fc43b487e9107e076c3128579083d1fb603485fd09c2138c629843301c21fb2629c4e509be1fcc3f48c528fdb010c02f8dfb04060dc400180eb1b020754015813d0fda37b46ec47ed815a070c06d400b81da01a427084e307620eac1db837d1b8231dc67f8cc31b9a17f43f6844908a237446698dfb0086333408a81590302329401b8c650ebe1d9c3f887330866002c0554ccd840617f429984e109c60384219937d0ff5330e628935d08ce147c62b843d22e6053c07b8479038e360a65fc5fd1bfa1fc441f8c5c8fdb37f43f8883f0ff61da42fe85330fda334c65f8dfa81db151c07647ef88ce38323f6c03b19d91cd627284df0fdd03b603480ed0e6a14fc6ea8cff0fda32946b184e509be179ca578ccc992b098c6d547eb89ca137c2f3821d0fd6107a3f6ccff0fda31dc29f8dd50e6a14c46b1821d03b21d7c38f8c671b7a37023f6c7350a7e375467f86c90ece1fb427284df18a7314c20f47eb8fd60762632cccd1ac515be22484570ade37323f7c41f25121fba629c5e71ac531166e0855118ce1c7c4158c531ac515be99b8cd281db01a470a80ed0e6a))) (q (q (ReplayFast.packedGroup 6 0x138426f800b17fa107c26f800b033e13842728bfd17a6175462040ed8802100c377807b835a11ca005c00b0066067c03d841f0baa0dd407684df07a2124c434862487a3067c99f807b80f6002c0cf803301da137c1e884ff06e2126c3b887d70352270434884a0893700cc375873d001601a40cf811d09b50f4627184df185a2f3434884a1035210643b885d5185101ee019800b083e067c005803300f60f44375873d26590f46019819f001611e4233945680f701a499f840108061bac94d40698932126c37592a880170f440cf8033001603b403484e509c6137c5fa89811306207c602861f1806192c03d8c310e46126424d8497034e156c239472380d203b400584e309be13940cf8bf507a2207c602861f180601ec6188a2f006610d427284df23e62e545db898313021c8c55291ff0d3252747a14723898e22da03dc4e509be067c2718bf500d20f4440f8c050c3e300c41f8435091a01ec3914753a3121db2391c4df033e13942718bf5176e192c4c1898107a200cc076806909ba3d0c39187150ea522de08288b6933b055491648b783221b4c421c33528d520fe26f819f09ca01a41e8881f180a187c6018bb713062604019800b01da136c1be8f430e7a1e942c58496903f067c1e8803301da01a482e8691103e12841be814f09be13945528a2f0e4604146e28cd307ba04540238ca4903f139426f819f01da0f4434884e317ea11a421a87eb89ca137c4c1898109ba2edc1be8f4306f21c443a9d18918a21bda1e8c19f09ca137c5f583d10ea6067c01980ed09be1fa64c98bc3132a1f5c2ea90068ea7067c353c4e109be303a312c4351aa10f4627184df033e00cc2728bf5179a0f4420fc0c50ee10f4627184df09ca2fd42ea899c833f00cc27284e3083e1fac1e8819f17ce2efc20c862518190f463f484e509c62f445fd84190c4a30ba0cfc6a70e2e1fac860841f0066002c076806909ca138c3a9819f0342068c27e849f09360f4437486eb08821a043b882e714562a845b782f128091d4e20f803309ca138c3a98a1d145610643128a448ea700cc20f86a70e2e1fac86085010ea61fbe27284e315262a8420c8625156d1d4e2518337020a1b640cb81910da61d4a3f5c41f00661faa3f4c7130fd11e966fc83d91ba91a9e20f803309ca138c3d287eb09961fbc3538be68fdf207c034861f0fdd207e27284e30d4e2fe23f7c4e509c61a9c5fd47eb89c2138c5e584e309c213945f984190c4a308a3d2c41f09c2138c3d28bcb08324c3461147a580661e949558d4e8f4b2fdc20fc41f01da0df43d247e98996372c8ca47a5806601a43d2872387ca11341f383d90e451e9601980691b8a0f741ed8ca50f4a37423ebc4010ee2119c1cc81a9092e12823d2c26119fe351c29d836b0fae207a27fcead0801107e23a800b083e13fa24bc6950d3214ba20fc41f08ea00cc00586dd09ca06444b184cb099a125c3f48a2917e21e9454f47e9806611d420f800b12c6132c353c6a708091e9617d88b68d4f03b42b7c5d527d5125e5f784190c4a306a20fc00b08ea13fc076837d001603b427284190f4a1a9c63243858baa1dc2019c00b01da00cc2b7841f08ea0e1424b87e909ff13fc5e347e989ca106435387a5a61a2fb2353d30b0dca1c642cb80c5108513fe2728bb10f4a286a24bc0330ade107c23a838501da0df41b9800b00d2139427084dd17d213fc24b861f0e62287c50c8a27110e0f2c38986910fd614046ab81a50ded13fe034803301da15bc1be838506f2374422483e91b9a1fa423385ad04c63b7c0629128892f0df423a84e509c22f5c5dd83cb092e140438c87130b89125e2728475177613845eb83cb12e213740d284ff038a125c54d86a718b5107e019800b083e385c629841f001603b464280330016107c1f48e168d4f11342298e0c883f15bc0198069083e0f941f487e9013646f43c586a708ce098c0628ede8d4f37342248dfd0fe220fc67f8c950a7611243538f5a8fd34814652441f81da0df401980691ba20f9c65b8c7500d214e4019856f01da38343f7841f1bca011c1d28ce308b21fa263ac44d1bfa1fec3b48d13007e204a20fc5ad2252325c1b984df08ce10dc21a92c3083e09840e889171aa634dc1348d72870b002c0768e1707ca0fa46ea83851975319670b8c5387ca37522b7cc7509be138c6058c5309c230841e589a500660dcc00580ed00d2137423b8bcd09260df41e8864906f20fe46e88c510cfa31942b74c85a38232ea63ac0330e69319634a86f68e6b1cd423e4c5b898a3742629c03317ef13942718bb309c6137c2728bf508324c345fb4c3f89c6137c2728bf50e6b1c5c985473185f61cc224bc373092e10d439a4c3189ca137c1e88bea97d3116422b8dd08e631b740c8819b0da61cc24b1c4e108e2304c51b87a585f6258c036921087fb37a41d28dd485fb01dc17e43d19c2e114c22b8dd50702339a17ec2fd12c500ce1e884e509c2138c019849307fa2fcc5e5841920da308a249c4e509c6137c5fa8bcd083241b461443fd8926122c01983d101da01a427284dd09c613f4265837d07fa1e945f38bb317f610641bc861f17ee31446e08dcd17f20eb4228859518ee334c89f916c8f4b00cc07684cb07961c9c2ea85c48e9f2efc20c8c0c8e4f031420343fd801601a42718e111bd2375422683a5177d) (ReplayFast.packedGroup 6 0x1b4c0cd8191032e139436c86dd0c3601a42518493098e2ec49e2833705f6155a249cbf102da30220a9c15309350f260208c8c8123002c04886790901024603484930792137c2728bb70696343428f8beb09c62fd4236809109c22ff400584ff0c721a443f544ff892601a41e484df09ca2edca4084e317ea002c33d8ff90f1228bc1788b708927137c03484e5145e120426f806909ca2edc2498aa50122002c33c8beb07fa041499790d90096335c1d68c6089270f2427284df00d213845fe8beb0122260c4c084dd218a2edc600837918a2124c29286990ea5124e05b8069194a0f746e29161013b02741ea43c99a3a002a1b5d2a70d59024600585410a92144c03484e509be2edc1fe8d0d069501a600580690cea02441b5871126a90dae005806907920dac034800b2556151435e934a86d701a424984df09c20dac27f82fb148d13fe27084df09fe2f4c1b5860709fe01a4005861b0db213840cd86d309be3104388857d1869181e005861b0dba1b4c330457d8dc22124425879310821aac197833706662ae45d3906f27ea0a4c6f18b7e89ff01a4249c71306d61964048935500150dae1b580690016138426f867518650dae034871709c21c643b6409180d2138424984ff0e2e1c643b684ff0016186c034860d09261c5c389809109c20dac03484ff0e261c5c005861b0c1a124c048857d0e32147c28b859709f6182c27086a717b230e43038a488d4f1b74369861b0cc2214c3da819128b20cbc1b1860b09c2142419986a721fe455c55d824f051a29c2353c4e11716284c5d486078aee1cc4708844b1c2d024636e84e103221b4c2718c27184a181c41c80908c0f1384271832f066e0ccc55a906f1745155e356924b28b1124e24984ff80d2002c33a8480892701a437086e50016182c24985170e321c4c9a544938802124c3b843c98cea13ec240406989be01a4391874f09fe145c1e487e90d4d0f26391806909c2137c607800b09fe1c8c03484df0792175449743c98c0e183426e84df286e446c1a8800726a6311c6258b9b16ea0c3416783c889ff1d3c391806909be20fc27f89930c9e35443eb83cb0a5e03142ab44ff86ea0dcc1b884fe907f1c8c03486a68e9f1c8c03484e309be302a391c72300d2138c3a78723018a071c83691190ab64d5c06e472380d21c8c2bec4e108ea304c5e08a370016186c36e819103361b4c41f896285fb15f417e483f85f60edc87747238016347498584cb08ea1514005863909ba1f042ea943718a21c8c1f38101001920e627084e305f629023fed3d70fdf0bcc42f884d27c90f2662682bd189d01a61e4865900d211f23d2c2f30a111cd60aa845d8d3a0ca21e4c3c909be01a42718a4300d20f24615800b09c6137c4d289a709c2308430d86d909ba065c0c886d30c6a18cc3168c2d1aa2117439a911b174a1e9442c88630f3a1ed418a914b05260bb417b82f1161e2df4a5182e503ea125a3d2c4c30d591cd63268b7d05e2130c635835e88bb138c26f89a5134e1384610832f28562a3412b864922350f2603483c921821cd422e847d00d2002c271867908324464522445d80d2002c68e90c109ba11f4335867907fa0d2c9ab85130bba1e9422e87ef22324d2a22ec00b0cf20d2c036861b0322066c08281330e821ff498584a306f211723d2c69109961bdc0d285008e6b002c30d86d9032e064436984e3152628742638bd109961cd2263c337098d15be2ad9356879301a427084e3184a2f2c270806909c6002c33c91190832308a034c0c500d10d2e1a588391ba90d2e1d883b718ed01a61e4834b0aae1e940348403107e101a034c00b069615bc233846d135e0fe43628068935f1a4400584dd0dee1b140d5849c916f146c296863890d32c744f68adb05ea43ba2b7c3c90696155c005856f07961e9433c883f0a8a4dea41fc3cb06e6002c26f85d510d243a23d2c4810793002c26e84751a3a20fc3d283c9001515be3b8864f0add131e26392a323e120fe40f834a82db04140b6481f89964c2a3d2c40708ce151431c943718aa31442278722879317543e0434b8aae13841a583c90ee2100c2ec85d506e2207c23a87a50edb1db45eb47a588ea13843d2864f083226cc29747a589c21e9450f481f8baa138426f8c448f4b0bec3d247fb8a8218e23d2c4e117ae002c30d86dd0db206440cd86d3276e1984082884b152a21040e292010a022f6425186a88aaf17741cc840687fb0ff41d883ab1b810f262ab834b0792071c1a5800b26ce14022abc34b09020f2600584e109be11d44d78557080e0e641e447899b4a0ec46ca4557935e0dcc31a8d508697002c1a5862d0aad1db620c8c3686d70bec1b547238c1618342fb84e109c6001c62a8c4b188603ac21982bf0ff631343c88cc68aaf1494240912528cd0dae176910505e6282a1a5c00b0c16183430d86dd0db2138436984df0ee217541b58bd308ea287c5eb85570cc2212c420834b17b2130c354455785da0bd48828b6686d7002c28b855706d6145c1be87a486d7002c305860d0bee0ec43918dc51b020dac1ee8ca48e47145c1be436b89c2138c13092411b8a37346a380eb08661e241b543c986e615141e4464f8a8a002a312c4970dee1dc432783cb0a5d126e0a7802a892706a41fd84a087a3070c8a1419fa49a0d7a019d27d06bd002e019819f09ca)) (q (ReplayFast.packedGroup 6 0x113c85a4a2da8ce1c4c2808a2d0996325a549d1d51641290e25284bf096e2aaa506c4c306f2421a396c1570c4b156c8c94573898206ec8ae44dd8ac6192c9ab446595264c0c54a43a3a59a0f521cccaa915460f841cc820515410e66748821d1d05055e647805f06e2055c38a8ba90bea43442ad91fb26ae03141c285ad24ce4b3400e80db034a18941eb415789ba0e6433d83a300be499ca338087008a0a2c8b68fe708f2119c5a383a300be499ca3386710cfe031406d81a527ee2b3c181805f24ce3a6c00e92cd1fce323c2b9815706922e942e4439987464fdc02f926728ce276c5678087008a0a2c7f38bb108ca119c1cc4465a9320a2c7f3805f00da0e1c1d08ab70ac6046c506949716fa1914971841d08c90e667f3828b00be021c0228bb10746031493380db034a4fdca338acf003a45b4647837108f21cb41cc8ff9175e15cc521868297634eec5548a93152a0ec497c4baf851619d43878573168f4eec75d8ed48ae70a2c0369499292e2d1c08c82f126c10e8e02f8fe723f60e8c62b847500da2b3c2b98b3929322ebc506949702320bc49b24bafa9320bb49b281190606525a5d4c5d514b92d1e5288ba9273e0bb450692e28ae72b3c1458411083a2d1c144857297532b4c1468b22974f16a42d586f6974b1a4c1b8926b0dee158c9d643938a260e4a3c7c44f0f1d2e8e2ed852f0b5e0a125cacaaf182e4e7c60e4b8ba4f6070c0d980db015a434a5bfcac120ce41441f58ea8958716a42d791e495172b0c5458337175d2b0e1988ac296df4acca188b6e96fb191408d910b24412dbe86f828296cf4d4419d91f8964f182c22143cf81920f3a55dc62b0c6214ba55bcb11051a2b321d1c5630c960e8a55ac71501212aa65548f2304223d3a554c21d040a3e32551caa3043a08147cb4aa39eb208447924aa184223a2a04ec0c501392a7e82083d9207529c61b881d10ace29c48674a9595263c841088f40952708747c14a8f8dc61bbc2fa43cf879e1dc2538d0e30a5d296629e8cda949b1b14a364a498236442c9834a4781860a1a1c2c0c5070920ee207883a948b107492e937e9487529431891468e3b195c7dd4429891652121b6c05106da1c7c38e8429267929062da849107ad28de2c88648946b147c28b8596946717f49944a2f85e249e2516c1c7018a10143ec945701ba177402f935708ea0e2c9334a2b84464d3a514c2691991287e64e943689d713ac9384a1b8a3e145c2cd4a13814e44e2505c6110559281e28b85c493af13044d9c335262526be1999312934b17f407391a486330c641564981838e026c20286f50bba4d7a3e1c33b1bc11e3e073878f0a0e1f0a4bec0431a7910ee38187af0f62213441b843b0cc9258e4b18a4b081e28ba4b1c40d190d24be0d38328909312941e0884890a71944425c2a105d5212627b9283091120fe34b93e690731bf498941fb83f6459c2fa47eb840e082472247e99c663da23ebd0491dfd1e960f192dc8f273fb474e83e720051e26a4286028edb06f49474753868e05b23a7c0eb29511cc6398918f1ead1cc61ee83e71e911c8e2d683d68dbb06f49c444938512124a1d5d05720a20eac82646d98b1e164c29746d38dd20ca214bc29719251a9e1f383e11bdd1a6634c8e9f1d4a0f6475146998d32408c1ee90208d330f9ca2a464f8a46146c2cb46098a7a14dc81446078a6a3d8a2bec2f714991426294851b0b89131e29385190b89121e28e85150b2d091e1a8812126c6035632682e6811b49ec0c2405580aa35841a7835301aa131c2d7826104b6328c67e8037000e08140eb87670e66091c04681590ff1023667e803706a60d3c26393511b860234055424786a60d3c26393511b8602346688161015503566b08cfd00aa0d3c1a982471a8a4d442d782611b86096c651808d090e03546744487806e001c102832f069e06941a98cd1016205840eb848714d103561588d7f194600dc6b08007040a075c3af876b01be142406a82bf0bfe375a284c007040a00dc0eb84878ece1ccc19880aa81ab001c1a781b1034a0d4c563829b0012369c6e9823501a9091e6b0800719fa0814197834f06a20d4c1218265014e023c0068d7f061a2c9c1678d93057e375c29d85ff03b21d7c3ba80df090e091a02acda900aa1416053858289ff1bd40d8877089bb14fc91c44c7800e09a46a2449b8b9e4f2a249c2ef03c63da20e6c1cd01161c72238c41b294d111e2fe843083d3022c22385050a0607a4125444783b6066c3af850b0eea092a0cdc44703b5065e256885c832312bc94e416d838602dc0c54091a31217d2034c1bb2261002e27186d30336064427084e50dba002c30d80690122065c5f9847108ea28b45ff849302da2a8a249c09109c6138403484e5032e2fcc23a800b17fe28b45da897d12fe186c36e819103361b4c17d90ef076e320c19783fd871a458217ec2b72209065e0cb809105fa0d2e389930a85fb065c17e8091001615143e086390e32182430593a885fb02440348475187d065e0488069001613942718d1d032e11d433c8bb307fa315c1a54197801602442728069099a132c68e84fd09f613740cb8a8f153e275c5548aa706f20bf43278c5114b218e4a1b90eb0716358a0cbc091099611f400584e50dba01a43278d49032e28a451a8a330a121e941769105140d065e00580910996) (q (ReplayFast.packedGroup 6 0x20443e987b50f46209c1b0826d062d05ae19881b912e61c1c0a1837106ea180c3fa835f0f661d443e9816b21f204144464bb586e20dcca2b89870fbe102c4b749cd976a06462518c7512e60dc41b9870303222e944e685c70b9610044bc4ba592e60dc41ba8ba4939b0dc41b993ed28ae25e20c8c9730e06128c240920118ea1a2c270837106e60dd40c88beb139a209c9f687d3117a217407688c2939b0dc41b985c70b96100445e474b9d622734763419186e20dcca2b83310372128c63a89730322029c68c874b0e9a201c3d690f910ba51641798c42832312040e3833112e61c0c2518c750d16139c295836f06ea1b2c9b38c8523da1ecc3a887d32332064408084511e0532161b9837128ae179425185270a420a349fe80db1e3606c40618aab121618ec2e593ec98eb17044da848106e20dcc9008713118e2644985945712fe103c295836f06ea1b2c9b3833120ca4144226906a98d7108c2314ba58c7a18fc5d24c3f8b9617346218bd718812ffe2068bfe938b172c2e7891c933f0dc41ba863d0c7e30fa4b9c973090126261b783711e2211347824973933e25cc4c449b788b23afc0c08f12931327145e58989133e14ac014851906de005c1b8837306ea31ac4db8bfb099a18e48b4943d210a114408a8f0698d727145e5898906de0dcc1e0943d20f927362268ecc938b2ff44e68bfb136e27144cf836f06e20dcca2b8989081e0f0483e897386f225ca632c11d148d01ee1b8837306ea1ba4375807a98b7104420e898698ab0dc41b98400912b1c1444a4c53838602dc06b4c518b9a172c43e8bd71119300e1b883750c7a300a627c0871b21313619d829d05851f8e2e787e298970a248c24c4786e22f5c836886a97df0dc41ba863d0c7e2fba4d1c4e309c2268a622c36f06e20dcc7384bf786e60dd45fb4c4386e20dd4496860312f5300e31f8c0298830dc41ba88ff0c0624425f5c37106ea18f431f8bea82bf173c0af4c3f9346180c49b4c3986e20dcc20a945712b930de38687011385246648c828d137d30d643086ac98671a24343894c98630e248474c2f8e160a342f74c2d8b9617344c18bd7123130ae5e585c4946700dc5194b478b9a0a345a34c298b9a261a613c3c1223d30964a5899d1345308e0dc814102d51e7e3cf90e090af0bb41728856908b14f49a247918a7217fc3a78791108a3352610d345089a4c9a172c64d05c9304e075830d0536435c8aa4c0f82920c92605c4e309c210ca0f4c03703d1302608e91e491d323a41c488e4925f0a7417282e30dd224ba0f5c55503d530160f682369807250c30189ac9803119476b4bff894a1f7a03dc07b08112ff635084c697970dc41b98bca8953128c90944a7894e12a446a4bfb89961e9a5fcc11d24352fde44b899d11092fd61b98375128a26744b34bf386e20dd408c811b17df24e430189a6895312a44e14beb9166180c46144a9895226ea3d3c37306ea1e9a5f4c6890ae5129e25384b5098226c2253c8cb094e231a5f3c29d05892f661278264899b13345df4bd78bc20dc41b980cf08112f4e1b78375204e4114226904a97a30dc41b985d508112f3625b84ab13612f2e2ea840088970dbc1ba837908962f2c4bf897b0956108c8464bcb86f20dbc1b98389274e268a225c36f06e20dd483b907508963c125dfc14b25692ede26184ab137513ce46084f3132a2efc2e08bb6977f13cc4ca8bbba402131a5d7c2ad058913ce05b816d029626440a489490d1606a409d837106e612940e0870d175e26842e0899b083621244bc84090b8e1784279828d121d2ebe1998bae976f49542634bb58b82266a5d9ca030d260ae43664bb1853a03525d7c36f06e6129c755905507c241825d2c9310c06263a5d1c419240a28325bec63d05f64bdc67a8660968f106c2794b1fa19e4aca587c333257129c618193b2808b011402f926701862adca4090cf28ce29c456dc303090129c602280c3245e017c55b90cf025252048e480870086433c1298a7104be1514a054ab7a56636fc1434aab8d821ae437b4a938a8a2e8a434c33521991e3e18180d48e5b3bf4814844f208d189631285f482af055c0c241b593da0ba20abc1490b91011602f8087008a4b3493381571fce06d462b8ab71ff221543c58698836b21a40ab8b470e5a3f9c5498ba90b824fdc2fa86e3155606d420b8af9273e295a0dacfe702ae2a4c5d4872d0bea1b8c55586e10df24b342dd838507ae120c02f926728ca06d443484ef09f220843da835f1fce2aac02f92671d36021c0228043005a4b3419785c906520a741848ef71e7e3a94811816108fe119c3c7903c95570bb479b4a9390d2055c5a38a93293206fc145805f24ce3f9c036838727ee4ff420b8aab2596497ca4b8e3713da292614e82ea93db158c32b935690d3017c0438043003a4b34933872d02ae3f9c036838706e22d1c5248c57073e2adc289851f1ff221544348adb29322a4c4f6949695b71c6404849ed823218fc0de8707174921a642a8b1d13da2b6c38381bd0c7e04645be88689493519c5678b1d13da0bec0de93f70b8229245308b1f161e0cdc55b92ed1ff2046456d47a98f5217a25d2d0ef16fb48cc30d93be968f017c96692670e5a055c7f38465156e315ca33847e956f0c2432b871d1cde0a742e44aab8e1215dc1dd4aa1a4b6423a54ad08b1e32) (ReplayFast.packedGroup 6 0xdbc1b8837306ea03b44c3840d0782121483e4477831211ec4df837506e601ec4aa899d136a0dc423b89a901da261c206939a890b0de44b7447792e605ac0c4807b12aa0dd41b9899d136a12ac23b847b137e12641b78485211a4cac848448592e605ac0c4807b12aa0dd41b9899d136a12ac23b847b137e126431e81490a561464242863914064e2c15982b91276047c8b582f31df1126631e837506e626744da861f13921a4c9fa893b18d6200440a919c890b0dcc1ba90af07b242d223dcbbb08ef05ac0c48427130e233c014836f002e045444f941312dd109e1b9837128ad10061f0908a838b0dbc1ba874a832f251c5eb8902831305ac03d836f06e60dd40cb8189098e07143d38a81129a12ac27992b11fee401436382610572109c7ee8fab18263f020e2c4a30312065c0b5807b12e60dbc1ba86c51db20714268847b12a20d141798cbc838b00a400b81148313065c23b8189098e1b14263818906ea0dcc4ce816b12e60dbc76c81c509aa4f7415882f31fa63f342268fc4838b00a400b840083130dd41b9899d02d614ac28c81890c722edc279418986e60dbc540816b06ea121419f81892562098415c918c83130cfc1ba8373133a12ac2628bcd118e1c4c0e2814917660622242c69306ea0dcc4ce84f3179a1c4c1a186cc88ef0dd41b9899d032e05ac28c852708ee12142e28693068612643668713179a13ce1b78375201240142268fe889330dbc0b583751db200a400b811508f7117c268847a890b14ac28c84850c7111de0cb84c708ee1216295833f02d60dbc1b9837526ce2a041309275231a525445982b9098a4ac223bc4c70d260dd41b9899d032e05ac1b78ed9068611dc3498029002e4fd408a4477987e00a400b893709561ca449c87130d9a10062688114868b0dc41ba894b0c06249a0cbc481098e01ec5fd8197129a05ac03d897306de0dcc146890317ae376c4a29491128d065e0cb927504c20d120cbc343038e28b40b58197023a48620cbc28d00520dbc00b88af1216103c483811527f621f20b5c07b12e62e944a4816b1342065c4cd8703068610041468bf9121d100623b837506e626744c884010b8e173490c890e88ef10644b0440189c20dcc1ba8ff51ffa12142cf419782d617044d0416b80f625240b58ba512e61bec5fe8bcb12f20dd41b9899d13221a1c27093e3121e173c41387e521f6102c4b0416b80f625244b986fb0d420dd41b9899d132212c44ca84d302d6225440b8841066e4af20b5c07b129223041a084f280f701ec0cb8499090205ac46084cd132212c428c85270b8a2f2c8fa897887e726bc8ad919c832f01ec4b984c3032e0fcc23b8bef0df611dc9eb87ef12710fce4b9816b093201ec0cb83f3099a1004261861f0df61a2431e863f0d15100626186fb27ae217c426947127c90fce26186fb17d61ff445941978e0a065c1b883750c0601ec26189730c3e1bec34484990a5614640b586390e7a133446184e30d5a20942e3836f06e20dcc20088bd07e645a239ec37106ea524a382c19706e20dd4301897309322fac266847a832f0b3403d84c312e6187c37d868902d6065c31e868b933e050c382868b23ed1c1628c8527078230ac621419780f6130c4b9861f0a5614640b5863906de0dcc0cb90b121260f8476782630666418a0cbc37106ea180c03d897302d6134c26389a309861bec3448bcb032e25fc35688250b9e4f8c48a46ad8df61ab20cbc4c30c3e1bec0cb897b21f2201c356c85927ad065e2618689032e1a2e40388590d5113c64e28c29121511de34481c1161d01ee0b5837106ea11dc30189ad093223544b989a10d1601ec4dd885d0846202c40192f7114d01ee0b589a109322354345837106ea11dc30189ad12e6133403d89c3131a1c1420684f11032213445381c10e0a0bec684468b89462efc5db447782d6126446a935b138613344dd897313421a2c4a18477131a0f041b7837324a625da23bc4e118060dc41b9837517ae2f2c49189c90d5a1c0c413880518d603b44d6407b82d6126446a84cd06e60dd439e807b08ed1ab62e785cd131a2f2c4e4468b86e60dd4342868b0e7a26ea24cc7f5066a1a240b58159093213643e9852b0a3218e44b986ad10524c3426348298fea0cd44b986fb132a06ec94a46ad8df60dbc1b983750c3e42c485e90930d5a0f842278ca110c1126624c86890feb0cc40b589a10fa625cc0c888a68fa7132426289a0893312040b5897306e20dcc1ba87d30dd21bbc25084990352128c198840910523a6a3e9c48106e60dd43e992b509421bac251833118aa05ac4b987f51053029c4e688290df634643a888610d5a20e430f899a905305ac4b98c03131a272427287030b9620a43a68d18939b029c62a93e30e0e06e468c92130ea2300c4c6892309ca173c41347f586e20dd49fe8c808fa70dc41ba81a719011e8e2bc8c8282d705ac5fd848087e70de445c416b89021c4c0b5930a83231c1c17d948e82d727340c884a30902480463a868b09c225cc1b8837306ea1e8c5eb87070b82233c4c3816b078243e44d48b630fa618f484c90a707e6209a3d1c1910f46170448e47a38322128c240920118ea25cc3d188cf17d62f2c45e85cf0e0e4fb23d1c9cd0322128c63a897303720cc45da8bcb02d61e8c4bd87df081625923d1c70702861a2c270863d10ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8f41de8197058a0b2c15681010c06071408b81330e8a1d0c3e888371032126423084f9185a17ba24cc37106e6104c20e94571305065e1de81bd065e0d241a38499068a254420e8a4523d60e24146819689330cbc38581bd0a5600a424282ad1272250c45982c7083a130409f8101232112161b8837508f7180c23c4461837a13e44d3891917ae474c4c143bd8e1606f403d837106ea2514495896b1872180c17281c509f209cc1498117103220543a1879d287e0404165832f06920c543448976847b0bb403d82f1002e007c043823305ee15ac2ca867908b600a41de892b038a06b4230823d273911861a484c6877b01ec21384750e160bc40368461131e25ec61f841306f21ea41de4461884e0bb4036811b08c225e420c8379077a1f543a4943f02020414165834711791186385806d0826172c9cc445b80f601b41b2836f06e20dcc1ba896f127621cc30181c51352045c213898713360e24205837915421f347f08f4720e241ec320864305220f0c29d8822889704742e244158e1e413a204c2f105ee236a200cf3322763f921fac7eb0fd10fbe03d865906de0dd47278e491ca6389479c82758bfa3082139c143027e259c45c84cd08f10626226932882d70dd41b9899d05e205ac49b84e105ee09d40de834f06160bb403d8029003e109c49681890186473449d82731272139c23a81c7025624cc49581b3023643cc09d92ae84e70bc40b5837506e6267449b8427125a0bb417b830b04ea06248e6893b0b9606f420a937f102a1f741e083f48313236c03d801f0a42080447f81891276165411c4189884e24b40de807b031224e423a89331256046c1c490f30fc2200c24c846083130a3420a937f102a1df43ee91c718fa423c93681eb0eee45520b5c07b0c9a09d417b82f106ea0dcc4ce82ed06e22ec4a138117034e06b40b5818904e630dc850840908b625fc4c19059117909ce213897900f60bb438b8bb103420dd41b9899d084e25fc621895d084614041ba8373133a25fc176807b0c9a509c4c684ad053a0b940f6890b06de13641bc833d04e6414a0c4c2ed00f61934a138bb1035a0bdc13a816b08020dc41ba860303120fbc23d427386aa09ca1f7c3ef06ea0dcc4ce8029002e121405b8115117213642254485835a350223dc8c1016e35020c4c11706ea0dcc4ce89a3037a06240a087551006121425a847a890b26b44d0897708460e24230447b837a045c0a087571012309a0c4c029002e056408a837506e62674185807b06de0dc40c4899117ea04141c48f051e1a2624785867907623c3a200c07b053a0b940f6864d284e0dc41ba8603037a0dcc4ce830b186e100448a89b103121f8c5fa440180f61934a138c371762069c08b837506e626741b88603134606f420089c30d0e116c46584a702820cdc392941088b70dd41b9899d09a61d4a200c07b0c9a509c61b8401081a4f42200c07b053a2ec408b81bd10321d0c19d8c4d058a19e4080940d048105ae03d82ed053a0b945d881a7022e1934a13837106ea180c1b9899d061605ac47688fb08021c0423d845b11e111ee5eb85190a42005c9f18ca711c6166423d445ba0b222ac19e886684e701ec14e82e503c22ec40d38325048609cc3bf8c4d058a1ffc080845a880301ec5eb88e503da0a74172427588020bc40de82f704ea473449d8bd7125a0dd41b9899d126e01ec4958413090a24e423a8933071201ec23a893306e20dd484e8499884624c2242c40105e206f417b8275239a24ec5eb892d1256104c385837506e6267449b819509f2205440383c1094a47dc7fa894306aa0cfc82f440185e206f417b827517ae06541ba8373133a0bb403d864d053a509c17281ed22de23ec47687010d0e10049f188e311e21044424440186e20dd4301807b053a0b940f68373133a23b4326942711f62f5c00b8401194e238c23dc8e907823112200c8f50ad620ea13ac2ed00f61004326942708020bb423d827500f6126424288d6893302e45e8807b017a2394242d0a1247909d6176840106ea0dcc4ce8371084e13c413a890b122a310448e8907121e104c1c48423213909d6380807b032a0dd41b9899d017a25fc621898717620a7414681a705ca25e40f084ad0846465c40688110f021ed413a836104860cbc192447b924602f44c690a118a910061b8837311fe02f4a2b892c838b1934174418986e60dd4612416ba33e237c14e885680f701ec1b98375031207145e5816b090626744a3840b17e905ae0b58189038a14ac28c84990c7212049868bcb12e60dcc1ba84d908f612141f384d1215e100476244d186e60dd422689b6890b0dbc1b990830c3e2634205897688f712640b58189038a14ac28c863909024c3426c8bcb12e60dbc1ec83dd09a2187c05b8eb68803113c0c08f14838b12040e2816b06e61214279847b08021b14854447b86de0dcc1ba847a89e707140b5852b0a320dbc1b983750c72100423dd07d089a429a200c373215907160b5807b12e614ac28c836f06e60dd424081c5090626745fd863912b6187c23d908a838b12040c48bcb02d625cc2958519093218e4268861f038a4c341b7837509b2060454a41c586de10040e244d193760f044c644998b820622242c18909464c3223dc37917e911de1e08bf6831305ac03d837306ea06244aa899d136a11ec4df847716c6) (ReplayFast.packedGroup 6 0xd941398f8d0a660db2139c16b1256078c03d865906ea14e41b682731f410db60f1802500f619642a8857f045220ac8e3871f0efe49cc1ca436580f619641b2836f06e60dd47cc8fa31f4a3e3c1e183c50aa214d42bf882b06da1d721dcc06d00f61a041b783711b210d5e03b887d03c622021a2c02510f223c446d88e7096e11449e6416b80f60c0c0b543178e1a4a120b5c16b062e062647a889f004a007c28c836f0a42005c1b8896f010e166403b81891cad0c5e0b5801f002e021c18b80d900f60714187919e862f005c00f808727fd0c3e13091ca84e717f498c423d804a0dbc1b8901f076640ba0d3c02506e20dcc72c8e5b07e239720b5c1a7084e261c0d3889f12de0dc41ba8603135205ac11e89bf0e1a06f43f18c05123908f61b883750c0626a4012802906de005c213896f1336261c097838916c6396480f84cd0766113c11e416b9352046c0de802506e20dcc1ba806d026e25bc39f880102d626fc21389870712499481886d116c648cc4ce84cd17f62a2a0b5c02506e20dcc0b59364847b045477b41a780f60dc41ba86030c9a16542e083170c36491c012836f08f240cc91e8889214210920c4ce59074e3982099c3a51cb904be012836f06e20dd481890250752397a012c12f026601ec1b78371034e00942ca8ff0804b04cc012889f025e01ec32c836f06e20dcc1ba94571fe2223433c84131fe63ccc7fe8fe50bfa00fc0c441a786e204cc00b801f010e04bc1b78e4a832f007c1b7801706e2313a0b5d45718b5050e0438e2c825f0094097814310f20a2443e4143825e00940a193e310f20a3c44f4143825e311c1ac83570266009429585190a4e14841b8837510f2223444d8227044a0bbc20883bb11020e240a1412f86b201ec1aa8133004a14ac28c852706de14841b8816b17ae22340cb812f08ea224c448838906f234d4826412f82660094097816b17ae22341ac8197113e104c061806d06ae0d5429585190a4e14841b8837306ea226c9bf8819102a1f3c3ce81a70ad608cc8e98a470502224c08e8ead0486093c453889718664b0444241a786ae00941ac816b032e227c0998bd7111a104c44d937f1032200c176807b0a56146429385212726220491288930c9610540128891114e227c099920d09b62e8a0cbd1cd27c622142e0889b114e12f41f9416b82660094176807b0a561464293836f0a420dc41ba887d051a227c8368595111a08e4864860311260e244489237278104be01282ed00f604bc9c1889e8287180c449412f85da009429580290a321794146887d018608dc0f6812f00d7486c03593ea82672224012c02502660bdc4714133804a04cc28c836f0a420dc40a185991b21050e012813300f6065c17693e3233e050c204402582660bb4012816b12de109c4c3899b00520dbc00b80d9016e233c08a941282d74e0c03d402580f606f41788197084e11d4099816b05da00944a2892b12ca2574139811b0b963014483828d017a34b43c1827903c208da012c13302d60bb42958029004a030c602812f855a08f2012c133084e0dbc1b8802512160a347254025832e109c2f284f100f61c2c178813305da104c120856b0cf20094620812f017243cc3ee88350bd104be0e380dc804b04cc176823703c2065c21385e509e200940b5852704b601ec0de820308ea0a340d3812f07dd08f603d8029002e0904a26867925c1069e146836f082602f48e387830efa1f9469687ab106a0fdc87991e7185e0ebc1d3894b061e38fa0cbc16b05da14ac014823d090a0ab40d381bf077a4dfc40b874d05e2065c49382c5058e0cbc1a483470202250c459813f098234ea11ec37106ea11ec11e43178e2a1654341423d82660bb403d82f108124e0c49d41a785e224e20a1d3ff038904ce17682f102d614ac014801f002e021c0998239047a050c0d39393055a24ec0cb91cb04be0b120d3c01f0a420dc41ba847b0401050e11e8133002e007c04382f102864e4c9f1893a828701ec21384750e2e08f409982ed002e007c043816b047206f403685210402193420a86830c3610940a189a9130e266c48e84f1062d050e0b582ed00f608f40998017003e021c17882390a42080432684150e2e1a0c30d8425084e01b41b78371261a48f47f884a30b8e1bac1aa83590286310448593c9121d050e03d842708ea06f41dc8143068a252418b894682871a240de837306ea1aa442f88590e86069c0c9813b028604fca1f84a1118e040405b834723b10ee64d089ad131a0c5e20583b8834f01ec326837306ea1e7418a8317052609ac06a929f034e12844d14425884e01ec23a81bd128a25bc4bb896504e6241c4ae930d0e020ccc344811b1a5a128c61a423d82660bb400b801f010e05ac178823d08b601ec21384750a5600a41b2836f06e20dcc1ba9393055a24ac4378933125a24c41c4837920ea41c483c900d084a0f0c2b685750eb61d3a22dc07b0e2e179400b801f010e08e429385210402193420a946d0d0508f6178837106ea08f423d8938847b0dc41ba847b04790ef620e8c38847b05ac17881970e1606f4176852b00520ab449382c5065e0d241a38943252a22ca0cbc37106ea186c990847908be180c1a28939128624c419991368267005c00f808705da01ec17b81bd05e201b40b5852b00520dc41ba856b0b2a08cc33c845b0e16)) (q (ReplayFast.packedGroup 6 0x63c0ea8273031a1ecc3a882790592040419689010052244c25a8c22865b0cdc0dc813f02cf059c053940e84f3248411e88ad04e6246c19d89010372063434487ad10820cdc385942084e707540e882ed10f60bec1788273123d08f60c781d5047a0bb47c8423d924208f448086890666246c385887b121a06f48a587ad1082130c3574275816e0992139c2e511f9063e0c78508847b07540e98341181d063e1a4818e83ff106c25f91e0831f08a445681d503a64634480813f123607fc3858265014e21ec0dc818f02ce1d343d6835f05f618cc48f4229869a065a0ffc1d503a60cbc8c68901066222b40cbc0b7281d063e082890c80530554014418983aa074c19f918c812f005c06283510252195ca308d8328be025c06d41858d661b3c358416b836e1e84870414387121f7440083f70db64992099c01707f904be31f81190e861e544268135217e198408092f0823f1784a1840ed8aba08cc8be407b88ce285a039c5d50e2a1a042fa406f80de1dcc7fb83d91fd101be7fa8fff07be3f92035c0170d2e1a6ca4e402983aa074c34e832c804b2c1c52d939f1619007e29f85c4802f0dc4290836f0a4e1464295807b004a01bc039828f002e007c2138889111a21e4448830706f211d40b58892803f01ac44d801780f601ac00b806f00e60a3c4788307023e03b4012836f0286408a00bc0ed025e00a4266807b084e11d40378073051e00941b78375002e25ec472897f06f20c1c2119024802f03b4097802900f611d403780730bca007c00b8413030a04cc183886b010e45120c2c06f00e60a341c4920d122104ce0128371205d04be213807b08ea01bc039828f004a0dc44c7897911ce0e242098307205d00a6014807b002e0454213847501da01bc039828f004a0dbc1b88375025e230c45e88ab07120c1c7799031089e407a097c0ed004a5014082807b004a0dbc1ba812f0c661f5c3408307032d04be213807b08ea01bc039828f004a0dc44c689ad11f60e241838ef281db01bc039828f004a01ec014836f002e0dd4471830712c203b408a88b90fae5014319897681db01bc039828d241a241a039c06b00de009403d807312d611d40e389651112258408d81bd28721ebc3a18135026e0404082806d117202dc1a38847030901ce037841900f601cc23a842700de009429585190a4e0dbc290837106e603b4628888d11260e240979439031e06e49228877110202dc1818ea1205a0f8480f412f81da01bc628870b0f6220dc2f7857b025e21e2076c06f004a06f4a1c87b1106e1ebc3a1807b00e611d4385836f06e203b409b8189023630fc49985ef060615aca3f407380de1c2c035802500f60dbc1b8811f185a226c0de8bf328721ebc3d88743106e04dc2f78077075e0ed44788307203d01ae037806b051e01ca035c4ef023e00940399263065e04cc1148bd700d607fc446422980de0a342f28519121631540dfc11d27d504ce03784ef023e0094931832f00e60a340df81ff00d604cc48341ff89de047c0378709004a01ec00f801706e20dd40368087248645ec183811702020b2c335947a80d70094277811f24c60cbc03785e50a320dbc290837100d616646c888e280d701bc2f2807b0a5600a428c8307048208dc035867903da2eba0dfc06f051a21f408f920d037e009403d801f002e0dcc0438877060e0cc423b9036837f04cc444416b8712407a039c06f004a45d461c8072825f080c0b5812f06de00947e283751f9a080c03d86590cf23f4c79c82751e55069e29c837a82d70c1c03d413381da04ca08fc11f00de30e44b5411f893201ba076c02500f60dbc1b8806d1b221a0411e83a9204501be037816b00f60c1c076811f12de08e4a4f90c882870de44ca411f804a0dc41b7807b00de0c1c81980ed80f601bc2ca899b06de01ec0378307004a0dd408f90250cf240ac2ca87d72092112403d8029002e227c08a80ed137e11d42668b62823f01ec0378679060e0094014836f002e0dd408f81430fae431c6348bd281db13bc4b7816b127600941b8837306ea04640df93b501da11e20a1c07b00de16544cd411f80f601bc2ca899b00f601bc2ca896f0cde19e4012836f06e20dcc1ba9049218e047c23a8473137e227c08b948d01db03b462d411f86ea0dcc0b580290a560ab44ce8293127600944d48b630c8a047c6bd412f804a01ec32c836f06e23f447e28fc722763caa037c01f002e021c0b5806f025e050c0d3801f0a4207fc28c85991c79069e00f852103fe466c14481a7120d062601292788287050c097806f003e05ac29081ff0312069e00f8017010e04ca0c4c02500f60dc4495906d2336257448380bd0b9e078c13c877f0efa1e543d592fb101e259423a896a82871464290859912de007c1b7801706e2050a099c02500f60dbc1b88d910d02395c0998e58825f01bc47a837120da239403d801f06de005c47180871b221a040d34073804a0c5a037c16b00de0624039823d003e14840ff919b04520d5c036812f06e241b4012807b06de0ea41d683af11d240a423a8679068a398a114c02506de0dc47bf83a91ef901ce00f852103fe466c471892b0926241a037c01f02d614840ff807b06e219ec34083b912de238c444892b233601cc037890703c609cc7c982291edd09ce4b7919b120e0dc4836895d02d624ac0f1887106de) (ReplayFast.packedGroup 6 0x2c7014357801634c21a2c00b1b0d0d060058d9c865b002c6a643158016342a189c00b195d0c460058df085b7002c70042d380163822168c00b1bbd09e637f929484eb1bfc9d742739e864fe211ece690e4d084e32890ec83cb1c1c9ca41e38b964e5a0cbce6b1b5d063e3058850831b131477341858ac246a20b7c3f51e3e3cac1098e24800b065c002415f899e05b2034c307058900a643f80291279001603480050e264c2c36292c48127146c291859880d307540e98005231a01a40c6815f0662024a0afc1d503a600148c68069031a1c340e084df02de06140af816703a222d4466841b061a0c442e6828d1ece167c169883c830b01a40af81d503a600148c6816703a2063426f81c10e1a05bc0c288b51162233418885cd051a106c9bf8815104220943da863b282e44720c2c1d503a600148c68069031a05bc38681c102ce0cc44a985cd051a106c8e7406983a6059c03488c902de26f4146870b24ae07540e98005231a253c9d884c5132501a6034815f030a0c4c0f1418583aa074c002918d012622d2034c0050b82063c0c2870d281e029c0344185838206140b3418f800a17040b381c1097e061646685cd051a106ca45416f8b8200120afc15f000a059c0e9816f11920cc47d385c1051a26f20b7c15f000a503c2e080a702ce05bc19888cd051a106c0c7416f8e1a059c0e98fa7051a233409f84bf00d1057e0ea81d3000a463445a894f012706ec0ea81d3000a46340b385c112a612fc5a3402985e20bcc4504005800a00a40498197047900a617681d3281e059c0ea8301060e05bc1398701066e07940cb8e7310ea23444588029064e0c9408c863f192e2314342813b09c2057c0c288ba84e7250445289cb037a0464383863f016e059c0ea81d31ce600a41938325192e26e4342813b09c2057c4c58185870a14220b7c16f128222944e581bd0e0e516409787ae82df503c380816f03ca452c3d787ad04e621040c286aa84e707540e986850d120c9c4418925025e255a0c2d40f02de06140f2c1bd016e21d20c2c16f030a065c4584185a2961ebc3a181d50c360b24080819724b221d20b7d40f014e4d043d987ad0ea2210426481d502de09e40c241e382ce07540e881d31f5a3ef41348f788127146c2948a790b2a1712011c00b1b650016011800502ce07440498289281e02dc7398bad1fb646f416d4093800a23e446e940f014e1c0405b88a903724bd2011c0050126078c0f2827509ce008c2948523038e503c6af8fd907aa1424836920f04e64c320f1c00503c607960cb8e7283c7024c0f1819711a5078e04982750e0207943d6884103c6503c05b84bd119109d60b38289281e02dc45441e586c2478c0de889883c71c0404980050d5e074c34482751169024e002816702b239cc04981e303ca04fc46e894f0982312a0f2c0050126078c0f287b302ce1c040dc90bb0512503c46e88ef014e4b9a0f2c00502b239cc04981e30ea2075416890bb0f5a21040f2894f098234ec08092ef189107963a881e505a3059c144940f142623ba0f2c4c903c909e608092ee83c7024c002850909ce056473981670a52148c13c88dd05124c340e381e3281e357c7ec906d04e6483a13cc7010372503c98680a70951079685d87ad108205c638089ae812700140ac8e7312b2024c09f88f902ce0a240e981e502e227020f2c1e509da23e40b382890a52148c06281c70a124c341c2906d1abe503c06e8273a57633aa0f2c8f902ce0a240f1c529281e44a47ec41718e1a495c0f240938946024c4a08171097e27020b8c1b9038e07540e8871d135623e40b382670a46140437187170e3250044e589c705da18f43d1409391f2059c14481d1251900160b381d503a600a4193832504e61a1409d8149012623e44a089b911a60a2417781b903c600140b884b3091105c640588110f2a1ed497d911d06c626ac4e0870708ea272a002c09311f209cc4a0830b02ce078c14481d503a2074c24980051ed5024e0ea81d3064a0524139830b02ce07440b8827905a2078c144940f062a124c002cf1f1eca3d9c8aa85a701260e3c3bd87751dba1e343af82bf000a3dda18ac167051200a40f181d1192e3dc2002c00510250b4619b88b084f30cdc454417182e207540e9832502920c9c34282730052059c49a88d911620a240dc84b5249d05c613c81d503a60c940a4802911d622a438081b902e109e601481d503a60c9c34283250292059c13c88c505121c04177835d0f5a210435784ad117d09e60e981d5064e1a140b384c9051206e4927427383aa07440e98327064a1ba49c2423d916e4b12114c6890382137c09f90a5098220548ef879d0e4a0b4418a418f83aa074c7df830d1f5106364648331129d059e33381d3031a22b40dc818f02ce2484380833704ca05c4053891300524bd4480417183a609940538170831f0cbc0c688ad037207540e8818f0452245c1a489210e020cec480813f04c626cc6a0946727fa216443180b912121e743da84e521c20d7c39282ed05a20b8c47e422984520d244904229865e0cec4808689031a22b42b984171209059e2e08166831f0634456816709921704490418d868e065a0b3c167115a08a40c64167831a0624480818f12361c2c0ea81b9027e0cc41a482c9058a0404176835f0f661d440b3418d924208f445683370372))) (q (q (ReplayFast.packedGroup 6 0x125624a915091cb129425f8a5e8cdb19b44464321864203e415648e3a02a395479d8a2b20350a5e14b800c91bf0d441fb802b036603e417548db80561e2c04048d988f60b22462c15312d11cc639888c51d09235e1ec8ec291ab4db40ee48d38e2a2a3c00b85450d0523461788ad8919f0fa41ed83e51d5d232e36d81148937102c24d48c9897e12dc52d48c7962a12cc53046d18da24ba236ecb2513e62c34589865385f61b722b4c6530ad123163988e8691873b4c81f83e71d4d23064f38b0128322bf20fec5d703f922fe7498fcb07ce3f1245ece991fca0fac7ff406b89e201aa45dcf331ee6081c7e548b994ca0bcc52948b79c860ede45b83b7076640a245bce57076239822f7c02f0bdd22d602f9266916751d457948b1862e2bca457c3510252195c0d983230db122b657082f3164922ae6368a2505e62812453c7a707ce0f6474b48a581a6225a273c61109cd228634080d4913f422c8fe8f06912b225411b489b91ba23e447782791151225e06886db07e1118e4018b5b08c62e2244ac55d0e89224e098810e84fb09f411b451b8a36003438248918cae131a34bc6970d361462446c75d0c8122261ec8ec0910b468c341864d040102ce05680b291071a7496d4197832e4e8c9d58f54910333148828a16877b1b841de43fba3ae0fec0d941f980ca07e243fc3030c821a0a43ec64d0606105243dc70f0e7921e62d5869707dd13ae275865307dd21de34d83ee90eb1c148b94873a852421a438ca3b05e22dda437c55f073d21ae32a865107dd219e2da86d890c7190416348618b5e0fba361c6bb0d861b6242fc6710cfe1b620d2c1a50362037242ec0dd036249ba42bc05518e60ed46dc43ab87563d8483483a720b5133600284cd065521467da8fb8909f1c54320884989e21a0a41dc111027920d6809901707b24062416c56908112046560881120a120a61788b84904f078400381b307ee1d12412d373104a38a41db8f4e904b0ec41d98e309047017ca408ab690232b04408481385560fba408d06707be417a407c597101b13c4213480b8d7a287a404c22f24151ffe1808cc48ffb501c25347f593f20bec5a047ef8c22287c16247eb8c8215b23f4c0f100551f9608e84268823107420845eb851a17aa208c41116e51f8e29d9122895b075425683f101ea06ca3f0cf3f1f9608147c047d5841a086479347d38826104461e47d188262a923e7c22d06c501ae1a7806b0db11f3606d8e9b01fe04f20a8c151029a00aa3ddc5d5271d1ea629f934a8f4f3a547f283dd1fc51e8e7f88a5d042d048609080fe8f431074928478d951a5212032c06500c206ca3c1c3b5044629623c0c5fd0bd11dfe028822b075e04c4017807c8ef7069c3dd872122be143489344c78602131a222c445003d1dde0aa832b0652437c9ec899c8ee7107c1cf45a7993a169a2afcc9d0abd061e64e81868ebb32745d3475b993a2aaa296cc9d0a591d5e64e90e68eab32745054247993a091a3a9cc9d28ed1d2e64e94728e9332749a34095993a0252307cc9d0c1d1d1664e90c28e7b3274a514729993a379a308cc9d0c211c2664e92c68e0b3274969447b993a11ea381cc9d227d1bf664e9178884f327421346f7993a43da372cc9d22050ff664e83fc8db7327441646d9993a1bda0d9cc9d03651b461768d971c264bca367c6fb27a900ce0dc8331006646620adcaed15922bcc5718bff15e1038e071815b02191ace02e8233240d1ac628f85170b311abe0188d32841300c4027820900f91ab62ae85988d5700dc99446a98a763262345ca8515391a1e3b58a288cc312f46a5464b837a48fa324c5bf012216342684645894a11c210acd8904290bf615e82fc88c719142314643897a477a320c6350c5a0fba303d23d0b2a46d422d4133868e04ca2f7c131134917a6073844f085d176e15682af1519171e30d82c686b704641ad45a780ce36da2c4c1550d3a0cec9f94587897a11c20c3c47b030d0336066802a80030004004810a8aff00fc10f8d2f108910c607384308aeb1bf495e456d8dde1b9434141c98392347a281c5890a06161a2afc55f26e915862118b7c802f005c55a452f802e2d9a296c017171514ae00b8a928a4f005c55d4523802e4ada290c017146d146e00b897c8a33005c36c43c9802e0f2227cc0172759125e00b849682a7005c0a9408d802e0232048c0170121031e00b80c68167005c05944f3802e49ea1c6c017071913c600b864889db005c91844e7802e5272268c0172451133e00b936e899b005c9884147802e051a263c01728a112b600b945e8953005c6a844a7802e371a24cc017235904f600b813c8913005c8d5429f802e0a7a242c0170bb511ee00b929688ef005c9134461802e4a2a22dc0172311112600b88f6888b005c4274427802e451a212c01721d1102600b912e87fb005c86e43f7802e434a1f9c01721a90fc600b90ca8057005c01543ef802e14ba052ce9b01490f3e309848d08890f162ff9328878707540e8830305c90d6e0de835a842b001c68a821519f10ef637585f48777146c291859a84f306ec13c43b9800e287a1cac2050fd50b5e01f82d6842714b4109431981f20c621c7c53d0c0d053e29b8d8e8103053c040433f867e52521c4c5d9079d0dd60058cdc86e7002c6b54371801637221b7c00b18fd0db60058e0486cb) (ReplayFast.packedGroup 6 0x23e446e841717d114862c593490b7e16ec29086e5092e136c3a58888910723845648ad515f22bcc5768a57249201ac05e822915c520fe41f87d48673162c2c185bf0b761fac836833909ba1b9241fc7310432229a3f0c0b9269217cc04087e1238a1a643f5d2cd0f151f8605c85bb0102160c2df93490b16007429086e506721a623d1c7e11f8902e605c84808e972af44634327816e473404085e5263a098c13083bd000a0c9c600832b01f211dc02f92410f4621543a590330d0d1e8e0028a8f0e2a1a0c8ab88d28eef001409e468794ae0cdc57c449b8e2a1a0a0cfc31f058502e604080b90e2a0cec0cf40b98eee126c05b80b90102098c13086d12396118c42a8f3b20363ebc7e188e31caa1b24662875f0d0e3dea3bbc49b016e02e404085e50b7e098c13091cb263a3004231874b16da52241c183ab082e01147ed474b9f5e3dec7e18901008a405225bc4211f8a0f9465e4421896e108224dc74b01b1118e24d84628e974a4405c8855259a16ec040869907aa41b402288be899b3f441d88fc483f7230c813419f800a1fac2fa40b98e2a02048dc81fb0bea1fac0028c01065e0d1c44d40818b8201ce03980b9038e1c64040834f0eee13340cf858d0e951dde4fa808101724c3403980b727720ef42e885d30baa16fc131877709b1020605c8719038e01cc04084cd033e16340d2874ba7fe49bc324c68104c617c400286490d171d2c23e44cd8e32071c98680b5015e02dc9dc83bd1212175413180050476077e04181de810327d404044b785120cdc1988b3688430a24534833314ed020605c85bf277201cc131800508b64f8c05785d528620ef438c81fb261a02d405b82ed061219ec23a84d9240a512c040811505924d341ad842107561e8c23f849b866e0cc4575447f88fe065a210c42115de2794a028af8884310844748ed9066e2f221adc35b0756065c3d1846308ff2ce410e820515520e947c9446394aa299a210cb3915460f64554435b94ae29ac34582891759095626284c9183102e605c86810901056e0a68476817302e4039826104c60ef40ad84cd25260caa0adc07304c6056c05b8a89240a02e400285bb016a02bc05389db04aa0eac732805f01a603445d483f1247a17d423f86e707e606cc27488c509ae204205cc9f5017109565ef8b8d152e1c0497a41f98e0206e490940b9877a01cc1308263000a16fc05780b702b60c2438a80170bea1754a1880b91512136c920881081730a94193407380e64f8c6a080d91d3602fc0cf93b9077a174c05c800509a207e413282550b9107e606c819f0b7e350405f93e3061212dc2e4419f846a27d205cc073261a03640368d41018202fca3393e3252202e491a823527720ef41a3830707161e8c197871905da067c0efc64911b613620cfc92906b6221a05cc073261a036494894671a8202fc3c585bf04be0af4197806d018202e42518e9b0b064f8c0e382ed0bca0c240fc83470cb21a0423a84d927720ef4043801d18ae128422d802d0842110444185f7033e1e8c6d681970a764ca40ef87650ec620cc3c286210e020de4554829108c650144f189e7093627aa231c9cf2612294a0cfc8a3033e2ef45e48b93153a289c08284e5027e2d94952419fa296067c3d7868908c5175e0dc819e80e71dbc03980d8881b2f7c5108bc3280a2a5a039c073061219ec38a8bdd107e0d4c2eb91cd23361d54206483fa59a0c2403986810b9216fc25bc0051d3620fc00b4073896e036498e890d0612056c34086710cf611e415785bf2522097c26d801d259a1c542f283bd0bea01cc00b8619175250c421a88eb1fe2136c48588fc921b0d1c155419f8e02067a485c06f182a084484f8fb71f362ce448048fd94e60a2453048eb967a2bcc1448a809027095c409832891130844854908707c23b22155c00502650956002825506520aac1f848738d160cdc1988b9282b7056c9ad47dda59e448225bc25f2395056e18385c102b5027e04f825a82b7056c184449fa73e273a1c6c3470719103665582c8842323ac8ac888882b701cc108868101b2481405b92930e2a13bc8dc83bd03f609849c38e3d27be136c24f8abd02b6105c73d9087076a42da108c07305da1a0400e813300da1c5427785e5151e46e42fa81fb0b7648142df85d31752190420688f509b612dc108926704c60b249ec8f74896f13bc26d870d038212dc27a88190e861f7420b88728fbb286496b8b60881b13bc23c4339a59a007424b83d684231c3420688fd24a220543ee821113be12f425f92771505084685b909f1d923e6c8438e7500ae0f84108926d067112de25e84b717e1219643288da921346e42fa88ff2859241e0f6919a920b0a4c87049039ff647ec90f490184d224fa37ec1e1000e074438a81fb077a2a3c46986fd0d061834a0044eb89d61b6247fc1e1000e0174949806484f30cd413c48fd881a0c5a1fac3951e56389c1078f20872b0fd41ca821b043238d245dcd5d040a33e23f0cf3d040a3df21e9c0a107a51f563f087d5117523ee19b92629077001441d82ca916b519483688b5241d23de0dc836286bb1c1c1ae43ad875a3d1a0dacfe7036923d60218bdd02291fae2e885d30fd523c600386fc9107220c90e843e91db0bdc17c8a2491d7421c8ac8eb291d33f547ed83d91fb120ee089883a91cf2be457984c114ad)) (q (ReplayFast.packedGroup 6 0x127c4f9427b84f60c3a083c031020d0d6e11186ae864f11442f7432185f64f1a18cc7070ac1029605f80a4861f199c295408d800a023212ac4bf04a90bae2f887fc81c716ac2224035806a038a154c4b10ae90a8698a8522853f199c24442138cce1122103c2070a4108360dd911283fb1c4c40f41f9807e4baa0efc1e111e1067e9f8829e829b1f647f340919f123e1c1ee8e8c80d7136c03586f301034b3c12a8aac80e7229c3d38ff507c23a62035c7931dda3fa48ee8f3480c705341874059a0463bdc22c904280530b1c18c82ca802f170400b930d038e1c6401493b9077a1bd42ea85bf00b2036406e93ff245602dc05a80c1000a024443284d880b3005c01493b90baa0ef4986871900b202dc05a80af04c600140ef80170052016413180b7014e4ee42ea8a5d240a174c98684a327c6071c8db806301020c9c600835b08c60eac57c81f915c5018e00b93e3038e00a49dc85d3236e16fc38c805904c6001404880d1015e02d454782a100d5016600b8029038e1c6402c806301020832031c0171a8202fc2df87190aae075404882a907e1016600b8029277217442df85d3151e1c6402c801d10fe02044274059802e071c01493b91a82016477793fd0b7e2a3c38c801d0122018c425807280c7005c0e393b91dde17446a0809d27fa481454782e903f900a600b930d0052162c337859100c648ac0d280d9000a1b9405b849709b1018e00b920500521644337858b0b2a4c3400e8bdd00c6029c05b93db09b2003424b86e480c700a42ca8017038e4b3400e8bdd0d02162c2f89205042619e42c18e9b08f60b1a014c01727c6071c38c85bb0b7e00a491580dd241e069406c93ff000a02fc48180b500c619242304063802e00a40e3920f12060374060922b27fe16fc9f1930d1436166c903855900c64bf404093670589018e00b80d9016a071c06e8005027a4ffc07e8c808053005c90285f127c64c340e386b3033e080c2c68235010600a405380b7015e098c068800509a20fc42fb80e10a36018c02a81cf0a7a00fc0ed875f08fa13643f8845f090610cc6b68d9f06aa36d2031c19f0be2005c9f186b30b1a08d401480af04c600149028213038e225c1614029802e48142dd8d410d0a027403180290d31018e00b94671a82018c9fe85830e321a2c2684213802e1c640ea84d10c221414047419f802e4f8c35985bf038e0eec2cd8559033e084c05b80b5015e098c068806b010223d416142138b7e166c00b93e30d664ff497e8017010216ec38c91c5074648140fec8550d31067e2df859b0ab2286c00b93e30d66481498681c7033e029c05a80af01a2023c37281fd06421c0c93341fd8b3615641dd88df07ee292424a8702833f16fc2cd8559002e4f8c3598d410b064ff402c80bf0dca45b40fe808114362f74156833b033d07f631282e880d74a8446f401780d61204326801703fa02d40578303093507f6240806b03fa005c930878e83fb17cc03584810c9a005c10992a124ce01ac240864d0e2a005c10985f527fa07f417545f380d6084c2f9812527fe499c9fe45f3890201ac00b88a089cf3ffc73d821b1eb9126e17393f107ed0846467821085c3397410d8f3e802f120424d806b06a216ec170801704c2472c05781d5016a0fdc2df886b04261bf4174449b95b601aa170c71503aa17c427340178b7e01ac0ea85bb10d60b842f984810936183400b45f38b7e07542dd886b06a217c42f9861127fa13442ae82e88f473cfc52c90228e9708748204625855e29242e442e180d60b7c8cd82e10b7e07542dd886b055e29242e48213259a0362109c06b0602084a2abd3fd151e5182276c6fb0aad084e03585bb0b7e189405a80af04c6084c00284d110d607d4276462580d6241c06c862514f21a140fa84d127fa438a342c90701b24e44312c5bf0b761acc9fe82e305d207544354607a7e213b21f4d1bd04810e16461902283f7230c0fd83e91d3d01ae0358480841b242411c40ed85e22dd205cc2f116f501ae03580810b2a29e42df860680d71704076820d233602e4a2e801b0aba472c12e91cd00d6020450d859b055a1504162420d817217c4106430f800a204c195420d80d6215410640f981f206ca106c20d017203b4130826322ce01ac05b8081061e4e1c8de8385151a136c3a59039204e0f6481f430f8be64712106c0b922ce01ac04087d5061e08345b6430f810202e407691670faa17cc03580b707ea4d2431287a320da4e1c1f283d909b640e2035c0ed061e01aa25bc8e723be2bca035c0b90b22162c38a80ed010216ec2f88263000a0fbc03581a50fdd108630882c480d702e407691bd04c601ac06980b7116a4e1c26d881106aa01ba035c0ed017216ec2c887150be2098c002806b01da034c05c826322ce46f405b8081116a4e1c1c2c83508c62a2425b87d481db03b406c433991a227a2076c7e101da2152106c4171705067e132819f0b9103b605c8385000a16ec2f885f3269216fc076919b067201ac09984db041a118c5bf420d96fe10845404207800e081c1068cf085df0bdc1778a088a4322ec0034385865e02e407680810be64d242c187e1070a464c8e28b6d0e521fac41f890d0d0a22b4a4488b9082e15ca1c2c081017216ec2df85f10be61f84076919b26920ce41c2883f0676160c197834711060cbc29088ef1152) (q (ReplayFast.packedGroup 6 0x3c5c1d580f907ee04142ca43ab801e0104653843e847b3d0c20b92c3159d082e00780170082329c221409182fe003c06992670e06003c933805b00be005c0208ca717ba024435886810cf207148d74091802e3fc404881c518023e2c59f88b081233fc405b801705da19ec0488b3f0416005c05383e5197a2f6c54b82730e1608f49d88155171905fe00792410866003c00b859d24ce017c0208ca702fe0eac42a903308870a2c21fc26123610eae0078041194e3fe423e417f801e499c00b80d30b3a10cc240805b0082329c1848853016e017c1308263236205fc1458501075611fc37187131492118a219c00f2482003c00b859d01a6499c381805f1fe211142198fc51f960f941ec8fcf1f9216b46a14433801e499c02d8041194e0c244298481001e499c02f80d302fe01bc2809487270d05fe00780d324ce1c0c02f8bdd08fa110c3014015800a05fc00a442785da071417743ed811e03d207cd499051e0a244ff40f581ea03e21f1c6f10dce1a0a1e7c21d14b10efe1cc83d687471c3c34143998b62219a19cc4a90e4d0c8e245843e863f42b41f08ecc863b3ac41f1907c844f089c10c8f5e850f070c96442579d720f8484b41f7a11217bc85540c798ae4d5c2ee841e81233f94799900323ba3ba2035c4270d860012014c631084d00963a58f3e803b0714014400fa522005c012801d00d6024496680c703ee095c2cd853f1a6a166433e8679001e172413282c5063e1ca212bc28b008a119412b427b8b86212212bc575206507de9fe81c481470a34563409181860074012801701460a1c8f2825f03ed007600b92cd003a17cc0488545037e09ec00785c904ca0ef412b86930d7a13ac23e427b8a8a0e8c1a48638812317cc0638017004a01ac145859d008a4b3404885c9125e215481940918b3a11941458bdd00da0e8c1a4834701223fe447a91ae818f009400e8017194e482c98e80430a3a0c8424782ca810f00fc2c8402d897e2a72012c02d06064b3400b84b1004a047438780c7263a021a063cbdd259a0d4c0638a4723ca010c12f83390591009600b802d09620c0c0358bdd259a007401281c728ce1e2c784931d051606d41cc81d704f6003c13285c90b5e1714a1a885f063e0c8c46c427b85760e8c23a91730b2a0de444f41d78832102c57f41b58b36007a012c017005a12c4176806b008a4b340eb828b159e105c386827b04ca17242d7801f004a16dc1df81b502aa47641fb89db097e13dc40b87db07da3c5c0b083aa804b0a2c567841706064c741768bdd259a01b41cc856102020b2418e91d9004909ee5678417065e0d1c1fb84bf23bd075e00b802d06062f7456180c30b8a144c8be91b104be093c2ea916111e900b696685f5005902461fb81d7012227bc13d8b208653132434485d683af0fdc2198091851a2b444f08acd17322b4a016c73127fa3a6c035804528ae160c00b859d17ba4b3400e806d061217cc14583cf073212040e38d4108f604f4016832903ae0af43af8dad0ed6037c048432986521722048c309059a0bb419782af0e3a23042058f170122317c0f59010879f007400b8cab1012147419083cf281517ce06185d39a821202230c6d7249d028e2d480a2879f0af42478308836b0aec1588cab0be60992043c34908c101ae966801700e61e2c2d6806b0c1a021c39380a39dc20474a36856c810f183403593fd0b064b34039872317ba005c02f84dd1e62021c02180a306921a443ad86330e1e1b32051cf310b5a4d2ca368517059646bc12f91e5036901ae9fe8583259a01cc3c58e9b1b06070ca3385ad002e183418183cf0e4e3b8408e8ff128da174c05182b100d5174e15d85d2879f4b34039878b0c1a0bb49fe85831d36360c0e194670e462f7400b805f1e62021c02184b10cfe217c1e7869109222e5403584191179183696680730beb44543c5452fa1be1c9c96186eb0a5d15d62ba92e28be72dbc2c645ef87c23b2a2eac3bd0b8a509416445d18f92445a05dc0bb0b22075a051c26500e6437c05185b70ba21cd42e445d386920d1c03545d1963e4b0a2dfc5bd10d616ea1fbc3f7051e2942048c0911d1e0f847ca45bb823a1d6a247c3510a8a0ef435e86b510d6047436c4443891e110a18ec31d10620ab22bec64d033d112602d805d038a30049714429a20a10a430142f985f211244f742f985f215f22cdc51d0a2a16622caced528f1164601b803b1d010f3e37983cf1db116362db873526a1162e3758619095115d61468ac505e227822b0cacf0e1a45eca4c41f797ba4b34653804305860b2c31681f68aaf279c1788ad6861f13044ec402594a22b3c012870d061d0ce65aa931d24361d52177c2ef067107de1328b5503ee4c7490d82ac83ef099414e81f70b9114ae586833714b50f3e9ae855f08ce0f3a291c9d3152e1f4455f4461801e0474523846110bd148633586750eba51b2282cfc51dca113c7e644d18b5e51b2012ced5004912c631982bd0779127e54383331565125633b866c8417082c7f544898952101a02bc0570335118634985c888972b0c22591e488930bec590444591da526a219c3f7066e2d641448b2287ef29441448a7486530a7419486e914910c86289851d1a69082e7b6820b1e5d09ee3838321162107de0fb827a877b51b42d782648777149450343a38a4a145c69a430fa366) (ReplayFast.packedGroup 6 0x28c3b7800e808b0114051830b860e003a022c11d008a16f42e180a309021c4c007822f24020d2c36586b908fa00142b484eb09f2160c30a8560860b059c146896c808b028c007830701460114240800f01460c1408e81a4860b028c10181c700be06c402a8cf1108a0d243af80050b06357c06f80a704c202bc23b800d011e34fc28d82bf1ab635b46bb830d0cc50116051805f0b860114101822f0902082c0e381a50de206c402a8349000a160c05380af08ee00340e7808f0a3607f415f8a59007e102464b860d0a960f642b88df6834b1c4c02f81a504c61aeca33886e834b16f42e18005034a0d2a105c04514ba4acc1c541a58d721b04275855f26ad028e051820b1c96123c05182170415028e0518681014614fc0d284870b2e355c00f85590eb60d2c24040a381b202dc1318261041639946c888251c82033c2ab83050cf63f9c2ed8e3d03b21d7c3ba80a30726118c42e830b151a071c8aa8c9709ae18c4308907e8147033c94980a28aaf082c6c885570726516c42e4557841603641308d91019e16f424081a527fe4a4c0e3871310ba360c98585630c51028e8b280a280f300c403c4513819e3312247c55b0d024f3a109c6fb2559033e8e48212819748bc06580cf0739084e10994810a264c7a105c20b0d02155c1058681091e1c4c1058d570a7e165c2ac930b034a1d6a2b0c0a727b60032107c20f040a38ba2abc487003d12c635a86bd0e91123e105876f23dd10365928b1d098229921fbc75b0bdd082e915820a85132f8c1468b4284171034144820b05da0364130823b1c7a071c05b91b107260a2c2478af50d0e103c42e83f6881b1034144820b0962071c1c991b689cf1c2412d44b1881a0a2410581c703c2001c180839325261d1204fc18b22c6027a206d14504150a261a4800504161c4c985840d034a0a22247c28b13ca2bd42b08ac8881b0d24105823b000a1c4c2de85c3060e4c2c0f08007075a11f2105c20b04c203621d6c5bb0d8212c2182c23b060a3312151c2a30b91082e17680d9016e0eb426d820b0ede123c59f840d259e1f7468880cc891f123c2cc84e684172f0c5e2841b04150eb694980d9016e098c2e1811d22ca112c2ab876f05163ccc8008e4d04460eb22abc6850aae1c9c139c27308362ee2105cbc91786082c3214685847638f459f4495872612543e0417b8d6a1af4317817a8aaf1ffc7f3417f9486155c0bf43f79e5a3f7c7238fd70d92014469242898b7e16ec338830881470fdc19880a31c6e0a2459a40a3851e028a341cb57187919fe233844084274724a40821325b20a02204c4f90812186233bc67723b63ffa33bcb031d2a0f9474c467583c2001a336d3811e6640041118e4c8c93296479940cd97c60cdc54c40c981920332030c061080d18c647288c682f7077c27c417582f605d40d946298d721d6c2af85e28c4b15643ad4623869e081c02a8a5919f516fe1a885c30b7d184630883b1076639e2308d0ab076a39da306c5f500a90f7684083dd1d6917d6703844d1bfd17ce00285c308121b322f7c0050b861b34375882c887710ec1e945db871e14ec29b90948bab183c8bb45b1898a130c53345998986131454e417f948605fa2c8caad066e30622b0c1bd0b9a20f22abc4ab098a2ae227bc6e90dde13aa25bc0391d1112c637486ef0de213aa250c78d2699013602684da892f125c250449f864a118a247c687096d0eb690b88b2874b0e941d68e28874b0e941d98e2a88ff001c6dc928719f511ee7268f3320021e0c7f24465858a34841654219843208947174449838e035a174d48105d10fd652c9012872b3ccc726821f1f9505be0b783f5072a388a221c72907dd0ba67fc839b1b9e158c17444338db64f6a213c6290a0e188a0a6c14d23410f4e0de94388757410472e82231e7d0e160329206863b01dc72241fb83f60e1211ed43906c61c1c61d42119b620ec46dc417382e60e82105cbc9066e2a42103c49f066e0cc45d0419b9db63d3209cc211111204e418e418d8eba007a0bfc18d155905f60a983d282f317342e58a6c82ef0f9c46b4173a2a2157a09cc3eb1d7901360be81790365003e007926700be013437a872706a20d4c00b8139051605cc10381d70aea366a0b9c017009a0d4c09c800f24ce0a2c02f86f50e4e0d4405383090cb249040038055011e00340e7853d05ae0de415f82050eca075c4198d852646381a09cc00f24ce017c02686f50e4e0d4400b8d690272081c6ae8f8b25c6104c2ab4139809a003c933805f1aca35a41a883090cb2490467880a700aa023c00683a5007e356c15f8d770bfe449c794844d1ae2454c6b6404d809a003c06992670e0605cc47a4091882e10648f4405b882e3baa026c00f248205fc00780d324ce1c0c00b804d0d621a0433c800f0082329c933805b0039013600780d324ce1c0c048817f0e2e14040bb84a30276016c02f804d01a2005c0208ca7014e01b410581c5180204e47f8819720661124213823d03ae0de478b90891f1200ec29b8e75051a066a09ccf8b13ca295c09c8aee847b100c39385d91a85082e0bf800f012219c433d80d324ce1c0c38b850102ee2f7400b830304c2098c3ae85bb0b8a0b2426c85170bb502460bf800f24ce016c0208ca717ba02443408679038a005c35891ae8123003c933805f0122082c05b8017047a))))) (q (q (q (ReplayFast.packedGroup 6 0x44d42b9868913ed08a61328347002e0cec1a482291052293a114c01704522d7c13c8a7e8453005c17889ff142a28c44ee80bd0451089e0d9801704ca0cbc1a39317044e0bc44fc913513a9089e594913514f506ce00b896305e206cc20891068367005c4b182f10365073e00780630222160c2c9858f002e074c24a86470fca0eea0d9d1e9044e2da20bfc5830b1e19a4339888d0b260baa088c0630cf2044407f800f00c6007c11a81b3015e05fa0d9c48901a2034c0078085014e10cc32c8055039e023c7038d85007e1e6430683c482ff034c06880a7001a12b4163411181a2458207fc0630cf20a9c053800f010603fc08884ff001a00541e44111801e021403182a701fe163c069935f010600ac131800481ff0a9c06980a7018a0fb400780c501060a9c0698021014e0bd403180850b26009c1eb87270ade0fcc26e841f02fe051c08880fe82ff018c33e800f010603140698021004e029c17a8659003e08d40d986ed00aa186428c83cb09aa05fa0d9c00f0106034c013808503660e6446243d78dde133c2c542a7801e018c2c9801f08de19e41eb802709521bbc23c8439054e162a1ebc00f00c6160c23780270042107c24385250eae1a541eb4529859e072a243c583083e14642da875688df003c031858f0b260bac1f8838909e2160c00b87e50b890bae002852902a7005c69a406b800a0cbc0b385cd0bd5018e240801f801e08cc031801f28ce054c2c785930e2e19bc2c191b1002e1d74035818c82a7007c0318017090e005c132853f0b8a1b2c1a5401f815e003c11a8017003e0fc40ea864f0cf20054163401f804e034405381c7001e020c0428235002e490417a80b704c6007c2de834b149a51a200fc53f038e005c00f83932696121c0a987171995018e130800f03a602642c181c7229a519c01081d3002e14fc12f82eb0b92018c2ac846f0725018e2d7825f03a621e4031446f8eb60d2a04cc085027a0fc404c8d40831714fc407406788de019a030ccc500c208020bac5c10145044e0e1818b0222044c0ba4563802e288c20d8a208ac303642abc0170a8f4904051420b802e082a095c5470145019e033812a8a632ddc60d864b147512767998e4d200228ac7f74489802e09ca0dac46b10e9024e2ce859b012614fc77081b509e21d6a0bac1830eee05d2107c20f1c7506ae28a848882ff001c37681ab093a05fc6d08d8b1c163864167879084f71b1413d41a5a5aa507c0d2452f9dee408c227903c8a5b1e2488244c1912a0902200c4c114f90e568da9269095101ae2f1806a85cf2a6420d8a9685c30b8c1738565236d089e2098b7080b7016c59f42218ba221120fbd00108023fba0bbc17703ed08661ca821905c100961108227004908868008f3304423f2a290c1df0401018e010806304b51196920826485470a8c79d901b043a3f0a1eecc6308c90eae2de880c82ef05dc1ee422b875608ac73e82211c5d08ae115821f1ebd01f6397800900f9146e29087c084f716f4360827a877b0f0c1de43a5874a3d4a139cf4304e505ee0e8817a837f005c0df415f8296057a27bc3030af9041e29d8106850f02dc14344998602003a24bc1d50fd112560e98860891f005c4de447f802e271a239c0171199111e00b8984886f005c4a94409802e2272203c01712d9100e00b899687f7005c47943f78dfe275a17ac0270a3504be17a812e87eb0d4429643bd8c9a21fa1d0c1d1104d06260c484f884530cc4114439f800a13e21c7c6f107f5055e1a89208816302c40ab430d9eba42e47648a3321650a8e1fa8f3a84ff1dc420185dd0741082e90280a283b307bc24c40a381460114077c235001d0116051800f01de0af400282bf008a0764053800d0929076607782bd008a0ef20d8c5db071e3d442998f4e81df06c412f826301de028c185822f008a46c488a946e836303bc37a80a30362001404180d303b2082c16441b18146099400280ef061606c4022827f28de02140418e9b0a5e515a13fc27f0ba503be02285090266011428480ef01460c2c11781b1010a291c04187270546098c15793fd0a12120423e81c71a821f3405f813d0f1610dc26c813885470b2424081c70416350405f82a30279082e05380d108ee003407a40ef857600140518043061606c4022872702661e64240847d022a1fe41f9847301de1e2c37186e928664c2a02bc03700ad03260648406836301140d885a928da06c402280a3001e14241838a5d001e02141ff8f310dea08bc02f820b061a445413180af01a6133c164430d801e01cc0ecc0af114906c602281d90146151402f81b084230cdca2180cc83b3028c022800f03b211bc233822f148e080c02f83930a120e7c062830d038e519c20281b10266029c1308263192e0f242988a8d090603842748055039e00fc0ed875f0fe208446bb8d6d089a111a108c05507ee08441bc820687ef21cc144862308fe187c6dd415382a6125a0ecc39326ad06c61c9934b0ee506965e28579178d011608e80a30616028c007822f01061204022834b0d961b1423e800507ee15a42c184f90c2a11da022c481038e028c0078203008a1a840d281b1000e0154074834b03fa036c3628c9708fa029c1308467039e07643af87650eea20cc20483b11aea37dc3c38d54881317d47038f5b1bfd0fde38985bd0b860fdc27b847c861b) (ReplayFast.packedGroup 6 0x7c2de800504ca49040518fc51e5639146ae853d031621b42ae8f6882f717f462e407d80761f8c99d807d0ecd03c600b80f082eb0854452416b892a46da0afc3c303bd05562578228828b1944445412b869a057a00cc0170031049e88e823c8167070c05940f18032112a034c1550d3a4f7a032c90d002e01a4144812b00ca50eca22941d288101a600b8349028a019400b828b00d2170c9208175013101a600b80b5051603c40348305003e020c1a48017003216fc105846f07ba08e2078c069002e0a2c1828065069208d400c85c304ca02bc92081750596229404c4069802e01a4a208017008a1314a224069802e0a2c0328069057e18dc04c801f02f60b9204cc017013101a600b812b008a5114a2081050d8a34741a48f0106aa028c77d406580ca1c3c00b83050516049c183834900d20b2c0e980f1042a02d405788a50842090411b82a50731049e3198065802e0a24032942f02d6186c0938275025505ae00b828900ca50bc25e8127025606f4182828b060e08441a3833b047e2e3c54c8689027e096c13c931702d60a4c9fe80d484f312f42eb425b802e029c05a80af03be4c5c93f8490847f106c1468a6b02da2cc2108c01705160c1c03482cb01e20aac9ed81d3802e0512093c017065e049c05b814580320992093c01704220a22032c145002e049c00f828b0b1e071c11b81d3016a02bc949806483bf1934263406583c2001c3a2806509ed074e0f08007003e1c5c0e38017108e1d14326818c828b1a04093c01705160c1c093412b93f20a3451141278e2e005c1458241010608e444281e1000e005c28d40db86023132058c43508f1027e2d9823e81334b7c120401984c2036412f801903be003c9488085011b028ca344019808a097c00c80c306a6070c0e98261289a094400783f10db6051200cc1df0b5e006412f85c5025620eca264019824e007c13081c303be16bc0e9837f0032097c04f84fb0b8a0e4c09582c5001e02c4a338e9b0b0601743a2809901e6221413c847c803309840e185af08f200641c1808d017e036a046c1d3024e13cc0078261038616bc12f83f104b60234078845c824f16bc0088043050e096a00cc1c30032030409384e68707097c13081c30b5e134c04f41df8b5e15142e285450b5e074c35e81df07de149c1c181e1077216cc1309114870713442a28383003e0b120efc6bd0d6a134400f81df25220b12268c4d10a8a1af435a8261226616bc0e981bf09d60a9a162c0a305c90a960bd855d058a0a9427c44ad8952107a248d46321462f6a247c203001d0f5e2ae83d6805b00b426484bd152d00b60168bde882b14fc6ab85970c4a0e4a171c2150019049609282e2842b098c10a91bf002e029c04783ec842b12b4248806b057e1354378841505820854003834f016e118c21991bb19f6215c2478c728923135415f8da3016e46ec02a843309220ed463844d5895a19e420844ad800e078425682bf003e08da256c2bf095912c600f8432895b4f0c003443381a60344219867505c908ce2a282330961116e9f485410c16116a24ac0c301fd032e06592c28923001c67c8c71091f03a4436448b8ac20902243c5390c4d108608e842088df05448b24443899220e221dc67108f908b62fe8778836701dc0de870b0af608b40d9427384e615740b7421f843e224a03fc223029e04c403f44398a8220ba208c0170b39102629d8031043e076a03fd10d00fd0fce021879887db028c16243d78d02464a1e5ca17220a144a1e2c48b0b6d0cd6117800e85d704fc055416d8d120cd42b941478a8219e417587fa808b48042e083c9078a481418d8045069a00140a3816d04f612021e4c00f078b02dc06c43bda30e4a021ccc02b03e60ab218dc0b705eb007c06c42eb8d7e1adc50f844285d3150c8c542e58472003a153c63308f909e6174860284e7080c00786d0846b1b9c37686cc84671c442a086b50b7217c44058442841f083c895422982824742014c1e1000e074401441f7804a07da113c1810865078e34b83bc839f21ec346868f0a3221f20d9c28f05ee0d8a0b9c7170e7a0d44202930b0e4e124450b8173125e0c6c17241af8236520a0bfc2fb087505e665e8bda8223003c06c40ff801e0372035c35110a9018e3cf90ba803f003c04280630b26436400f4057865e099200fc00f00c6007c11982350406005c07f91fb022205fc035817904e6410c7e5902f1f023cfc752853b051a155402b417980d6003c11a806301fe04440bf8085002e05e40d78a310812288c9b8832f026651a20d7c017001e08d403180ff02224ff4035870d00da08cc00f817f038a160c74d81b3039e06bc1a38112839f148c93b8a7e8367005c007823500c603fc08893fd00d61c340368233003e05fc0e285830b1e080c8d9939f036619bc33e81cf170a301c3e99276839f0d242dd85f2836709cc3d1417980d6018c0078235046604449fe81c50b06164c2c7801f00da005c2478b81149604640de866f026e04cc3f28743157e30f43d7934080d7003c11a8233003e018c07f811127fa07142b58017039e46c403591e900d606cc132832f03c622644fe8133226a276c0bc41e385e206f45b88b2f0b9617aa035c1b3044e08a4132806b05e2206c0f185cd165501ae19781c100d60cec1a4813302f244d413c8a0082f305e42f589d084f3)) (q (ReplayFast.packedGroup 6 0x3ca2680f10132005c06b8a3b05ee2e5206bc08101da0a3c06b8a3f13b20cdc0ff40d781da0bdc68840998132005c60b8a390b220a3c17b84db01023f7419d80d681e3003c8a240ed80aa005c5658b0913d2030c38581bd001e513452d80ed01e22c1c908844915f6029c1408b0d099248549098b050f862b92078c0c3001e51340768a5b13d206f400b8b090e16106c25f94a7102e208442087b506be0bbc1408b0d055205b4582858915c903b652d852b06622fe45724099838206f451c405581320154197815b0186243410381d318ca02bc05a80b928d2079c118848a817318dc317829e80ab0264140890d013209f400b816700aa02e44388b94817302640b38055121a276c128827d01e203b4095814505e2100405c4145861e28fa095c70b09ea205c420812b147e27641fb8a108257205c42082f1017229f44d98b5c81db03b451c40f1921a276c12880d7121a020206bc70b28c61ecc3d6881d108211c45568c1913662e6a02ac90d04a209f400b80d70a6201540788a3f13b20ca450840f1837a518c3d787ad109a2104078812b03ca29f45ae844316f504ae5488b87179213240b840f1973e2ac42218c1e81af030c0e3830701e2094c06b824f01ea0a5c0f88a468133005c0b389fb169e1c2c04c818d0256058c5a68717060e07bc23a824104722d24036808302362214919866b0c6a0bc4596814503ea0b8c14c41638256005c0c6809913f62d3c4868a6f1676107493182f1165a21f41028b5302da2cca095c0170256063404c832f121a0c1c53781d3048212c419b8215191504ae0958163169904ae0c68717075a04ac0c68167066e0c6a0b1c12b065e063432c8099002e2d3c20d890d060e3c740e981630472490466281f6825727ec0de8017169e479c3d9881d068e2d340ff85870c8a29bc5a9812b16950d1e4fd81bd002e2d3c8f387b1106e2cec20c85ed0b962d14a3382631fb50c6e0f78b52831b2d4400b8b4f167615dc4fd818d05f602641059040831b2cec00b8419169d026600f8561003e059c18d8b4d031a1c4c900834903de074c05a94690c6e02620c6c31b169a27ec5a9834705f62d441788b2d0c9a1c5c00b818c868f005c5a7801f24222d142e5856b0e162434537840f18f64d0218dc31b16a60d1c59d8017169e107447d83ad921a29ba1a3c9fb002e2d3c17d82f116a22cb459d87a1102e2104486820514de0fdc599431b93f6059c18d82fb05e22d44596858f0b2619341a3431b8ad6005c5a789fb06360d240e9841b016a51a430d8633077a2d421d5c01f0ac10e6600c91c885030064604427d818607b41809393148e0a0400f827c84671b1c0028232870b39348018ee91e663ff429d8326800300049d043838002232a119c00104650e060008414844f000411341478002051a089c0010225024e0008092836b00040da437f800213021b4c0010a350d4e00085d486a300041d6404d800201321a7c00107090636000818c869b00041df40f5800203d2059c00101650d1e00087e4865700042dd432380021b0a182c00109d50c0e00085a685e700042af41878002061a171c0010eb90b760008d1a859700043a9409580020252164c0010c1d0b1e0008744858b00046c142c1800213a2155c0010e510a9600087048543000437b429980020ff214bc0010db50a5600086d884ff000438886910e51091e50d87fa828b11d43268717038e3664062817304fe091c98586eb0bb2177493483230c820514254428ba5f61e5c402874724460ebc9014289837a28ba137c48523c909a6000875684cb05d400741d984620f5a008c01100420762128c33b02b5093e00b85e10b6609f400f823882b7030c333815a81af094433383f101ae09f405a81d881e3479493480f083e307c443142158692511a0ecc1d90541084e05784c683cf0004002817501a2034c0f34205860e0cec0b141ef80020c1c319811d0b7a170c1d5858f1091063e0008467031d07a6101800f1c79079e1f880f50591075e9c391c900c90596133806482c70014326892f17ce3e7c0fa86350c5a21da0adc24f050a0a040f786eb17b2056c1954153a626210c42c81010f3a241416340e983ae443a047d0010aa23fba02aca3d05f60bcc504403580021b1428d400d8702145c99b40078eda35f2000d205001a001c05180010ad60b72003c0010ad6001c0f082e52265000601a800d000201541a7835304ca4d4435340358002023c144801707d9003605382e2800300d4006800080d7005c051400d801a015435385ad0a7e054a01ac001042a007c899400180020b04000800703c20aec11c8da307c601aa000c00700aa35d468a82d70eca20cc3b3873b0ebe037c3b58775040a03a4672828b007231641a3834902c6387422c803504be3554045826903d2092c00480530002142c28785a30b4a34040db81e70d56084c3134163800e35d468a820518b207841a8861b056e0af46c682391b460394167829502ca0a645298ae104de18040b1835927dd0a2e1718cb885130b8c14b42798c164cda13ac4670dbd096e38588f68493005c4f7423f88ce0c8c010843c846b116411a423d82c23a6211ac53901ca17fc1244229818a071c07f4211860607120c5c019003e16f429f800504ca4904051818b046e15742cb84f106d21f920c5c53f0d5a3b8452380650032) (ReplayFast.packedGroup 6 0x4ae7998fe5108a1d9c0a6812b03d505368008fcb0e5e3ccc0808e4d048203ec10b847b02621dfc10492e51fde3dcc233823f029907ae7998fe5108a1d9441981eb200604040fb8659043e4b9422793691ff9087e32c8fe5108a1d7c3f8853d14b23fc49ae93571ffa117c07393bd085a17a425985f726ce3ffa0fbcf331fca21143b28833200207ac80187610e421d7c3f8853d03ee4d749ab8ffd08be039c227842d0bd2340428684b30b023ffc2f2803483d740047e58fe51e6614f432f822d08b207dc7fe935d08f504ae8008fcb1e663f944228765106614f401e854b03d6400c32f812b08b2109c2f286a1072507ae0f5856705c907ae28f90011e663f9442287670f7e04040fb8fef0cb234149b392e482ff07ac7b98fbf05da03941018e4d0262090479980170aba05fc7f2853d2676116421c9002843b392c9bb8fee82ff07ac7b982ed0482157400b8f331c9a04042a1903503e2196480183850a7601ec0bf8fee83d70bb40f082371f7e0b3c0f082ed01ca080c11c8f330076072c801932f059e3f94422875f0ed6037c0f5874f1fde16847fe421185760012103c53f03b5063635c86c1040e062c36580050b7a170c13d818d0655081e155801f03fd0636377886b029e017442a418b83161b2c002827b0b8616f41a8847c83171b0435c82ab0a7e076c0c686cb04d217c40c5418d8d821ae410382110a7e0632108c5c30b7a1b2c00286c10d721b143509205206622dc17992bb26ba4d5c686839f08be0c142fb888f07fe084490084fd1f0a05143eb821d043e40a481590250a66039c3f6842e843f0ec454f421d8fae05148219023207a121c3e3878084231204103c6cb000a09ec00f86c10d720aac0ffc0ad01b107ce5b5841b16d107961f880d101e9075e212856c8093012451a862b077507062ae8e38837f3cac7e2850514b106ce2ae81f0833b147428a81da831b0aac0ed417f80a201b41c393050b260df47254171942e08da0b3c21d0a6e23520a2cef7028a481477841459dca05c471083b3028a17941bb8ed102ce29641f383d907ca39fc77a8efb0b5a34ac52687d6828b3b4401f853d1dca05c471083b302ce05143b1878502cb059414841719dee4a44778801f1dfa0ec41f383d91dca39fc77a826103ad008e0118cb482cf086c1128ed082c7046c9d2412583e604920a7c01923c901f6299822300f903ee7e58e4d1dd23f9410f8ffc813f17840678a5d013d03262b08236815b005c0718e3880bb08e4120805d0a41000e001913c811b000c2cf407f80064c6a02bc0030339008e0018724802b000c3ac400b892e126a001c003015a008c004c5410ab60792001c00305a20db400a817f06e20ed418a8057068201b4005822b0046002416d827900fe0dd2004c08d06ea00244228d230319015e0d9801500460c541b6867b04460ed402b8375011a0b6c3058a5908aa4d9c1b24057857e008a00ac0c9002a0dbc0118057015a0b6c33d846708f902b600182d080af000c16880570046017c18a9267057e08bc1ba837306ae06fc69182d6802b0d041b7805706da0324001802305a20c5400a8375029e1d7c3f881bf05b6119c13a8c5701ee03ec16e401580ae003c00a84b1015a05d2064c02301924cbc1b840c980ae008c9878c76811b113c6bc885a80930124363808d000a129a024c50907260122046c2330d6a0a82024c4a70a824f3c0b883ee8007008c2a2800305b605fc1b88049074e058c1b64049811a0dbc024871f1056015c020802300060b6c0bf8371070e138426f816306da1544247915f0cb24d640648bc303fa2f02064c0230c16015c9ac93670d8e0d9400283df08aa0c441ba809b0f1603cc25480c882c7058c011408d8046000c16d808d06da058e33c823326b102360bf837102c61f2c3b486c9062901260bf8371004602340b381c08007015c00180490fee008a001c00306e107c62a081e58cf2076e00b85968007000c22781db03ca0632004c0090045076e011837500130ae41a2400380061ee438f81da8007008c27284e109c607946ac818d085a10ac00180090a0e14341bd839707521f2c3b481f118c20ae463741f186ea008c00782b90406211467b41e58fe61f140edc16703b6007c1b641db82c60dba0e0c3571bd60db20dfc44f1ab1015e18981b30046151402b86c507c20c4400b934a80af06cc1bb80568367008c68e8370831b18140758c0a830701143fc417f9a3a008a0b8c5ab0541023627284e31dc500e6164835322fe11a4246829480474814011836d011a0bd2011c023011a0c4c1b882d307c20c4401c806b068205c41688057197e08fc16d41538992054a02bc31306ca0fac1b84023811a0b4c1b8802308a60d92011c313089a008c19682db07c20f141884023889a116402b802306ea0b6c0c183f301b1015e121805682e30e9c0d3910918cd02361318261016a02dc00b84650119059e1d38c6682c71394271805107520e420a2c21b03b5038e00f80170a7e490405182370aba038c9e781bf04d104ae32f936d193d03c63758a410ee103b6181839c81331654133809881af136c7e7405581322cec04c8055002e165407689fb169e035c5a88579083205fa06bc09900aa005c2ca80ed13f60bdc5a783d30f5e1d0c0de8b3b00ee06cc09b828903c2045c1088b2c81330a0407680c300aa))) (q (q (ReplayFast.packedGroup 6 0x184c50d87bb04d1002e011800b1dd2014c006900308b2017a006c0211c9a40047998ee900121b243b3860b04ea004c3fb814d02ba4b92005d001001200847268f330cda00c40338fcb00163f94025800d1fde0ebc012865f26d5019e0108067008e0362033c2bf200640047998537004219b400480f30046393415d82b1022a3f6c7df80450d9217fc3b2883300a6119c03386210d4a1a8c0379205042d01be36487610e420d6c281854d0a9e0232033c6590c3e1b72029c021093900963fb90028047008c7748025237e008423d402580463ba49a18025006b0024010803500a6392a01acfe500423ccc10c8a58804b00840118ee926863f9400486811e660094725923a804b286c99b40238042393401281311f96008c34080350ab6081a01ac021004607dc8de80d88047008424e80351f7e002423390010042393401281311f963ccc0118537106611f432c867b2646400a01ac67f001100960108e4d005e002401187391e660094801810b01ca3efc0339001006a19fc7f7406780ce00240108e4d005e008c39c810b01ca3efc07089e90c2e075410782190aba0b7c15783ef055a459c12c84a080cf0084726802f00461ce4012810b01ca3efc80180090cfe3ccc0108e4d1fde00d480085431fca392c8ee4035875e01f2012cf3300461ce40108e4d005e042c08480e51f7e0acc10c8035056e3f947ed930f0479008e3de8765001200847268f330046400c30580250a921b2480086790b0a167431c801303e209fc5934025804239347f2885b03f2009480040239e661ef43b280211c9a00bc00487e30cda083c10c868105d23f940d3807b1c9500267fe80211c9a002480185fd1e6600c429d80231dd2039c22880670ebe1d9c3b287f10e7620cc218810d1eb6120c0ac84b50d4213647ff406780463ba479980092006008472684090fc63f2c101866d041e1a0417481ea804700847268f33004640043648023200200248018ffd004239343b387bf237e33047f240238042393479980310012400c7fe93431fca11340338fbf01d6008c7b9820f020e072c3af82cf0fe23f2c99886812719008e7fe800920064d0c7f2844d26863f940108f330a7e076410c8a591c96005c01140679ffa002480193431fca11349a18fe51e6600841588219007b29647258017007900260048fcb1ffa0084799821900ce3ba403793431fca0ae47df88450ebe037c3a782cf03663dca037c00b23763f92033c0211e660024080920501f500260048ffd057e3ba4227805fa40a3f92004c0210012083c0d9866c8013002477491bb009e3f92004cffd01ce0084726802f00be3f2c098810b0e6e1ce43958765001240043648f32801300848e18009043a393202fcffd009e3f9402f91c32001017e0278fe51e6614dc9de930f0411013e799803586ee008452c847b004b00247254021804a3ba401a848f01de4004799803b252200849488fe5006a00947748459200619ec23e8035091e3ccc0128ee9007603bc80092911fca07743af871f089e3ff419a8f7308be119c7f78ff1222d00d69488fe5003e002a012c043001e007c0129003010600d410892911fca013c279805f08a63ffc15d818127fa044a02fcf33001e007c9488fe5007e40041018020809f3ccc021800f003e009480192911fca00fc800820307e63ff42268020806b007c00591bf1fc9009615f87f71fca002e00580b70016013c1bb843300bd002e027837700be0b9401290011e6600fc7e5867700163fc40478f33002e00d463c8d32809f013c0128377042e3934799853d2221013e726804f00a23dcc7f782411fce0ddc033867700de4afc9c3406786ee017c120802520023ccc01f8377219e019c039823f1ffa008450b844d220a0ae4801406784c606040238fdb252600640c69449093d017e012812b1dd1002e50b846d2902074402f8043018a0064289800b07ea1fe2029cf331fca014c52c807b00ce085c09582391bf63ba2033c5a10a7e005c11b923880a700942d08218807b3f9429f80239c9a156c0f890031e6614f491c81db0cb21a047e58237081201ec3b28ffd1066113466740219fca15ac0118ee90c920ed47f8803d20060084095403d8ad63f940118ee90c92085c7f8853502560c2c1598f331f7e0774072875f1a021fc410480d301a211f40c7845f26623ff2011cfe50c9215ac10b856b1fca008c80182bf0572015479982e504ce29644408ff08047005c2b58fe501463f2c32f877b1fe23ccc7e5856b03ba0b943b2807b106605ec7fe40219c9a0cd42b58f7303d2154c0108fe5007a14e479981dd0ec21c842c085e50145008610f856b03d23dcc7f28459007a393429c8f33001e0774011875f0ece1d940028fdb01be1cec41982351f7e014c0b08e9901a6079401080670129014e9de8d011ffa038430b846722e5008e7f2803f03ba1d9c39d80230f6e0abc7df40238046098c33b40239fca116432e803f03ba1d94419875f01be0bb41b384a3055e3efc07285ff0d52317c14d8d2705aa04fc0db8023242621a402981cc843f15ac0f48e4d093204aa104ce9902c20af47ed41eb8a7e07aa0fbce4b0cb507ae00f8e4d1ffa400c7f2853903d608240fb8e4a8413400c7fe801f1c9a3f9429c81eb1e66113c52c82032316083a0fbc55b03b507ae32c8681064e3f2a024c0170091) (ReplayFast.packedGroup 6 0x2c445848af507f601ac53190c1162e0de4211838d240a0b2c812406f801e0bb412481bd242211d45888b0915ea092408d805915fe03a44868a63020a04d439f874102861d340ca90fd02d101ae08d81bd020a501409a8b230e7e132c400880700a62c5a001cd911fe2003c1018085010601ac8198a7900de196409981970472009c9fe81d301020234166815f01aa022405f82b5056e350404380bb1b5a15b444281b10036276c3af87670eca1be478b87750e6620cc3cd82ff025a00640528851011e143c28685fb0bf20934125828d04da09ac0b3800305d63b2a047d3290c4228342148478811b074c00b8321040101be6c8800f00d629e400b8133032e08e40138e9b03a6120403781c7229a0c841634081802e053c56185df03ad01f619d81d280df12040378d91010a350453c80bf112211f2037c00f1b21017637186e90dde195c0a7805c80cf04740e74061867a24bc14e93f503ea41bc34d81e28003000418b405f8c36062c3664059921a015e02b85b114b6132458640579192015c2628b0709460d2a02bc8c914c2296c25581fd14bd014e0aa86d502c5011e19d829d01b61444092804702a21b4c0cf404f89924d0419b927e8083005c1248a63283a2c8a01ec307042900ee333826e806f00dc0074035892a0b82000c017006a13bc244803b0296011401e8727083e0f340008f9d12ea130c4af400183860c0c25184790002031409180b3008100f627784a3006a00ec0a586eb1bba02c401e40418386061c1e8403d8386122406281b5000100ee00b84ef097e105c1734035882e106c252801717a9002e00b8b2100160a34568803b050200d2005c01716421c2c01e8b1d009e480453281b900160d843d9875100822c2c25184cb1632308c08289f08083002c01e8b1d009e4804532805315ee2c2c2628379240a4152005cb0b007a2c74027920114ca0cc457481b9002e2c843858281008227c4568825b020a17343d5800b000e1df40cc827680a7005c0298b21065e2c2c1a48b2513e206f426184612915014e00b8b21007a2c7457b841304522c0201ec03d009f0f2400b8034807b00f42e08b21009e0a345fc8ad0809f170459083c914ca06ec277803d0082049c3d9881d0f422bda005c11d24362b443d787950f6601044f8834304864bfc8c6833f02760a4c56f82d90232002a020c2ed005e215201fc6550ca2062201ecb0b15d20f2453284bb13e100ee590828d15a2003c62940399032205c3a1874d026a064c0b4403593e22c8457b8b2514ca0cdc0de8035163a103420e91e1051a2b440b6914f15d21f0c58c4035964a2c8457b8337038e106489a849515a100be1a4944f284e19540c44027801e009c176801f14f200d401780af02e900d6176801f14f2034c04180d101ea11da017c3c7004d00ae020809b003e034404180d3006e29e411c802b02ea00bc2db90df006a0b0409180ca805f0f2c017811f050900be017851d0a4a0e840d5817c805f00ac1ea88c50e4e04840c24027801e009c105802e806f034c0ea81e4806b09742c6402f81a6020c068801f0136080c0208a79047200ac0f2817503c20384152802f248200d482090230a5e40f480581450c12448c3af87f126620f3c3b3873b01be00ec087810d0e9e06dc1454035828a182489187630f0a00d48198419142e159ca4083f9052244141338060806b051430491230ec61e140b285e720521cb452c402f8406002492084cd037d009e9208027003e155c54f9028805308bc8d88064804f003c2b59241004e034c1058083206608e40639481083e1f6404b942c804f49040078027005200bc2ab83d91f8900be0079241004e00a4069808301a2005c2b585e707b20f6c2038477052e151c00b8a991446409c0a28263031a041406682a28053005c101800900521e8c81183df096240fc02c818d06d100a6117843f00c9009e00b80270a8e40da013c0d3001e020c06880172482009c0e8822f1f9240842f383cf14462a6423b8105052e0512013c00f002e15ac2a38238804b00a41d1402381020c32010c021007e00dc7584021896e3d2a00dc72709110046061832f02b621cc08e80b903a60eac00881e70915004e3268606801b005c051818c801709c402b40098016006c9a180170012004c8a980730f5216b40c18e0e8017008472680091dd2002c0068fcb02fe11042338fef00a204c479992051fca392c2bf400d804a004c00680170d020e02006cee90042008c801847b001a014a011cfe508b211ea009c0232006004c0058203004a3f94972804e804b470c00d4023a40a004c7748f331ffe115c005820300423f9401e847a8027004c00dc00b0012008411d807b00a5004e01080170026400c33c8541057e40d2009cf3326863f940048fff0016080c0108453006a1a04118847d1ee6117c23380668017002c8e180231fca002400580130036400c2298fff08b23ba4012867d1dc200e2012c4110015006e33c81f1048e2c9c13f859c8027002402f846b0046002c012801301c2009c00d80f301fa1854774802f033a436c7f292e508b2400c22d814680cf3fbc7f28e4b0441017e004844100be038400d80f701e611f4017c0211c9a3ba40178fbf001619e434080d520063f2ca2e8f33043214a47b9405f8012002c8b980170d6100962ad8467266a0e6c00d91730a2e)) (q (ReplayFast.packedGroup 6 0x5c010800900321064005840b015e02dc0538f43154e111c0e3802304ca079400e802584160b0a00ec1b9065e0cec1a48b97180e04fc34487010992013c00e836a8047006400480170832008400580c900865204001855d03fd008600b80190406003c00484170816106456792112941006600c8023000a019406191e52362472401081c7228a350424a88ff0052021405784cf0075008e12f80650186472401082631a8100862448008803b0bb42e34011a5220902004c02300da0364011806d24560024008801d00ca038c010401d802246f400e802300da0e942ad80ac802300747a28009016e008c036866d002249044124011a526019401a8011048100760118025004601b4915802300da005c00e804900a241a4515905b0012006492080cf1cca0192028c0590126419a024c02300da00c200ec02300da00c400e4043a37a122a00ec023002e02dc004806d252600d4920801d06f2026201ac065242e33bc3434023804600d4948801c804700d40118041815e00dc007801f0416098c53c803b84ca0b0a011c20b001e0214247801f06ee0b9401d8023003e000c0078a79001216b404e8d4100ca02042404023803e0b94a409467091e003c042803b1e62008c32c8480804752049fb9467142e074c00480170b5a01740a7832328da01941bc84db00f6008a01dca7900120ddc00b869902721cc40bb8019031a211405283bb0ec21c8401d8545063e197c99c82570a26224450b403b94f20ddc01d84ad2902010201ac20b245639747338355001100c61058241046e1574056402584360022010cee104c214fc14180170d5900760048f4b006a080c00e8031003e034c84480210416408c11c8025000641cc032855103da34cc32c88aa804b00c400f8035041608e453c94810092010c1ca8031003e00d410582390092010c662864d0ace009400e80d300423d2c101908903ba1d9c39981d31d62071c0d181a104be3ec404580ab04aa01348434049841600c401a801f002e027c0a740438062007c01a820b0472285ca408a79003a034c00481d3038e068491a8017198a0e2c4f69105083e224414e90e306920e241e6869f0e360a52018c20b006a090407180d8803b00d491a803101b24ffc94980dd225a02bc162804320460dfc12094090039010e2b080319e96015c00f80091d364ff48a682c500ca000ca40803c803b04f416680e1006a39b47a580430ece1cbc06e80c1006248d4101890320e601440248079211600740e58497201d015e05b802680ab4a4c896837e806b3d2c00b8009001e044473693ff015e02d410d820b204601548a281c701f203fc00e80c1092e00d42ba40558012044405b8f4b001e39b410d8057210e098c00c800d20a2135c034846280871024024908a807b082c17240398c7a287200ece6d02623c1a00ac03d0072080c00e8c1d0e0228ec0de8015178a26644868307155e0cdc9a084c90f5e1ecc3a1875101522e540218c0d0236480c999807500da01c408181c9046e090490891a123860e92021c01d002a24345ca8475007b11f401e8039002a007460e8301121a44149d98aaf05262e743cf9340807b00e400e8c1d121a2abc19b85308073007460e8701147606f400a8bc500aa0264005836300ee1ebc3d58743109a1e740d78c0d0072306c0d287a5026e1f3c3328b77022e064c0f0863b14921c745ce829300dd00e65e2801d183a005404c8039182e002c51d81bd0e020d8c3d78743035e017a01cc4170cc10056176801d14760bdc17d88710016306c01c8c17002a49a49f54039803a30743808bc500aa28ec20b93d310421ed44868205155e2e7485d806b16f204fc606826b228100563268d99147606f400e8bc500aa11d4606817302362fb405e840b18621f9c00a890d040a2abc09f8b9c803b28ec201801d05ee21c417d800b00ce306a00ecbc5008a2abc51d81bd003a305c3868417097e0c5c27a926301322064197833103a62e740538039020200f406d8c1b025e2dda00ec0430e2604740228aaf147606f402a834b03fa128c6088141003a2fb42e780bd07821f7c6588b9d0232046c3498b7702ae303200ec1fd06961c4c0e3811d0039010e38981c7023a2f14022840b069607f45f6801d8e4e107c0219467130244941a6852508da0e3c8eb808308fa0a9c50b801c808703140e382270706010c728408388da10ea035c20d273e20543ce8a3b05da0bec4388c1b220a29c414990e11739017e23a8c0c80a7005c02d40418006019201fc56f02e1002e584804115ba014c58d806b001600fc9008b230c3e071c12483fb00be2b9c9fa833d02920a7437086eb0d3a0c9458b831916220e34457405f80a62c6c035800b007e4804591861f04920be40de868906660164276404180a62c6c035800b007e4804591861f04921c1c17c81bd0c7e500c122810106660a1c573403f8492014c58d806b00161c1c17c8a6300820414389805900660644573832f023a1a4c14a803f15ba0c2402f947c80a70924386808305da4b8c4868a63097646045738819102a4ecc401880700a62c42041c059049206f48ce8111014e02dc53181050071014e124811b0e1a12ec029909b15ce2c5c2c492e280df0ccc980406ba40a1c5c037847500d64b8c0e38af501fe06a40d680c3018a03b40e2834f000501ae0e385010492) (q (ReplayFast.packedGroup 5 0x1202000c007003a002c0028017000e0004004841b016e0b9c00680070012014c00b811d00360d2424480031f860cc45c69299005e2cf47f3849303e500360078030800b002400b8fb30ac6001417b870f03de016a005c009000e005c00e8fb30ac602bc05a800d0016001417881df03e5003600480070ac6014c17b800b803a02dc0018007005a035a003c01d0016071c0079235015e01540af81c70016003c02a80070cae11f2003c1c70016003c02a801d000e074491a82128017001c0e3800f02d609cc0064007800e002c006c00f2422005c07480088017003c11b4007801e05ba000c00117b6001c00a80191446003454c931705ee45c40058205171d003600a804517c612e451180070416101c00c931705ee4614005833300c22e3a003cbe10e0e004c54c820b002a0064511800d020a194c0038145179e04645b593b3220a2e3ca2482b505720cc4019804b2026114c80e400197b600640004013801a2f8400a820b144601145f1861f003211f40de861d002618fc1998b6b27662e3a009c0150c3e288c00c835d037a18743d686d51082130c3674001800205e2008c011002e004c327859d0006003c91a80d91c9602bc448803e8027007400980af016a057a009c01d0022005c05780b50382004a00ec00f01b100460018217001f082c00e800f003e004200ec0030082074c9fe867700e616b40c6809d1a820132006c01728a50016002941b001a0bec00b9414801b158c002c005003a0bec5138887088a22ac1768021001a283a010c2fb002e288c455844504fa1fd42e6870705da0064199890d114627541b080630f560a4c03f9105007100760028019144a2f940de801d17220ccc344924f0992243454d401d915611144b882ed001b011c03e40058e2622ac176834b023a071c0fe847d1ff214b432b812929020a541628405018a02840784003800a002400180c31a820e642444003800a0e640028009018600642449145003e208c9208002800b00140e98009000a036417a80170032106420b820b007a4a440019481198a285c9fb946713b62afc00e81fb001a136a00ec41708320cbc1ac834906760bf434181531755001600b8009000a006401084190062002a002c0af0012006420c801d016e00142398022800b007400f80170042002400c8419001602bc053800506760d24012802384ca008a012c1b914f211fc21b82ed027e013a011c0170042002400c84190016001412e80d3015e00dc00f80c507e20a94011823900560f2ca2b402381a6031400b80210012006420c800b015e0fc415280b7004e001492082bd03360052002c0af006e00141328024803b) (ReplayFast.packedGroup 2 0x4160004004800f000a004400183b7000e163c0ff40078012003c1db8017000e3ecc244853f0015000e00880170012000420c8007082e292c001800f001a0c74029400d801e0032008c0170012000420c8007082e292c007809105ee004402d800d87d20362005c0170d6248e419c4005800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32422 : (runProg 6 (evenMask 217) (s32422,get4 s32422 0) p32422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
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
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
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
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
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
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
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
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h32 h38 h72 h76 h82 h86 h88 h90 h100 h102 h104 h106 h108 h118
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s32422 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R (R Z7549 u88 88) u104 104),(R u1 Z3 1)⟩,⟨Z969,(R Z4965 u76 76),Z969,Z969⟩,⟨(R Z2024 u104 104),Z5832,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2927 49),(R Z6631 u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z167 u8 8),(R Z4072 u76 76),Z7745,(R Z167 u8 8)⟩,⟨(R Z1176 u88 88),Z5125,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108),Z6006,(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108)⟩,⟨(R u108 Z3117 108),Z6891,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z459,Z4322,Z459,Z459⟩,⟨(R u90 Z1422 90),Z5290,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2504 u104 104),(R Z6198 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7124,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z715,Z4634,Z715,Z715⟩,⟨(R (R Z1761 u100 100) u102 102),Z5647,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2669,Z6411,Z2669,Z2669⟩,⟨Z3540,(R Z7336 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3764,Z7644,(R u65 Z28 65)⟩,⟨Z985,(R (R Z5017 u76 76) u100 100),Z985,Z985⟩,⟨Z2083,Z5853,Z2083,Z2083⟩,⟨(R Z2987 u26 26),Z6736,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4114 u76 76),(R Z7779 u104 104),(R u65 Z238 65)⟩,⟨(R u90 Z1265 90),Z5166,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2347,Z6058,Z2347,Z2347⟩,⟨Z3177,Z6973,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z550 79),Z4366,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1492,Z5310,Z1492,Z1492⟩,⟨(R u113 Z2532 113),Z6242,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,(R Z7176 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z743 79),(R Z4672 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1815 u100 100),(R Z5692 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2700,Z6478,Z2700,Z2700⟩,⟨Z3595,Z7385,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3847,(R Z7670 u104 104),(R u65 Z62 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5042 u76 76),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2133 u106 106),Z5879,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3030 63),(R Z6786 u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R Z4164 u106 106),(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨(R u90 Z1333 90),Z5189,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2364,(R Z6102 u82 82),Z2364,Z2364⟩,⟨(R u118 Z3217 118),Z7012,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u15 Z622 15),Z4466,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u86 Z1534 86),(R Z5471 u100 100),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2569 113),Z6298,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3433,(R Z7235 u82 82),Z3433,Z3433⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4718,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u38 Z1873 38),(R (R Z5769 u100 100) u106 106),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u118 (R u86 Z2794 86) 118),Z6535,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,⟨Z3641,(R Z7497 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,Z7708,(R u65 Z126 65)⟩,⟨(R u118 (R u86 Z1112 86) 118),Z5069,(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨(R Z2211 u44 44),Z5959,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3094 u44 44),Z6826,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z406,(R Z4214 u100 100),Z406,Z406⟩,⟨Z1370,Z5246,Z1370,Z1370⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6147,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3248 127),Z7062,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z688,(R (R Z4564 u100 100) u106 106),Z688,Z688⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z5609 u100 100),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u113 Z2633 113),(R Z6362 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3489,(R Z7282 u82 82),Z3489,Z3489⟩⟩,⟨⟨Z917,(R Z4922 u76 76),Z917,Z917⟩,⟨(R u38 Z1931 38),(R Z5786 u100 100),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2852 127),Z6578,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3683,(R Z7522 u88 88),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3735,(R Z7563 u88 88),(R u1 Z9 1)⟩,⟨Z973,(R (R Z4984 u76 76) u106 106),Z973,Z973⟩,⟨Z2029,Z5837,Z2029,Z2029⟩,⟨(R u113 Z2943 113),(R Z6651 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z194,(R (R Z4084 u76 76) u100 100),(R Z7751 u104 104),Z194⟩,⟨(R u32 Z1187 32),Z5134,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2319,Z6019,Z2319,Z2319⟩,⟨(R u63 Z3128 63),(R (R Z6910 u82 82) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z482 u26 26),Z4338,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5295 u106 106),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u49 Z2512 49),(R (R Z6206 u82 82) u104 104),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3272 63),Z7134,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z720,Z4644,Z720,Z720⟩,⟨Z1770,(R Z5666 u100 100),Z1770,Z1770⟩,⟨Z2673,Z6426,Z2673,Z2673⟩,⟨Z3555,(R Z7355 u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3774,Z7649,(R u65 Z32 65)⟩,⟨Z989,(R (R Z5029 u76 76) u106 106),Z989,Z989⟩,⟨Z2099,Z5857,Z2099,Z2099⟩,⟨(R Z2991 u26 26),(R Z6754 u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u38 Z256 38),Z4122,(R Z7799 u104 104),(R u38 Z256 38)⟩,⟨Z1277,Z5170,Z1277,Z1277⟩,⟨Z2352,Z6067,Z2352,Z2352⟩,⟨(R Z3198 u54 54),(R Z6985 u104 104),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4430 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1496,(R Z5433 u100 100),Z1496,Z1496⟩,⟨(R u113 Z2536 113),Z6255,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3335,(R Z7185 u82 82),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z748 79),Z4684,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1822,Z5699,Z1822,Z1822⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6494,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3613,(R (R Z7404 u88 88) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,Z7677,(R u65 Z68 65)⟩,⟨(R Z1045 u22 22),(R Z5050 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2142,(R Z5899 u88 88),Z2142,Z2142⟩,⟨(R u127 Z3049 127),(R Z6796 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4174,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5212 u100 100),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u38 Z2368 38),(R Z6114 u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3222,(R Z7018 u104 104),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z647 79),(R Z4488 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5488 u106 106),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2575 113),Z6314,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3439,(R Z7249 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4728,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1897,(R (R Z5773 u100 100) u106 106),Z1897,Z1897⟩,⟨(R u63 Z2808 63),(R Z6543 u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3649,(R Z7504 u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R Z7715 u104 104),(R u65 Z130 65)⟩,⟨Z1130,Z5090,Z1130,Z1130⟩,⟨(R u108 Z2218 108),Z5970,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3099,Z6836,Z3099,Z3099⟩⟩,⟨⟨(R u1 Z420 1),Z4232,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1392,Z5256,Z1392,Z1392⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6166,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3253 127),(R (R Z7088 u88 88) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z693,(R Z4574 u100 100),Z693,Z693⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5613 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2645,(R (R Z6374 u88 88) u104 104),Z2645,Z2645⟩,⟨Z3496,(R Z7308 u88 88),Z3496,Z3496⟩⟩,⟨⟨Z940,(R (R Z4930 u76 76) u106 106),Z940,Z940⟩,⟨(R u38 Z1939 38),(R Z5818 u106 106),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R Z2880 u54 54),Z6591,(R Z2880 u54 54),(R Z2880 u54 54)⟩,⟨Z3690,(R Z7527 u88 88),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3741,(R Z7598 u104 104),(R u65 Z20 65)⟩,⟨Z977,(R (R Z4995 u76 76) u106 106),Z977,Z977⟩,⟨Z2035,(R Z5844 u106 106),Z2035,Z2035⟩,⟨(R u113 Z2953 113),Z6663,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4096 u76 76) u106 106),Z7758,(R u1 Z211 1)⟩,⟨(R (R Z1205 u8 8) u22 22),(R (R Z5150 u100 100) u106 106),(R (R Z1205 u8 8) u22 22),(R (R Z1205 u8 8) u22 22)⟩,⟨Z2329,Z6031,Z2329,Z2329⟩,⟨(R u127 Z3153 127),Z6929,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4348,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1456,Z5300,Z1456,Z1456⟩,⟨(R u49 Z2524 49),(R Z6218 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3292 127),Z7144,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4656 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1787,(R Z5670 u100 100),Z1787,Z1787⟩,⟨Z2684,Z6450,Z2684,Z2684⟩,⟨Z3561,(R Z7363 u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3800,Z7654,(R u1 Z38 1)⟩,⟨Z1005,(R Z5033 u76 76),Z1005,Z1005⟩,⟨Z2108,Z5863,Z2108,Z2108⟩,⟨Z3002,(R Z6761 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u86 Z281 86),Z4138,Z7814,(R u86 Z281 86)⟩,⟨(R u90 Z1317 90),(R Z5176 u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u38 Z2356 38),Z6078,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3202 u54 54),(R Z6994 u104 104),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z579,(R Z4444 u106 106),Z579,Z579⟩,⟨(R u32 Z1503 32),(R Z5444 u100 100),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2541,(R Z6267 u104 104),Z2541,Z2541⟩,⟨Z3359,(R (R Z7207 u82 82) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z754 79),Z4696,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1830,(R (R Z5761 u100 100) u106 106),Z1830,Z1830⟩,⟨(R u113 Z2738 113),(R Z6506 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3617,(R Z7446 u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3863,(R Z7690 u104 104),(R u1 Z92 1)⟩,⟨(R u86 Z1052 86),Z5058,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2146,Z5915,Z2146,Z2146⟩,⟨(R u127 Z3057 127),(R Z6803 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u72 Z380 72),Z4182,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1344,Z5220,Z1344,Z1344⟩,⟨Z2390,Z6130,Z2390,Z2390⟩,⟨(R u63 Z3233 63),(R Z7041 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4500,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5492 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),Z6334,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3456,(R Z7256 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4906 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1918 u102 102),(R Z5778 u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2834 127),Z6555,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3656,(R Z7509 u88 88),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z150,(R Z3934 u100 100),Z7733,Z150⟩,⟨Z1141,Z5097,Z1141,Z1141⟩,⟨(R u108 Z2225 108),Z5982,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u108 Z3107 108),Z6848,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z440 65),Z4240,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u32 Z1400 32),(R Z5272 u100 100),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2475 u44 44),(R (R Z6178 u82 82) u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3259 127),Z7108,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z697,(R Z4582 u100 100),Z697,Z697⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5628,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2656,(R Z6386 u88 88),Z2656,Z2656⟩,⟨Z3506,(R Z7312 u88 88),Z3506,Z3506⟩⟩,⟨⟨Z950,(R Z4935 u76 76),Z950,Z950⟩,⟨Z1978,(R Z5822 u106 106),Z1978,Z1978⟩,⟨(R u118 Z2886 118),(R Z6603 u104 104),(R u118 Z2886 118),(R u118 Z2886 118)⟩,⟨Z3697,(R Z7536 u88 88),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R Z7636 u104 104),(R u65 Z24 65)⟩,⟨Z981,(R (R Z5013 u76 76) u100 100),Z981,Z981⟩,⟨(R u38 Z2042 38),(R Z5849 u106 106),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2961,Z6698,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z226 65),(R Z4106 u76 76),Z7770,(R u65 Z226 65)⟩,⟨(R Z1259 u26 26),(R Z5154 u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2342,Z6042,Z2342,Z2342⟩,⟨(R u127 Z3164 127),(R (R Z6952 u88 88) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4356,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1479,Z5305,Z1479,Z1479⟩,⟨(R u113 Z2528 113),(R Z6230 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3298 127),(R Z7157 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4663 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1808,(R Z5688 u106 106),Z1808,Z1808⟩,⟨(R Z2696 u100 100),Z6462,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3579,Z7376,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,Z7663,(R u1 Z42 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5038 u76 76) u106 106),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2125,Z5867,Z2125,Z2125⟩,⟨(R Z3012 u106 106),Z6771,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z300,(R Z4152 u100 100),(R Z7829 u104 104),Z300⟩,⟨(R u90 Z1324 90),Z5183,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2360,Z6090,Z2360,Z2360⟩,⟨(R u118 Z3211 118),(R Z7002 u104 104),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R Z591 u44 44),Z4456,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5465 u100 100),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2549 49),Z6282,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3417,(R (R Z7214 u82 82) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4706,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1840 u44 44),(R Z5765 u100 100),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u118 Z2781 118),Z6522,(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3632,(R Z7471 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,Z7696,(R u65 Z115 65)⟩,⟨Z1064,Z5065,Z1064,Z1064⟩,⟨Z2156,Z5943,Z2156,Z2156⟩,⟨Z3071,Z6820,Z3071,Z3071⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4202,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R Z1362 u31 31),(R Z5240 u106 106),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6139,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3239 63),(R Z7050 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z671,Z4510,Z671,Z671⟩,⟨(R u32 Z1624 32),Z5507,(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u113 Z2622 113),Z6347,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3463,(R Z7269 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R (R Z4914 u76 76) u106 106),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u38 Z1925 38),(R Z5782 u100 100),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z2846 127),Z6567,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3665,(R Z7514 u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4056 u76 76),Z7738,(R Z162 u8 8)⟩,⟨(R Z1154 u31 31),Z5115,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108),Z5994,(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108)⟩,⟨(R u108 Z3111 108),Z6860,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u65 Z449 65),Z4250,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u32 Z1412 32),(R Z5276 u100 100),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2479 u44 44),(R Z6186 u82 82),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3264,Z7112,Z3264,Z3264⟩⟩,⟨⟨Z707,(R Z4624 u106 106),Z707,Z707⟩,⟨(R u38 Z1723 38),(R Z5636 u106 106),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2665,(R Z6399 u88 88),Z2665,Z2665⟩,⟨Z3521,Z7321,Z3521,Z3521⟩⟩,⟨⟨Z964,(R (R Z4956 u76 76) u100 100),Z964,Z964⟩,⟨Z2015,Z5826,Z2015,Z2015⟩,⟨(R u49 Z2914 49),Z6619,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3704,(R Z7543 u88 88),Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R (R Z7551 u88 88) u104 104),(R u1 Z5 1)⟩,⟨Z970,(R Z4979 u76 76),Z970,Z970⟩,⟨(R Z2025 u104 104),Z5833,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2930 49),(R Z6639 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u72 Z173 72),(R Z4074 u76 76),Z7747,(R u72 Z173 72)⟩,⟨(R Z1177 u88 88),Z5126,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2295,Z6014,Z2295,Z2295⟩,⟨Z3119,(R Z6901 u82 82),Z3119,Z3119⟩⟩,⟨⟨Z460,Z4324,Z460,Z460⟩,⟨(R u90 Z1424 90),(R Z5292 u106 106),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2509 49),(R Z6199 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3269 63),Z7127,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z716,Z4636,Z716,Z716⟩,⟨(R (R Z1762 u100 100) u106 106),Z5648,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2670,Z6414,Z2670,Z2670⟩,⟨Z3542,Z7340,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3765,(R Z7645 u104 104),(R u65 Z29 65)⟩,⟨Z986,(R (R Z5018 u76 76) u100 100),Z986,Z986⟩,⟨Z2084,Z5854,Z2084,Z2084⟩,⟨(R Z2988 u26 26),(R Z6748 u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4116 u76 76),(R Z7781 u104 104),(R u65 Z239 65)⟩,⟨(R u90 Z1267 90),Z5167,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2348,Z6062,Z2348,Z2348⟩,⟨Z3184,Z6974,Z3184,Z3184⟩⟩,⟨⟨(R u79 Z551 79),Z4368,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1493,Z5311,Z1493,Z1493⟩,⟨(R u113 Z2533 113),Z6246,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3324,(R Z7178 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z744 79),Z4676,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1817,Z5693,Z1817,Z1817⟩,⟨(R u49 Z2713 49),Z6482,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3596,Z7387,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3848,(R Z7672 u104 104),(R u65 Z63 65)⟩,⟨Z1023,(R Z5043 u76 76),Z1023,Z1023⟩,⟨(R Z2134 u106 106),Z5883,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3035 63),Z6790,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z4168,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5191,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u38 Z2365 38),(R Z6103 u82 82),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u118 Z3218 118),Z7013,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u15 Z634 15),Z4468,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u86 Z1535 86),(R Z5472 u100 100),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2570 113),Z6306,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3434,(R Z7238 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u79 (R u72 Z786 72) 79),Z4720,(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨(R u38 Z1874 38),(R (R Z5770 u100 100) u106 106),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u118 (R u86 Z2797 86) 118),Z6538,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,⟨Z3642,(R Z7501 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,Z7711,(R u65 Z127 65)⟩,⟨(R u118 (R u86 Z1122 86) 118),Z5070,(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨(R Z2212 u44 44),(R Z5962 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3095 u44 44),Z6828,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4216 u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1388,(R Z5248 u100 100),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6155,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3249 127),Z7067,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z689,(R Z4566 u100 100),Z689,Z689⟩,⟨(R u32 (R Z1631 u31 31) 32),(R (R Z5610 u100 100) u106 106),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u113 Z2634 113),(R Z6363 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3491,(R Z7291 u82 82),Z3491,Z3491⟩⟩,⟨⟨Z922,(R Z4924 u76 76),Z922,Z922⟩,⟨(R u38 Z1933 38),(R Z5787 u100 100),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2855,Z6586,Z2855,Z2855⟩,⟨Z3684,(R Z7523 u88 88),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3737,(R Z7571 u104 104),(R u1 Z12 1)⟩,⟨Z974,(R Z4986 u76 76),Z974,Z974⟩,⟨(R u38 Z2031 38),(R Z5839 u106 106),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u113 Z2946 113),Z6658,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4090 u76 76),(R Z7753 u104 104),(R u1 Z200 1)⟩,⟨Z1189,Z5135,Z1189,Z1189⟩,⟨Z2326,Z6026,Z2326,Z2326⟩,⟨(R u63 Z3140 63),(R Z6914 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4340,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1447,(R Z5296 u106 106),Z1447,Z1447⟩,⟨(R u49 Z2514 49),(R (R Z6207 u82 82) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7138 u104 104),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z721,Z4646,Z721,Z721⟩,⟨Z1771,(R Z5667 u100 100),Z1771,Z1771⟩,⟨Z2678,Z6434,Z2678,Z2678⟩,⟨Z3557,Z7356,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3793,Z7651,(R u65 Z34 65)⟩,⟨Z990,(R Z5030 u76 76),Z990,Z990⟩,⟨Z2104,Z5858,Z2104,Z2104⟩,⟨Z2992,(R Z6755 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),Z4124,(R Z7800 u104 104),(R (R Z268 u8 8) u22 22)⟩,⟨Z1280,(R Z5173 u106 106),Z1280,Z1280⟩,⟨(R u38 Z2353 38),Z6070,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R Z3199 u54 54),Z6988,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4432 u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1497,Z5435,Z1497,Z1497⟩,⟨(R u113 Z2537 113),Z6258,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,(R (R Z7203 u82 82) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z749 79),Z4690,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1824,Z5702,Z1824,Z1824⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6495,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3614,(R Z7407 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,Z7684,(R u65 Z70 65)⟩,⟨(R Z1046 u22 22),(R Z5051 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2143,Z5903,Z2143,Z2143⟩,⟨(R u127 Z3050 127),(R Z6797 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4176,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R Z5215 u106 106),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2377,Z6118,Z2377,Z2377⟩,⟨(R u118 Z3223 118),(R Z7019 u104 104),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u79 Z648 79),Z4492,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1545 90),(R Z5489 u106 106),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2594,(R Z6322 u104 104),Z2594,Z2594⟩,⟨Z3451,(R (R Z7250 u82 82) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4730,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1911,(R Z5774 u100 100),Z1911,Z1911⟩,⟨(R u63 Z2814 63),Z6546,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3651,(R (R Z7505 u88 88) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z139,Z3885,(R Z7717 u104 104),Z139⟩,⟨Z1132,(R Z5092 u100 100),Z1132,Z1132⟩,⟨(R u108 Z2219 108),(R Z5974 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3100 108),Z6839,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u1 Z426 1),Z4234,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1393,Z5257,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6167,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3254 127),(R Z7089 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z694,(R Z4576 u100 100),Z694,Z694⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5614 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,(R (R Z6375 u88 88) u104 104),Z2647,Z2647⟩,⟨Z3498,(R Z7309 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z941,(R Z4931 u76 76),Z941,Z941⟩,⟨(R u38 Z1942 38),(R Z5819 u106 106),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2881 u54 54),Z6598,(R Z2881 u54 54),(R Z2881 u54 54)⟩,⟨Z3691,(R Z7528 u88 88),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,Z7633,(R u65 Z21 65)⟩,⟨Z978,(R Z4997 u76 76),Z978,Z978⟩,⟨Z2036,(R Z5845 u106 106),Z2036,Z2036⟩,⟨(R u113 Z2955 113),Z6670,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4098 u76 76),Z7765,(R u1 Z213 1)⟩,⟨Z1235,(R Z5151 u100 100),Z1235,Z1235⟩,⟨Z2330,(R Z6034 u82 82),Z2330,Z2330⟩,⟨(R u127 Z3154 127),(R Z6947 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4350,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1464,Z5302,Z1464,Z1464⟩,⟨(R u113 Z2525 113),(R Z6219 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3293 127),Z7146,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4658 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1788,(R Z5671 u100 100),Z1788,Z1788⟩,⟨Z2688,Z6454,Z2688,Z2688⟩,⟨Z3572,Z7367,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,Z7657,(R u1 Z39 1)⟩,⟨Z1006,(R Z5034 u76 76),Z1006,Z1006⟩,⟨Z2109,Z5864,Z2109,Z2109⟩,⟨(R u90 Z3004 90),(R Z6765 u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u72 Z284 72),Z4140,(R Z7819 u104 104),(R u72 Z284 72)⟩,⟨(R u90 Z1318 90),(R Z5177 u106 106),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u38 Z2357 38),Z6079,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R Z3203 u54 54),Z6997,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R Z587 u44 44),Z4448,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u32 Z1504 32),(R Z5447 u106 106),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2543 49),Z6270,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3378,(R (R (R Z7208 u82 82) u88 88) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z757 79),Z4698,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1831,(R Z5762 u100 100),Z1831,Z1831⟩,⟨(R u113 Z2739 113),(R Z6507 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3618,Z7450,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3864,Z7691,(R u1 Z100 1)⟩,⟨(R u86 Z1053 86),Z5060,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2153,Z5919,Z2153,Z2153⟩,⟨(R u127 Z3061 127),(R Z6805 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u72 Z390 72),Z4186,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1350,Z5221,Z1350,Z1350⟩,⟨(R (R Z2395 u102 102) u106 106),Z6131,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3235 63),(R Z7043 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4502,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5493 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2598 49),Z6335,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3458,(R (R Z7258 u82 82) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4909 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1919 u102 102),(R Z5779 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2837 127),Z6558,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3658,(R Z7511 u88 88),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z155,Z3962,(R Z7734 u104 104),Z155⟩,⟨(R Z1150 u31 31),Z5098,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2241,Z5986,Z2241,Z2241⟩,⟨Z3108,(R Z6849 u104 104),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z441 65),Z4242,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1401 32),(R Z5273 u100 100),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2476 u44 44),(R (R Z6179 u82 82) u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3260 127),Z7109,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z702,(R Z4584 u100 100),Z702,Z702⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5629,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2657,(R Z6387 u88 88),Z2657,Z2657⟩,⟨Z3510,(R (R Z7313 u88 88) u104 104),Z3510,Z3510⟩⟩,⟨⟨Z951,(R Z4936 u76 76),Z951,Z951⟩,⟨Z1983,Z5823,Z1983,Z1983⟩,⟨(R u118 Z2896 118),Z6607,(R u118 Z2896 118),(R u118 Z2896 118)⟩,⟨Z3699,(R Z7538 u88 88),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,Z7640,(R u65 Z25 65)⟩,⟨Z982,(R (R (R Z5014 u76 76) u100 100) u106 106),Z982,Z982⟩,⟨(R u38 Z2044 38),(R Z5850 u106 106),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2965,Z6699,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z227 65),(R Z4108 u76 76),Z7773,(R u65 Z227 65)⟩,⟨(R Z1260 u26 26),(R Z5155 u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2343,(R Z6047 u88 88),Z2343,Z2343⟩,⟨(R u127 Z3165 127),(R Z6955 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4358,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1480,Z5307,Z1480,Z1480⟩,⟨(R u113 Z2529 113),(R Z6231 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R Z3316 u96 96),Z7160,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4664 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1812 u100 100),(R Z5689 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2697 u100 100),(R Z6466 u104 104),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3585,(R Z7379 u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3831,Z7664,(R u1 Z43 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5039 u76 76) u106 106),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2128,Z5869,Z2128,Z2128⟩,⟨Z3018,(R Z6772 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z314 15),Z4158,(R Z7831 u104 104),(R u15 Z314 15)⟩,⟨(R u90 Z1326 90),Z5184,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2361,Z6091,Z2361,Z2361⟩,⟨(R u118 Z3212 118),Z7006,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z618,Z4460,Z618,Z618⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R Z5466 u100 100) u106 106),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2550 49),Z6290,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3418,(R Z7227 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z762 15),Z4708,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1843 u44 44),(R Z5766 u100 100),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u118 (R u86 Z2783 86) 118),Z6530,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,⟨Z3633,(R Z7473 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R Z7698 u104 104),(R u65 Z116 65)⟩,⟨Z1075,(R Z5066 u106 106),Z1075,Z1075⟩,⟨(R Z2159 u44 44),Z5951,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3073,Z6821,Z3073,Z3073⟩⟩,⟨⟨(R (R (R u72 Z403 72) u88 88) u104 104),Z4204,(R (R (R u72 Z403 72) u88 88) u104 104),(R (R (R u72 Z403 72) u88 88) u104 104)⟩,⟨(R Z1364 u31 31),Z5243,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6142 u104 104),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3241 63),(R Z7052 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z676,Z4512,Z676,Z676⟩,⟨(R u32 (R Z1627 u31 31) 32),(R Z5588 u100 100),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u113 Z2623 113),(R Z6350 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3465,(R Z7271 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R Z887 u22 22),(R Z4917 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u38 Z1926 38),(R Z5783 u100 100),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u127 Z2847 127),Z6570,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3672,(R (R Z7515 u88 88) u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4062 u76 76),Z7740,(R Z164 u8 8)⟩,⟨Z1167,(R Z5117 u100 100),Z1167,Z1167⟩,⟨(R u108 (R (R Z2291 u76 76) u106 106) 108),Z5998,(R u108 (R (R Z2291 u76 76) u106 106) 108),(R u108 (R (R Z2291 u76 76) u106 106) 108)⟩,⟨(R u108 Z3113 108),(R Z6865 u104 104),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u65 Z450 65),Z4252,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1413 32),(R Z5285 u106 106),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u108 Z2492 108),(R Z6190 u82 82),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3265 63),Z7114,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z710,Z4628,Z710,Z710⟩,⟨Z1736,(R Z5637 u106 106),Z1736,Z1736⟩,⟨Z2666,Z6402,Z2666,Z2666⟩,⟨Z3522,Z7332,Z3522,Z3522⟩⟩,⟨⟨Z965,(R (R Z4959 u76 76) u106 106),Z965,Z965⟩,⟨Z2016,Z5827,Z2016,Z2016⟩,⟨(R u49 Z2917 49),Z6626,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3706,(R Z7545 u88 88),Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3722,(R Z7553 u88 88),(R u1 Z6 1)⟩,⟨Z971,(R (R Z4981 u76 76) u100 100),Z971,Z971⟩,⟨(R Z2027 u104 104),Z5834,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2932 49),(R Z6643 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u72 Z179 72),(R Z4076 u76 76),(R Z7748 u104 104),(R u72 Z179 72)⟩,⟨(R Z1179 u88 88),(R Z5128 u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2312,Z6015,Z2312,Z2312⟩,⟨Z3124,(R Z6907 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z472,(R Z4330 u100 100),Z472,Z472⟩,⟨Z1429,(R Z5293 u106 106),Z1429,Z1429⟩,⟨(R u49 Z2510 49),(R Z6202 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3270 63),Z7128,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z718,Z4638,Z718,Z718⟩,⟨(R (R Z1763 u102 102) u106 106),Z5651,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2671,(R Z6422 u104 104),Z2671,Z2671⟩,⟨Z3547,Z7343,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3769,Z7646,(R u65 Z30 65)⟩,⟨Z987,(R (R Z5019 u76 76) u100 100),Z987,Z987⟩,⟨Z2086,Z5855,Z2086,Z2086⟩,⟨(R Z2989 u26 26),(R (R Z6750 u82 82) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z244,(R Z4118 u76 76),Z7795,Z244⟩,⟨(R u90 Z1268 90),Z5168,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u38 Z2350 38),Z6063,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3190,(R Z6975 u104 104),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z555 79),Z4422,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1494,Z5312,Z1494,Z1494⟩,⟨(R u113 Z2534 113),Z6250,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3325,(R Z7180 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z745 79),Z4678,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1819,Z5694,Z1819,Z1819⟩,⟨(R u49 Z2718 49),Z6483,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3598,Z7396,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3849,Z7674,(R u65 Z65 65)⟩,⟨Z1037,(R Z5044 u76 76),Z1037,Z1037⟩,⟨Z2135,(R Z5887 u82 82),Z2135,Z2135⟩,⟨(R u63 Z3037 63),(R Z6794 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z4170,(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨(R u90 (R Z1336 u82 82) 90),Z5209,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R u38 Z2366 38),Z6106,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u118 Z3220 118),Z7015,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4476 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1536,(R Z5481 u106 106),Z1536,Z1536⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6310,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3436,(R (R Z7241 u82 82) u104 104),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z788 79),Z4724,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1875 38),(R (R Z5771 u100 100) u106 106),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6539,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩,⟨Z3644,(R Z7502 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R Z7712 u104 104),(R u65 Z128 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5071,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R Z2214 u44 44),(R Z5963 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3096 u44 44),Z6829,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z414 1),Z4224,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1389,(R Z5251 u106 106),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6158,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3250 127),(R Z7083 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z690,(R Z4568 u100 100),Z690,Z690⟩,⟨Z1659,(R Z5611 u100 100),Z1659,Z1659⟩,⟨(R u113 Z2635 113),(R Z6366 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3493,(R Z7293 u88 88),Z3493,Z3493⟩⟩,⟨⟨Z934,(R (R Z4927 u76 76) u100 100),Z934,Z934⟩,⟨(R u38 Z1935 38),(R Z5788 u100 100),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2859,Z6587,Z2859,Z2859⟩,⟨Z3686,(R (R Z7524 u88 88) u104 104),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3738,Z7588,(R u1 Z18 1)⟩,⟨Z975,(R Z4989 u76 76),Z975,Z975⟩,⟨(R u38 Z2032 38),(R Z5840 u106 106),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2947 113),Z6659,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4092 u76 76),Z7755,(R u1 Z201 1)⟩,⟨(R u32 Z1191 32),Z5136,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2327,Z6027,Z2327,Z2327⟩,⟨(R u127 Z3151 127),Z6922,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4342 u106 106),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1452,(R Z5297 u106 106),Z1452,Z1452⟩,⟨(R u49 Z2515 49),(R Z6210 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7139,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4648,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1772,(R Z5668 u100 100),Z1772,Z1772⟩,⟨Z2680,Z6438,Z2680,Z2680⟩,⟨Z3559,Z7359,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z35,Z3794,Z7652,Z35⟩,⟨Z995,(R Z5031 u76 76),Z995,Z995⟩,⟨Z2105,Z5859,Z2105,Z2105⟩,⟨(R u90 Z2995 90),(R Z6756 u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u72 Z275 72),Z4130,(R Z7802 u104 104),(R u72 Z275 72)⟩,⟨Z1287,(R Z5174 u106 106),Z1287,Z1287⟩,⟨Z2354,Z6071,Z2354,Z2354⟩,⟨Z3200,Z6992,Z3200,Z3200⟩⟩,⟨⟨Z568,Z4440,Z568,Z568⟩,⟨Z1499,(R Z5436 u106 106),Z1499,Z1499⟩,⟨(R u113 Z2538 113),Z6262,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3355,(R (R Z7204 u82 82) u88 88),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z751 79),Z4692,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1825,Z5704,Z1825,Z1825⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6498,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3615,Z7412,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z88,Z3860,Z7688,Z88⟩,⟨(R Z1048 u22 22),(R Z5054 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2144,Z5907,Z2144,Z2144⟩,⟨(R u127 Z3051 127),(R (R Z6799 u88 88) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4178,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1341,Z5216,Z1341,Z1341⟩,⟨Z2378,Z6122,Z2378,Z2378⟩,⟨Z3226,(R Z7021 u104 104),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z656 79),Z4496,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u86 Z1546 86),(R Z5490 u106 106),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2595 49),(R Z6323 u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3452,(R Z7251 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4732,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1912,(R Z5775 u100 100),Z1912,Z1912⟩,⟨(R u63 Z2815 63),Z6547,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3652,(R Z7506 u88 88),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z141,Z3886,Z7722,Z141⟩,⟨Z1133,Z5094,Z1133,Z1133⟩,⟨(R u108 Z2223 108),Z5978,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3101,(R Z6841 u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z434 65),Z4236,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,(R Z5269 u100 100),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6170 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),(R Z7091 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z695,(R Z4578 u100 100),Z695,Z695⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5615 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2653,(R Z6378 u88 88),Z2653,Z2653⟩,⟨Z3500,(R Z7310 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z948,(R Z4933 u76 76),Z948,Z948⟩,⟨(R (R u38 Z1948 38) u54 54),(R Z5820 u106 106),(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨(R Z2883 u54 54),Z6599,(R Z2883 u54 54),(R Z2883 u54 54)⟩,⟨Z3694,(R Z7530 u88 88),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,Z7634,(R u65 Z22 65)⟩,⟨Z979,(R Z4999 u76 76),Z979,Z979⟩,⟨Z2038,(R Z5846 u106 106),Z2038,Z2038⟩,⟨(R u113 Z2956 113),Z6671,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4100 u76 76),Z7767,(R u65 Z221 65)⟩,⟨(R Z1256 u26 26),(R Z5152 u100 100),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2331,(R Z6035 u82 82),Z2331,Z2331⟩,⟨(R u127 Z3162 127),(R Z6949 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4352,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1470 u31 31),Z5303,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2526 113),(R Z6222 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3295 127),Z7151,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4660 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1789,Z5683,Z1789,Z1789⟩,⟨Z2691,Z6455,Z2691,Z2691⟩,⟨Z3575,(R Z7370 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3826,Z7659,(R u1 Z40 1)⟩,⟨Z1016,(R Z5035 u76 76),Z1016,Z1016⟩,⟨Z2121,Z5865,Z2121,Z2121⟩,⟨(R u90 Z3006 90),Z6767,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u86 (R u72 Z285 72) 86),Z4142,(R Z7822 u104 104),(R u86 (R u72 Z285 72) 86)⟩,⟨(R u90 Z1320 90),Z5178,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2358,Z6086,Z2358,Z2358⟩,⟨(R u118 Z3208 118),Z6998,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R Z588 u44 44),Z4450,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1510,Z5451,Z1510,Z1510⟩,⟨(R u49 Z2544 49),Z6278,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3412,(R (R Z7211 u82 82) u88 88),Z3412,Z3412⟩⟩,⟨⟨Z758,Z4700,Z758,Z758⟩,⟨Z1834,(R Z5763 u100 100),Z1834,Z1834⟩,⟨(R u113 Z2743 113),Z6510,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3619,(R Z7454 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3866,Z7693,(R u1 Z102 1)⟩,⟨(R u86 Z1057 86),Z5061,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2154,Z5931,Z2154,Z2154⟩,⟨(R u127 Z3062 127),Z6818,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z4188,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨Z1355,(R Z5237 u100 100),Z1355,Z1355⟩,⟨(R (R Z2396 u102 102) u106 106),Z6134,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3237 63),(R Z7045 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4504,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 Z1617 32),Z5503,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u49 Z2610 49),Z6338,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3460,(R Z7262 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4911 u76 76) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1920 u102 102),(R Z5780 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2840 127),Z6559,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3660,(R Z7512 u88 88),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z156,(R Z4050 u76 76),Z7735,Z156⟩,⟨(R Z1151 u31 31),Z5099,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u108 Z2274 108),Z5990,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3109 108),Z6853,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u65 Z446 65),Z4244,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1404,(R Z5274 u100 100),Z1404,Z1404⟩,⟨(R Z2477 u44 44),(R Z6182 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3261 127),Z7110,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z704,(R Z4586 u100 100),Z704,Z704⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5634 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2659,(R Z6390 u88 88),Z2659,Z2659⟩,⟨Z3517,(R Z7317 u88 88),Z3517,Z3517⟩⟩,⟨⟨Z952,(R Z4953 u76 76),Z952,Z952⟩,⟨Z2001,Z5824,Z2001,Z2001⟩,⟨(R (R Z2910 u88 88) u104 104),Z6615,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,⟨Z3701,(R (R Z7539 u88 88) u104 104),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,Z7642,(R u65 Z26 65)⟩,⟨Z983,(R (R Z5015 u76 76) u100 100),Z983,Z983⟩,⟨Z2047,(R Z5851 u106 106),Z2047,Z2047⟩,⟨Z2968,Z6706,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z233 65),(R Z4110 u76 76),(R Z7776 u104 104),(R u65 Z233 65)⟩,⟨(R u90 Z1262 90),(R Z5156 u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2344,Z6050,Z2344,Z2344⟩,⟨(R u127 Z3166 127),(R Z6958 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4360,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1490,Z5308,Z1490,Z1490⟩,⟨(R u113 Z2530 113),Z6234,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,Z7171,Z3317,Z3317⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4666 u106 106),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R Z1813 u100 100),(R Z5690 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2698 u100 100),(R Z6467 u104 104),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3589,(R Z7380 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3832,(R Z7667 u104 104),(R u1 Z44 1)⟩,⟨(R Z1020 u82 82),(R (R Z5040 u76 76) u106 106),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R Z2130 u106 106),Z5870,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3024 63),Z6776,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4160,Z7839,(R u15 Z320 15)⟩,⟨(R u90 Z1327 90),Z5186,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u38 Z2362 38),Z6098,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u118 Z3214 118),(R Z7009 u104 104),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u15 Z620 15),Z4462,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u90 Z1532 90),(R Z5469 u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2551 49),Z6291,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3420,(R Z7228 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4710,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z1844 u44 44),(R Z5767 u100 100),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u118 (R u86 Z2788 86) 118),Z6531,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,⟨Z3637,(R Z7490 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,Z7702,(R u65 Z117 65)⟩,⟨(R u86 Z1110 86),Z5067,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2162 u44 44),Z5954,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3082,(R Z6822 u104 104),Z3082,Z3082⟩⟩,⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),Z4206,(R (R (R u72 Z404 72) u88 88) u104 104),(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨(R Z1366 u31 31),Z5244,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2401,(R Z6143 u104 104),Z2401,Z2401⟩,⟨(R u63 Z3242 63),(R Z7054 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z677,(R Z4560 u100 100),Z677,Z677⟩,⟨(R u32 (R Z1628 u31 31) 32),(R Z5591 u106 106),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u113 Z2624 113),(R Z6354 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3467,(R (R Z7274 u82 82) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R Z888 u26 26),(R Z4918 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u38 Z1928 38),(R Z5784 u100 100),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z2849 127),(R Z6574 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3680,(R Z7518 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z165,(R Z4064 u76 76),(R Z7741 u104 104),Z165⟩,⟨Z1168,(R Z5120 u106 106),Z1168,Z1168⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108),(R Z6002 u104 104),(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108)⟩,⟨(R u108 Z3114 108),(R Z6866 u104 104),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u65 Z452 65),Z4318,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1414,Z5286,Z1414,Z1414⟩,⟨(R u108 Z2493 108),(R Z6194 u82 82),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3266 63),Z7115,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z713,Z4630,Z713,Z713⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z5639,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨Z2667,Z6406,Z2667,Z2667⟩,⟨Z3536,Z7333,Z3536,Z3536⟩⟩,⟨⟨Z966,(R Z4962 u76 76),Z966,Z966⟩,⟨Z2019,Z5828,Z2019,Z2019⟩,⟨(R u49 Z2920 49),Z6627,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3708,(R (R Z7546 u88 88) u104 104),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3733,(R Z7556 u88 88),(R u1 Z7 1)⟩,⟨Z972,(R Z4983 u76 76),Z972,Z972⟩,⟨(R Z2028 u104 104),Z5836,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2940 113),(R Z6650 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4082 u76 76) u100 100),(R Z7750 u104 104),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1180 u88 88),(R Z5131 u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2318,Z6018,Z2318,Z2318⟩,⟨(R u63 Z3127 63),(R Z6909 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4332 u100 100),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1435 90),(R Z5294 u106 106),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2511 49),(R Z6203 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7130 u104 104),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z719,Z4640,Z719,Z719⟩,⟨Z1765,(R (R Z5665 u100 100) u106 106),Z1765,Z1765⟩,⟨Z2672,(R Z6423 u104 104),Z2672,Z2672⟩,⟨Z3553,Z7354,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3771,Z7648,(R u65 Z31 65)⟩,⟨Z988,(R (R Z5020 u76 76) u100 100),Z988,Z988⟩,⟨Z2089,Z5856,Z2089,Z2089⟩,⟨(R Z2990 u26 26),(R Z6752 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z247,(R Z4120 u76 76),(R Z7797 u104 104),Z247⟩,⟨(R u90 Z1271 90),Z5169,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2351,Z6066,Z2351,Z2351⟩,⟨Z3196,Z6978,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z556 79),Z4424,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1495,Z5431,Z1495,Z1495⟩,⟨(R u113 Z2535 113),Z6254,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3328,(R (R Z7181 u82 82) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z747 79),Z4680,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1821,Z5698,Z1821,Z1821⟩,⟨(R u49 Z2719 49),Z6490,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3602,(R Z7400 u88 88),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,Z7675,(R u65 Z66 65)⟩,⟨(R Z1044 u22 22),(R Z5047 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2141,Z5895,Z2141,Z2141⟩,⟨(R u127 Z3045 127),(R Z6795 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4172,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5210,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2367,Z6110,Z2367,Z2367⟩,⟨(R u118 Z3221 118),(R Z7016 u104 104),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u79 Z646 79),Z4484,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5485,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6311,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3437,(R Z7248 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u79 (R u72 Z793 72) 79),Z4726,(R u79 (R u72 Z793 72) 79),(R u79 (R u72 Z793 72) 79)⟩,⟨(R u38 Z1879 38),(R (R Z5772 u100 100) u106 106),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2806,(R Z6542 u104 104),Z2806,Z2806⟩,⟨Z3647,(R Z7503 u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R Z7714 u104 104),(R u65 Z129 65)⟩,⟨Z1129,Z5072,Z1129,Z1129⟩,⟨(R u108 Z2217 108),Z5966,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3097 u44 44),(R Z6832 u104 104),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4228 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1390,Z5255,Z1390,Z1390⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6159,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3252 127),(R Z7085 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z692,(R Z4572 u100 100),Z692,Z692⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5612 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),(R Z6371 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3495,(R Z7307 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z939,(R Z4929 u76 76),Z939,Z939⟩,⟨(R u38 Z1937 38),(R Z5817 u106 106),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2878,Z6590,Z2878,Z2878⟩,⟨Z3688,(R Z7525 u88 88),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R Z7590 u104 104),(R u65 Z19 65)⟩,⟨Z976,(R (R Z4992 u76 76) u100 100),Z976,Z976⟩,⟨(R u38 Z2033 38),(R Z5843 u106 106),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2952 113),Z6662,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4094 u76 76) u106 106),Z7756,(R u1 Z207 1)⟩,⟨(R u32 Z1200 32),(R Z5149 u100 100),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2328,Z6030,Z2328,Z2328⟩,⟨(R u127 Z3152 127),(R Z6925 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4344 u106 106),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1455,Z5299,Z1455,Z1455⟩,⟨(R u49 Z2518 49),(R Z6211 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3291 127),Z7142,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4652 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1786,(R Z5669 u100 100),Z1786,Z1786⟩,⟨Z2682,Z6447,Z2682,Z2682⟩,⟨Z3560,Z7361,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3799,(R Z7653 u104 104),(R u1 Z37 1)⟩,⟨Z1004,(R Z5032 u76 76),Z1004,Z1004⟩,⟨Z2107,Z5861,Z2107,Z2107⟩,⟨(R u90 Z2998 90),(R (R Z6757 u82 82) u104 104),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u86 (R u72 Z276 72) 86),Z4132,Z7807,(R u86 (R u72 Z276 72) 86)⟩,⟨(R u90 Z1315 90),(R Z5175 u106 106),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2355,(R Z6075 u104 104),Z2355,Z2355⟩,⟨(R Z3201 u54 54),Z6993,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z573,(R Z4442 u106 106),Z573,Z573⟩,⟨Z1500,Z5439,Z1500,Z1500⟩,⟨(R u113 Z2540 113),(R Z6266 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3357,(R (R Z7205 u82 82) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z752 79),Z4694,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1828,Z5706,Z1828,Z1828⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6502,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3616,Z7423,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,Z7689,(R u1 Z91 1)⟩,⟨(R u86 Z1051 86),(R Z5055 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2145,Z5911,Z2145,Z2145⟩,⟨(R u127 Z3056 127),(R Z6800 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4180,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1343,Z5218,Z1343,Z1343⟩,⟨Z2384,Z6126,Z2384,Z2384⟩,⟨(R u63 Z3232 63),Z7033,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4498,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5491 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2596 49),Z6326,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3454,(R Z7254 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4904 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1913,(R Z5776 u100 100),Z1913,Z1913⟩,⟨(R u63 Z2826 63),Z6554,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3654,(R Z7508 u88 88),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z149,Z3922,Z7729,Z149⟩,⟨Z1136,(R Z5095 u106 106),Z1136,Z1136⟩,⟨(R u108 Z2224 108),Z5979,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3105 108),Z6845,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z437 65),Z4238,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1399 32),(R (R Z5270 u100 100) u106 106),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2454,(R Z6174 u82 82),Z2454,Z2454⟩,⟨(R u127 Z3257 127),(R Z7094 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z696,(R Z4580 u100 100),Z696,Z696⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5626,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2655,(R Z6379 u88 88),Z2655,Z2655⟩,⟨Z3501,(R Z7311 u88 88),Z3501,Z3501⟩⟩,⟨⟨Z949,(R Z4934 u76 76),Z949,Z949⟩,⟨Z1977,(R Z5821 u106 106),Z1977,Z1977⟩,⟨Z2884,(R Z6602 u104 104),Z2884,Z2884⟩,⟨Z3696,(R (R Z7532 u88 88) u104 104),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,Z7635,(R u65 Z23 65)⟩,⟨Z980,(R Z5000 u76 76),Z980,Z980⟩,⟨(R u38 Z2041 38),(R Z5847 u106 106),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u113 Z2958 113),Z6691,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4104 u76 76),(R Z7769 u104 104),(R u65 Z225 65)⟩,⟨(R Z1257 u26 26),(R Z5153 u100 100),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2338,Z6038,Z2338,Z2338⟩,⟨(R u127 Z3163 127),(R Z6951 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z512,Z4354,Z512,Z512⟩,⟨(R Z1471 u31 31),Z5304,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2527 113),(R Z6223 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3296 127),(R Z7155 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4662 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1791,Z5684,Z1791,Z1791⟩,⟨(R Z2694 u100 100),Z6458,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3578,Z7374,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,(R Z7660 u104 104),(R u1 Z41 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5037 u76 76) u106 106),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2122,Z5866,Z2122,Z2122⟩,⟨(R u90 Z3009 90),Z6769,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u86 (R u72 Z287 72) 86),(R Z4150 u100 100),(R Z7827 u104 104),(R u86 (R u72 Z287 72) 86)⟩,⟨(R u90 Z1321 90),Z5180,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u38 Z2359 38),Z6087,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3209,Z7000,Z3209,Z3209⟩⟩,⟨⟨(R Z590 u44 44),Z4452,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u32 Z1516 32),Z5453,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2545 49),Z6279,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3413,(R (R Z7212 u82 82) u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z759 15),Z4704,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1837,(R Z5764 u100 100),Z1837,Z1837⟩,⟨(R u113 Z2745 113),Z6518,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3620,(R Z7470 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,Z7694,(R u1 Z104 1)⟩,⟨(R u86 Z1058 86),(R Z5063 u100 100),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2155,Z5939,Z2155,Z2155⟩,⟨(R u127 Z3063 127),Z6819,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z4196,(R (R u72 Z401 72) u104 104),(R (R u72 Z401 72) u104 104)⟩,⟨Z1356,Z5239,Z1356,Z1356⟩,⟨(R Z2398 u102 102),Z6135,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3238 63),(R Z7047 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z669,Z4506,Z669,Z669⟩,⟨(R u32 Z1623 32),Z5505,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u113 Z2621 113),Z6346,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3462,(R (R Z7265 u82 82) u104 104),Z3462,Z3462⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z4913 u76 76),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z1922 u102 102),(R Z5781 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2841 127),Z6566,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3661,(R Z7513 u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z161,(R Z4052 u76 76),Z7737,Z161⟩,⟨(R Z1153 u31 31),Z5101,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),Z5991,(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,⟨Z3110,(R Z6856 u104 104),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z447 65),Z4248,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1411 32),(R Z5275 u100 100),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2478,(R Z6183 u82 82),Z2478,Z2478⟩,⟨(R u127 Z3263 127),(R Z7111 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z706,(R Z4588 u100 100),Z706,Z706⟩,⟨Z1712,(R Z5635 u106 106),Z1712,Z1712⟩,⟨Z2664,(R Z6398 u88 88),Z2664,Z2664⟩,⟨Z3519,(R Z7319 u88 88),Z3519,Z3519⟩⟩,⟨⟨Z961,(R Z4954 u76 76),Z961,Z961⟩,⟨Z2002,Z5825,Z2002,Z2002⟩,⟨Z2912,Z6618,Z2912,Z2912⟩,⟨Z3703,(R Z7542 u88 88),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,Z7643,(R u65 Z27 65)⟩,⟨Z984,(R (R Z5016 u76 76) u100 100),Z984,Z984⟩,⟨(R Z2055 u8 8),(R Z5852 u106 106),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2977,Z6707,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z237 65),(R Z4112 u76 76),(R Z7778 u104 104),(R u65 Z237 65)⟩,⟨(R u90 Z1264 90),(R Z5165 u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2345,Z6054,Z2345,Z2345⟩,⟨Z3175,Z6972,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z531 15),Z4362,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1491,Z5309,Z1491,Z1491⟩,⟨(R u113 Z2531 113),(R Z6238 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,(R (R Z7174 u82 82) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z742 79),(R Z4668 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1814 u100 100),(R Z5691 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2699 u100 100),Z6470,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3591,(R Z7382 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3842,(R Z7669 u104 104),(R u1 Z45 1)⟩,⟨(R Z1021 u88 88),(R (R Z5041 u76 76) u106 106),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2131 u106 106),Z5875,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3025 63),Z6783,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R Z4162 u106 106),Z7841,(R u79 (R u72 Z328 72) 79)⟩,⟨(R u90 Z1330 90),Z5187,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u38 Z2363 38),Z6099,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3215,Z7010,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z621 15),Z4464,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1533 90),(R Z5470 u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6294 u88 88),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3432,(R (R Z7231 u82 82) u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z765 15),Z4712,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1871,(R (R Z5768 u100 100) u106 106),Z1871,Z1871⟩,⟨(R u118 (R u86 Z2792 86) 118),Z6534,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,⟨Z3639,(R (R Z7494 u88 88) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3876,(R Z7705 u104 104),(R u65 Z118 65)⟩,⟨(R u118 (R u86 Z1111 86) 118),Z5068,(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2189,Z5958,Z2189,Z2189⟩,⟨Z3086,Z6823,Z3086,Z3086⟩⟩,⟨⟨(R (R (R u72 Z405 72) u88 88) u104 104),Z4208,(R (R (R u72 Z405 72) u88 88) u104 104),(R (R (R u72 Z405 72) u88 88) u104 104)⟩,⟨Z1369,Z5245,Z1369,Z1369⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6146,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7058,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z683,(R (R Z4562 u100 100) u106 106),Z683,Z683⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5595,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2632 113),(R Z6358 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3488,(R (R Z7275 u82 82) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z4920 u76 76),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u38 Z1929 38),(R Z5785 u100 100),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2850 127),(R Z6575 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3682,(R Z7519 u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4070 u76 76),Z7744,(R Z166 u8 8)⟩,⟨Z1171,Z5124,Z1171,Z1171⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6003 u104 104),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u108 Z3116 108),Z6889,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z455,Z4320,Z455,Z455⟩,⟨(R Z1418 u26 26),Z5289,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u108 Z2499 108),(R Z6195 u82 82),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u63 Z3267 63),Z7117,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z714,Z4632,Z714,Z714⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z5643,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨Z2668,Z6410,Z2668,Z2668⟩,⟨Z3539,Z7334,Z3539,Z3539⟩⟩,⟨⟨Z967,(R Z4963 u76 76),Z967,Z967⟩,⟨Z2022,Z5830,Z2022,Z2022⟩,⟨(R u49 Z2921 49),(R Z6630 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3710,(R (R Z7548 u88 88) u104 104),Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32422 ok32422)

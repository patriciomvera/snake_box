import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s31823 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211591) (lf 7748524331441874059332) (lf 155653)) (node (lf 319523) (lf 79170474672144) (lf 319523) (lf 319523)) (node (lf 14564270277) (lf 1080962874669400116) (lf 14564270277) (lf 14564270277)) (node (lf 16175128777) (lf 990868891083964428) (lf 16175128777) (lf 16175128777))) (node (node (lf 79791760605864921497911300) (lf 3416479) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11142328850567594852390) (lf 109955994943512) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 647241) (lf 1004410478438940684) (lf 647241) (lf 647241)) (node (lf 16577880243) (lf 9002956945263654748180) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731940489) (lf 918841536836894748) (lf 9731940489) (lf 9731940489)) (node (lf 134702591025301) (lf 918820090991149084) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 747672308961034248) (lf 135804116066455) (lf 135804116066455)) (node (lf 70926889558125) (lf 945846088949710884) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6107144219) (lf 981891933633462330) (lf 6107144219) (lf 6107144219)) (node (lf 68723570810909) (lf 918844280247222312) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718556701) (lf 6125057699778824273932) (lf 68725718556701) (lf 68725718556701)) (node (lf 3408153) (lf 1098971775352274986) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335443) (lf 3424597) (lf 9002983993249698086980) (lf 1335443)) (node (lf 1026919682161262724) (lf 7896017190651223769104) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8043708269824413548682) (lf 8855355999663247949896) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943787) (lf 747678906030800916) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033385995) (lf 783715955024183312) (lf 5033385995) (lf 5033385995)) (node (lf 1974417) (lf 963869282075574296) (lf 1974417) (lf 1974417)) (node (lf 133605361377491) (lf 122608700719172) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676543674628493180980) (lf 6789167521225479897124) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12013756563) (lf 112163272884264) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 7600896313666168111132) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385241) (lf 9002812823478508863496) (lf 5973385241) (lf 5973385241)) (node (lf 140754468896988) (lf 7969822193439333613606) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 51131384569877) (lf 981897981551394894) (lf 51131384569877) (lf 51131384569877)) (node (lf 1663171) (lf 1135020364117164072) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 9002758782482003574796) (lf 843877) (lf 843877)) (node (lf 3195173) (lf 891810590002561074) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3490145) (lf 990902975944425546) (lf 13221568645)) (node (lf 31338833174537) (lf 918813494458548240) (lf 31338833174537) (lf 31338833174537)) (node (lf 7315497029) (lf 1080976068271833164) (lf 7315497029) (lf 7315497029)) (node (lf 7584211051) (lf 7231952420594004721684) (lf 7584211051) (lf 7584211051))) (node (node (lf 5167620109) (lf 1134996725959720976) (lf 5167620109) (lf 5167620109)) (node (lf 8929043885775664726162) (lf 109956800512024) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 46734814781461) (lf 7231754255613330292744) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880279) (lf 7231952429390097743908) (lf 16577880279) (lf 16577880279))) (node (node (lf 810733704834072708) (lf 107214061338670) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524279119913) (lf 1134992876326518812) (lf 66524279119913) (lf 66524279119913)) (node (lf 121510733439179) (lf 7453367386077380771848) (lf 121510733439179) (lf 121510733439179)) (node (lf 1958111) (lf 9002956955159259398182) (lf 1958111) (lf 1958111))) (node (node (lf 8117288054694580748428) (lf 1135039060579942512) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1026932878448541828) (lf 837765193840148526) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990891) (lf 828739301277106188) (lf 1990891) (lf 1990891)) (node (lf 3522861) (lf 882806689282687032) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11208302727) (lf 3506545) (lf 11208302727) (lf 11208302727)) (node (lf 8633913991695749628042) (lf 9298239956233342550032) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 990904631520952460) (lf 1135020364117508174) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584211053) (lf 7748515297854340235284) (lf 7584211053) (lf 7584211053))) (node (node (lf 5301739535) (lf 10939432984) (lf 5301739535) (lf 5301739535)) (node (lf 64325524332597) (lf 117653516222488) (lf 64325524332597) (lf 64325524332597)) (node (lf 48934106587207) (lf 8117233999950018412552) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615707) (lf 7305793448880598712356) (lf 8389615707) (lf 8389615707))) (node (node (lf 13745439023113) (lf 1135014320561684532) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001260109995) (lf 98961684070440) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241869901) (lf 9003001974662858768392) (lf 6241869901) (lf 6241869901)) (node (lf 3293443) (lf 828755797172748330) (lf 3293443) (lf 3293443))) (node (node (lf 1269911) (lf 1134986279256260624) (lf 1269911) (lf 1269911)) (node (lf 4899528773) (lf 918833285667848244) (lf 4899528773) (lf 4899528773)) (node (lf 15369543845) (lf 7969876222341210996748) (lf 15369543845) (lf 15369543845)) (node (lf 3522871) (lf 107759387836476) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 9002902928456405270596) (lf 1106053)) (node (lf 1368227) (lf 79172890591248) (lf 1368227) (lf 1368227)) (node (lf 972888033719779464) (lf 918834387595395126) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 131956832239816) (lf 6567779561946705330196) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 79174032212100) (lf 3359103) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745452199) (lf 117653515862040) (lf 11745452199) (lf 11745452199)) (node (lf 630857) (lf 81371108728852) (lf 630857) (lf 630857)) (node (lf 9224480056519836713138) (lf 990873289130475540) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1543675923) (lf 981891931620196380) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296319124) (lf 85769960357916) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798002144061472918) (lf 747672312182259720) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329235005) (lf 9002983975657512042532) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550643867) (lf 1135009371618508858) (lf 12550643867) (lf 12550643867)) (node (lf 516151) (lf 1080973869248479272) (lf 516151) (lf 516151)) (node (lf 139103053766813) (lf 7231862344203410636812) (lf 139103053766813) (lf 139103053766813)) (node (lf 3375389) (lf 882803388063383602) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3424599) (lf 7748542346939895201862) (lf 872488965)) (node (lf 56628540153895) (lf 9297969740255699828752) (lf 56628540153895) (lf 56628540153895)) (node (lf 1679437) (lf 9298086864632337252424) (lf 1679437) (lf 1679437)) (node (lf 1126030764498567338) (lf 747678909252026388) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11476770955) (lf 878301992559493136) (lf 11476770955) (lf 11476770955)) (node (lf 32439284424723) (lf 1135006070465789976) (lf 32439284424723) (lf 32439284424723)) (node (lf 981902380672499858) (lf 1004423677276291154) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 138554908754148) (lf 7969759141945038684196) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1220629) (lf 10939727912) (lf 1220629) (lf 1220629)) (node (lf 1107986675685277862) (lf 918820091528314908) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 8120901657) (lf 8117396129536604045320) (lf 8120901657) (lf 8120901657)) (node (lf 1007735) (lf 882796790993616934) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736280084) (lf 1135020368882270286) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 46734412128261) (lf 138546787287080) (lf 46734412128261) (lf 46734412128261)) (node (lf 843811) (lf 7231889365801174908940) (lf 843811) (lf 843811)) (node (lf 3309863) (lf 990889781804892210) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074183301) (lf 3260771) (lf 972892975481421906) (lf 11074183301)) (node (lf 1333096278779002888) (lf 9298077826646756917264) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 7315496973) (lf 9298140910026889052236) (lf 7315496973) (lf 7315496973)) (node (lf 7449927759) (lf 8117396136133673811988) (lf 7449927759) (lf 7449927759))) (node (node (lf 112710479093899) (lf 10939072536) (lf 112710479093899) (lf 112710479093899)) (node (lf 33538930286643) (lf 927853678659469336) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133264076821) (lf 630578721870413832) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577650871) (lf 7969822192339821985828) (lf 16577650871) (lf 16577650871))) (node (node (lf 810733704834072708) (lf 1080971124630487086) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12416630964) (lf 9298239962830412316700) (lf 12416630964) (lf 12416630964)) (node (lf 121510733373595) (lf 882780301003620360) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056893) (lf 9003001991155533185062) (lf 1056893) (lf 1056893))) (node (node (lf 990879889489035404) (lf 783705503086870544) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 98531217821732469624815622) (lf 927837186387722286) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8929278100447367282850) (lf 8117396131735627300876) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457327) (lf 7969903268128231079992) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208417415) (lf 3309941) (lf 11208417415) (lf 11208417415)) (node (lf 4093992973) (lf 900805692213133336) (lf 4093992973) (lf 4093992973)) (node (lf 7449731147) (lf 1135026961187029076) (lf 7449731147) (lf 7449731147)) (node (lf 2105585) (lf 9002893894868871446548) (lf 2105585) (lf 2105585))) (node (node (lf 11745239183) (lf 119859854393368) (lf 11745239183) (lf 11745239183)) (node (lf 33538661720085) (lf 138546787287064) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104419557713788998) (lf 6272631650169745866760) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16980599019) (lf 8117450188125295378468) (lf 16980599019) (lf 16980599019))) (node (node (lf 31337759285257) (lf 927848737836482614) (lf 31337759285257) (lf 31337759285257)) (node (lf 137451504287914) (lf 900819985864507432) (lf 137451504287914) (lf 137451504287914)) (node (lf 68725718605909) (lf 6272559594774731063308) (lf 68725718605909) (lf 68725718605909)) (node (lf 3211529) (lf 93465736609834) (lf 3211529) (lf 3211529))) (node (node (lf 999887088542466190) (lf 7526974222785304559632) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 4899528713) (lf 927840484922605620) (lf 4899528713) (lf 4899528713)) (node (lf 7986798663) (lf 891789699281633292) (lf 7986798663) (lf 7986798663)) (node (lf 3473723) (lf 1098987168514752572) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 909834884116725828) (lf 1597573)) (node (lf 3557105701) (lf 783705505637187600) (lf 3557105701) (lf 3557105701)) (node (lf 99740291233316286277107722) (lf 1135007169977974838) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1925227) (lf 7305649324896429572116) (lf 1925227) (lf 1925227))) (node (node (lf 109960827576454) (lf 3473791) (lf 109960827576454) (lf 109960827576454)) (node (lf 16040452263) (lf 918829986595848216) (lf 16040452263) (lf 16040452263)) (node (lf 925769) (lf 97860763222066) (lf 925769) (lf 925769)) (node (lf 68727597867093) (lf 747687702123823140) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3422773267) (lf 95668450738216) (lf 3422773267) (lf 3422773267)) (node (lf 1499191) (lf 783712102706954268) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 7231889363602151653384) (lf 66526426882133) (lf 66526426882133)) (node (lf 114852675792886373586534460) (lf 765703200144965670) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12550627467) (lf 112163272949836) (lf 12550627467) (lf 12550627467)) (node (lf 17181376672) (lf 112155823800360) (lf 17181376672) (lf 17181376672)) (node (lf 138553297944732) (lf 8117306059743079727116) (lf 138553297944732) (lf 138553297944732)) (node (lf 3490077) (lf 972875381952970802) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 9003002008747719229510) (lf 1409392645)) (node (lf 127005338427527) (lf 837748703581650960) (lf 127005338427527) (lf 127005338427527)) (node (lf 5167996941) (lf 963880279473832008) (lf 5167996941) (lf 5167996941)) (node (lf 8389501035) (lf 7969759133148945661972) (lf 8389501035) (lf 8389501035))) (node (node (lf 11476885643) (lf 927831143100301328) (lf 11476885643) (lf 11476885643)) (node (lf 92487031319405306755432466) (lf 100061195714584) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133264076883) (lf 1099000919389798492) (lf 51133264076883) (lf 51133264076883)) (node (lf 1135041812513980596) (lf 6789203550022498926628) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 46732801187861) (lf 878300895061114926) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 9298077833243826683932) (lf 1515577) (lf 1515577)) (node (lf 14564376776) (lf 891787497708158984) (lf 14564376776) (lf 14564376776)) (node (lf 2105595) (lf 91266713354278) (lf 2105595) (lf 2105595))) (node (node (lf 86322065875085) (lf 13087211604) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681115941660810297348) (lf 119854821228584) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 765688909715030028) (lf 1925349) (lf 1925349)) (node (lf 3424553) (lf 972878680487854136) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1105927) (lf 3178861) (lf 9003002018643323879512) (lf 1105927)) (node (lf 7181131819) (lf 9298086833846011674640) (lf 7181131819) (lf 7181131819)) (node (lf 59929625468941) (lf 981897974504915022) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194319) (lf 891794094777925652) (lf 16175194319) (lf 16175194319))) (node (node (lf 112710479093893) (lf 98966985670680) (lf 112710479093893) (lf 112710479093893)) (node (lf 33538661834789) (lf 1080976068271767576) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327672045637) (lf 6272559592575707807752) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710259515480) (lf 882795691481989156) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 5838675991) (lf 878301994975412276) (lf 5838675991) (lf 5838675991)) (node (lf 67624059232299) (lf 95663149137960) (lf 67624059232299) (lf 67624059232299)) (node (lf 138003407790235) (lf 909801898767892488) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249050865) (lf 7748434245155675324458) (lf 17249050865) (lf 17249050865))) (node (node (lf 221199) (lf 900799095143333904) (lf 221199) (lf 221199)) (node (lf 113812943986823) (lf 1080959575597416494) (lf 113812943986823) (lf 113812943986823)) (node (lf 7852564549) (lf 945832893065166860) (lf 7852564549) (lf 7852564549)) (node (lf 3277107) (lf 9002983986652628320312) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (node (lf 7315365925) (lf 981870486713761816) (lf 7315365925) (lf 7315365925)) (node (lf 131405532717199) (lf 1080981566367072342) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852679251) (lf 7748542319452104507412) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222791) (lf 89620666974236) (lf 11745222791) (lf 11745222791)) (node (lf 101716973740197) (lf 1135026961187029016) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415315) (lf 7231862342004387381256) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846315707) (lf 891802893421166628) (lf 16846315707) (lf 16846315707))) (node (node (lf 84626873552489231146975240) (lf 1135014320695902262) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4094124085) (lf 1080963973643681832) (lf 4094124085) (lf 4094124085)) (node (lf 6241820749) (lf 7231790286609372577804) (lf 6241820749) (lf 6241820749)) (node (lf 3440913) (lf 9002893906963499352106) (lf 3440913) (lf 3440913))) (node (node (lf 270365) (lf 702640714760290320) (lf 270365) (lf 270365)) (node (lf 48933166948361) (lf 981883680853753908) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023655) (lf 909804097791148044) (lf 2023655) (lf 2023655)) (node (lf 3547567) (lf 1098993765584617532) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3162451) (lf 945863681135755332) (lf 1597575)) (node (lf 98967120789636) (lf 7379508356586416799760) (lf 98967120789636) (lf 98967120789636)) (node (lf 129207314784459) (lf 1080966172667183162) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742763) (lf 8117306064141126238228) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885787659) (lf 734172510832263184) (lf 2885787659) (lf 2885787659)) (node (lf 1071952929991475342) (lf 900818886352863256) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1728595) (lf 122610311200828) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 8117315080136474017828) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013707411) (lf 107214597963816) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 7379517370382741323804) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401625) (lf 9002776794681489833992) (lf 5973401625) (lf 5973401625)) (node (lf 140754468946164) (lf 9002776811174164250662) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1286173) (lf 112158239719491) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 113255335444520) (lf 614467) (lf 614467)) (node (lf 1827031) (lf 6789149493632830849036) (lf 1827031) (lf 1827031)) (node (lf 3440927) (lf 7305793456577180106802) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630814725) (lf 3375457) (lf 9002956974950468698186) (lf 4630814725)) (node (lf 1035927981061849222) (lf 8855337954478412857360) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59929625469003) (lf 927853681478058060) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584194637) (lf 7969795161945964691476) (lf 7584194637) (lf 7584194637))) (node (node (lf 1155085) (lf 981891930814890000) (lf 1155085) (lf 1155085)) (node (lf 133603213615283) (lf 918836583665713176) (lf 133603213615283) (lf 133603213615283)) (node (lf 51132995625029) (lf 6272523563778688778248) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147479) (lf 8117369123332002562084) (lf 8121147479) (lf 8121147479))) (node (node (lf 83418980840616371454885892) (lf 918841538044854318) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 31339772715033) (lf 9298086840443081441308) (lf 31339772715033) (lf 31339772715033)) (node (lf 12765696388745191374922) (lf 990866690986704904) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2056439) (lf 7969876236634862157862) (lf 2056439) (lf 2056439))) (node (node (lf 121506840682645) (lf 1135024766928781398) (lf 121506840682645) (lf 121506840682645)) (node (lf 1026932878649893058) (lf 810743596075876398) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925351) (lf 7305712370893166362636) (lf 1925351) (lf 1925351)) (node (lf 3375405) (lf 7453367412465659838520) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4764852231) (lf 3408241) (lf 4764852231) (lf 4764852231)) (node (lf 837765199679471754) (lf 1134986279256752144) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121509793800333) (lf 963883578008715342) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 990873288056471572) (lf 16040911023) (lf 16040911023))) (node (node (lf 918820095354028164) (lf 107214866432024) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64324987412517) (lf 963883575726948376) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632900) (lf 7305577260705321746440) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13872528070710259286072) (lf 972867685371576356) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 12282159239) (lf 981883685752750132) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 837768490630152232) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029609626) (lf 9002956938666584981512) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3187075) (lf 7231952432688632627242) (lf 3187075) (lf 3187075))) (node (node (lf 1319067) (lf 963849490866044944) (lf 1319067) (lf 1319067)) (node (lf 8486430125394151096454) (lf 7600959377255090946100) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876165) (lf 1098955282677465100) (lf 1876165) (lf 1876165)) (node (lf 3408183) (lf 909834881834975292) (lf 3408183) (lf 3408183)))) (node (node (node (lf 40133852274697) (lf 3187075) (lf 40133852274697) (lf 40133852274697)) (node (lf 1351139265865924644) (lf 95660598951960) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 1071978770998018190) (lf 74771019038728) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846332147) (lf 9002920916466635718676) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187857) (lf 819744752848519196) (lf 1187857) (lf 1187857)) (node (lf 134702322573477) (lf 783712100156768284) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415255) (lf 8117306057544056471560) (lf 135804250415255) (lf 135804250415255)) (node (lf 9298289549712696230074) (lf 909817291930681380) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84628054252200188107194376) (lf 102265520816186) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107771) (lf 927843783054671912) (lf 8389107771) (lf 8389107771)) (node (lf 6241755165) (lf 7969660049559096819724) (lf 6241755165) (lf 6241755165)) (node (lf 3277077) (lf 8117540263416377835562) (lf 3277077) (lf 3277077))) (node (node (lf 10805813393) (lf 837748699420753936) (lf 10805813393) (lf 10805813393)) (node (lf 110514274869385) (lf 8855401024664405458996) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 9002956940865608237068) (lf 16040911015) (lf 16040911015)) (node (lf 3260741) (lf 120953527566396) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155655) (lf 3227975) (lf 7969885260326791331908) (lf 155655)) (node (lf 352291) (lf 963849490866176016) (lf 352291) (lf 352291)) (node (lf 119310502109321) (lf 1135006070466347060) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175112393) (lf 1098955282677858316) (lf 16175112393) (lf 16175112393))) (node (node (lf 79791760605869319544422404) (lf 3473789) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11142328850567594852366) (lf 112155286634520) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 925775) (lf 1004423672578670604) (lf 925775) (lf 925775)) (node (lf 16846315731) (lf 8117540251321749930004) (lf 16846315731) (lf 16846315731))) (node (node (lf 10805715085) (lf 927848736091652124) (lf 10805715085) (lf 10805715085)) (node (lf 134702322458773) (lf 927827290380107804) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571270) (lf 7231871349203642138632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70926889558077) (lf 9002956954059747770404) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 6107389979) (lf 1080966176089964602) (lf 6107389979) (lf 6107389979)) (node (lf 8389107741) (lf 927851479636181032) (lf 8389107741) (lf 8389107741)) (node (lf 68725718491165) (lf 6272631652368769122316) (lf 68725718491165) (lf 68725718491165)) (node (lf 3424537) (lf 828760191998033970) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597587) (lf 3490133) (lf 990899677409542212) (lf 1597587)) (node (lf 1368103) (lf 8043591143241168617488) (lf 1368103) (lf 1368103)) (node (lf 8634004080183119200394) (lf 918844283200045128) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250187) (lf 7231871355800711905300) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033517067) (lf 878297594512916496) (lf 5033517067) (lf 5033517067)) (node (lf 16107552912) (lf 981883680853491736) (lf 16107552912) (lf 16107552912)) (node (lf 133605092909203) (lf 1004423676470984774) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434676557187076642734132) (lf 765702100633337892) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14161240211) (lf 10939433000) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 7527172387765978988572) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426865689) (lf 828737102253850632) (lf 66526426865689) (lf 66526426865689)) (node (lf 1056891) (lf 8117396146029278461990) (lf 1056891) (lf 1056891))) (node (node (lf 51131384569869) (lf 1080977171206242382) (lf 51131384569869) (lf 51131384569869)) (node (lf 1728707) (lf 117653516222504) (lf 1728707) (lf 1728707)) (node (lf 942181) (lf 6567806579146423091212) (lf 942181) (lf 942181)) (node (lf 3309861) (lf 945853785531105330) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 9003002010946742485066) (lf 10000375941)) (node (lf 31338833158153) (lf 7896125277042280857616) (lf 31338833158153) (lf 31338833158153)) (node (lf 5167947789) (lf 112158239785036) (lf 5167947789) (lf 5167947789)) (node (lf 7584211047) (lf 7305739396888977145876) (lf 7584211047) (lf 7584211047))) (node (node (lf 81000833945388945089052676) (lf 1135014318145765392) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8929061900174174208146) (lf 963880277192015896) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327135158293) (lf 7453115184498247565320) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880247) (lf 7305739405685070168100) (lf 16577880247) (lf 16577880247))) (node (node (lf 85771907383428) (lf 963877534318641198) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279119897) (lf 981870488727535644) (lf 66524279119897) (lf 66524279119897)) (node (lf 138003542139091) (lf 7748515291257270468616) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058960071049438) (lf 8117540261217354580006) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 990879889489084564) (lf 138551552344184) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630279) (lf 900815588623450158) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 7231952416195958210572) (lf 1925315) (lf 1925315)) (node (lf 3359023) (lf 9002893914660080746552) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355786375) (lf 3539313) (lf 13355786375) (lf 13355786375)) (node (lf 4093992997) (lf 1134986279257047056) (lf 4093992997) (lf 4093992997)) (node (lf 120960037978252) (lf 1080981565829988436) (lf 120960037978252) (lf 120960037978252)) (node (lf 8657969261) (lf 7969876226739257507860) (lf 8657969261) (lf 8657969261))) (node (node (lf 5301985295) (lf 13086916632) (lf 5301985295) (lf 5301985295)) (node (lf 31339638464533) (lf 119852807913496) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587159) (lf 666607518889443336) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389615675) (lf 7453367401470543560740) (lf 8389615675) (lf 8389615675))) (node (node (lf 48929945346069) (lf 837769597188259894) (lf 48929945346069) (lf 48929945346069)) (node (lf 138001260109979) (lf 1080962874132037672) (lf 138001260109979) (lf 138001260109979)) (node (lf 8389369947) (lf 1098953083654602760) (lf 8389369947) (lf 8389369947)) (node (lf 3326211) (lf 882798990016872490) (lf 3326211) (lf 3326211))) (node (node (lf 1269903) (lf 702640709391581200) (lf 1269903) (lf 1269903)) (node (lf 48933166964805) (lf 8855355988668131672116) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 8117450174931155845132) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 1098986069003108412) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 7748542345840383574084) (lf 1138821)) (node (lf 1400995) (lf 1134986279256391696) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 927841586850152502) (lf 1663051) (lf 1663051)) (node (lf 15436906696) (lf 6789140490831622602772) (lf 15436906696) (lf 15436906696))) (node (node (lf 900799099506311300) (lf 3383707) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452175) (lf 131948911853592) (lf 11745452175) (lf 11745452175)) (node (lf 925773) (lf 1004421475165995044) (lf 925773) (lf 925773)) (node (lf 2007157) (lf 9003001981259928535060) (lf 2007157) (lf 2007157))) (node (node (lf 1812111379) (lf 1080971123422527516) (lf 1812111379) (lf 1812111379)) (node (lf 9002839869819446395028) (lf 1134992876326158364) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 9002758780282980319240) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658419804) (lf 990882085223497764) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698127515) (lf 1135014320964337722) (lf 14698127515) (lf 14698127515)) (node (lf 516143) (lf 109959216431144) (lf 516143) (lf 516143)) (node (lf 139103053652125) (lf 7305649320498383061004) (lf 139103053652125) (lf 139103053652125)) (node (lf 3391773) (lf 891810587452342322) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 9002956972751445442630) (lf 1409359877)) (node (lf 56628540137479) (lf 7379517363785671557136) (lf 56628540137479) (lf 56628540137479)) (node (lf 5167996997) (lf 1080973869248577608) (lf 5167996997) (lf 5167996997)) (node (lf 62129722712141) (lf 9002758786880050085908) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13624254603) (lf 837759150552727568) (lf 13624254603) (lf 13624254603)) (node (lf 63225878470707) (lf 900819985864507416) (lf 63225878470707) (lf 63225878470707)) (node (lf 1089988771729391762) (lf 122610042896472) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135041812513980596) (lf 8117333094534983532580) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 29139004497941) (lf 138549404860456) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107986675685277846) (lf 7896125283639350624284) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 66526426767385) (lf 828737105475076104) (lf 66526426767385) (lf 66526426767385)) (node (lf 1007727) (lf 945847186716327974) (lf 1007727) (lf 1007727))) (node (node (lf 85837127663781805736280076) (lf 117660831105108) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 97926681115943860034904130) (lf 1080981565829988392) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 942187) (lf 7305676342096147333132) (lf 942187) (lf 942187)) (node (lf 3326247) (lf 9003001997752602951730) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221666949) (lf 3309923) (lf 9002984000946279481426) (lf 13221666949)) (node (lf 1400875) (lf 927820693713305616) (lf 1400875) (lf 1400875)) (node (lf 59929625468997) (lf 1080976068808933452) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449731119) (lf 828743702544842772) (lf 7449731119) (lf 7449731119))) (node (node (lf 86321394720901) (lf 13086556184) (lf 86321394720901) (lf 86321394720901)) (node (lf 31339638579237) (lf 112155823800344) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610181) (lf 9002641686692668473352) (lf 64327403610181) (lf 64327403610181)) (node (lf 1112522164304265398) (lf 8117396144929766834212) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 98966516703364) (lf 95668451344430) (lf 98966516703364) (lf 98966516703364)) (node (lf 1531963) (lf 1134992876326813724) (lf 1531963) (lf 1531963)) (node (lf 138003407855819) (lf 9002893888271801679880) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658034801) (lf 1098969576329019430) (lf 8658034801) (lf 8658034801))) (node (node (lf 270363) (lf 810727101253746704) (lf 270363) (lf 270363)) (node (lf 98531217821735768159698950) (lf 927837188803641390) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852630117) (lf 828739304498331660) (lf 7852630117) (lf 7852630117)) (node (lf 3506479) (lf 909828287046959160) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355901063) (lf 3342709) (lf 13355901063) (lf 13355901063)) (node (lf 7315365931) (lf 918820090991050776) (lf 7315365931) (lf 7315365931)) (node (lf 5302214671) (lf 131949449314388) (lf 5302214671) (lf 5302214671)) (node (lf 1990771) (lf 7748524305053594992660) (lf 1990771) (lf 1990771))) (node (node (lf 13892722831) (lf 13087211544) (lf 13892722831) (lf 13892722831)) (node (lf 64325524299813) (lf 1080981565829988376) (lf 64325524299813) (lf 64325524299813)) (node (lf 12618104419557713788950) (lf 6567779555349635563528) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16980599003) (lf 882795694166409252) (lf 16980599003) (lf 16980599003))) (node (node (lf 48929945329673) (lf 107214598209590) (lf 48929945329673) (lf 48929945329673)) (node (lf 137451504287898) (lf 918834384642424872) (lf 137451504287898) (lf 137451504287898)) (node (lf 51133398294557) (lf 6567707499954620760076) (lf 51133398294557) (lf 51133398294557)) (node (lf 3326221) (lf 1098971775351881770) (lf 3326221) (lf 3326221))) (node (node (lf 1318945) (lf 7600761199080276983824) (lf 1318945) (lf 1318945)) (node (lf 48933166964745) (lf 7896134304032744914996) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912794663) (lf 9002902897670079692812) (lf 6912794663) (lf 6912794663)) (node (lf 3506491) (lf 990902974870536252) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138823) (lf 3178833) (lf 9002920942854914785348) (lf 1138823)) (node (lf 2751766533) (lf 783705508053106704) (lf 2751766533) (lf 2751766533)) (node (lf 120410416455883) (lf 918836584202731578) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449976939) (lf 7453223277486374420500) (lf 7449976939) (lf 7449976939))) (node (node (lf 109960827576452) (lf 3506559) (lf 109960827576452) (lf 109960827576452)) (node (lf 96218744414351) (lf 927837185984806936) (lf 96218744414351) (lf 96218744414351)) (node (lf 598033) (lf 1004423675128807474) (lf 598033) (lf 598033)) (node (lf 68727597867061) (lf 7231871364596804927524) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5570453523) (lf 98966985670696) (lf 5570453523) (lf 5570453523)) (node (lf 93694038668630720082395158) (lf 7600869292068403839004) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106603545) (lf 7305676339897124077576) (lf 48934106603545) (lf 48934106603545)) (node (lf 139105067245789) (lf 7969759143044550311974) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698111115) (lf 963882483530252364) (lf 14698111115) (lf 14698111115)) (node (lf 1597507) (lf 1080976068271767592) (lf 1597507) (lf 1597507)) (node (lf 1135028616763637916) (lf 738667311950757900) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3522845) (lf 990889780730888242) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 1098987168515063878) (lf 4630618117)) (node (lf 819750800901554310) (lf 7527172381168909221904) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132458688581) (lf 927853679062138956) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315742797) (lf 765693307761541140) (lf 7315742797) (lf 7315742797))) (node (node (lf 13624369291) (lf 927848735286345744) (lf 13624369291) (lf 13624369291)) (node (lf 102816619602099) (lf 1080963973643681816) (lf 102816619602099) (lf 102816619602099)) (node (lf 48933972369477) (lf 5460866824533992112136) (lf 48933972369477) (lf 48933972369477)) (node (lf 138554908639412) (lf 801730897652367396) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 83417800140907063963435012) (lf 819750800632234030) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772813353) (lf 8043708243428550230044) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777864) (lf 909801896486076424) (lf 1777864) (lf 1777864)) (node (lf 2105591) (lf 1098969576328626214) (lf 2105591) (lf 2105591))) (node (node (lf 121506572230805) (lf 138551552344148) (lf 121506572230805) (lf 121506572230805)) (node (lf 97926681115943859833552900) (lf 131949449314344) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 9002776796880513089548) (lf 1990885) (lf 1990885)) (node (lf 3457321) (lf 990893079265771576) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1006706695) (lf 3244397) (lf 1098997064119713880) (lf 1006706695)) (node (lf 102816082649227) (lf 981863889644453904) (lf 102816082649227) (lf 102816082649227)) (node (lf 121509793849541) (lf 1080977167783460942) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943823) (lf 909808493555843092) (lf 16040943823) (lf 16040943823))) (node (node (lf 702640716170477700) (lf 100066497314840) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538661834773) (lf 112158239719448) (lf 33538661834773) (lf 33538661834773)) (node (lf 51132995510293) (lf 6789068426640514777096) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259515448) (lf 891802890870947876) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5838921751) (lf 837768497676632116) (lf 5838921751) (lf 5838921751)) (node (lf 32439015923739) (lf 1080959575597105192) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675210) (lf 9002920909869565952008) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105597) (lf 801734199408476202) (lf 2105597) (lf 2105597))) (node (node (lf 188431) (lf 918813493921251344) (lf 188431) (lf 188431)) (node (lf 127008023060679) (lf 95665565368366) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564517) (lf 972854491232043020) (lf 7852564517) (lf 7852564517)) (node (lf 3309875) (lf 990893080339775544) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13745036271623) (lf 3449251) (lf 13745036271623) (lf 13745036271623)) (node (lf 7315169293) (lf 1080949679992307736) (lf 7315169293) (lf 7315169293)) (node (lf 1071978770998051014) (lf 1135024762164019286) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679219) (lf 7969903248337021779988) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706439) (lf 783715955829489692) (lf 13892706439) (lf 13892706439)) (node (lf 101716973740181) (lf 131949449314328) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748119) (lf 7305649318299359805448) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846250203) (lf 9002902910864219226148) (lf 16846250203) (lf 16846250203))) (node (node (lf 84628054252200188107210772) (lf 918836589504331834) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 33539064504349) (lf 100063611633704) (lf 33539064504349) (lf 33539064504349)) (node (lf 8389369941) (lf 7305577262904345001996) (lf 8389369941) (lf 8389369941)) (node (lf 3457297) (lf 891806191956049962) (lf 3457297) (lf 3457297))) (node (node (lf 2214797329) (lf 9297861653864642740240) (lf 2214797329) (lf 2214797329)) (node (lf 5973286921) (lf 1080962874132299828) (lf 5973286921) (lf 5973286921)) (node (lf 1892551) (lf 9002920912068589207564) (lf 1892551) (lf 1892551)) (node (lf 3178821) (lf 990910671452045372) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204363) (lf 3277139) (lf 9002956971651933814852) (lf 1204363)) (node (lf 125356406513826) (lf 7527082309176361648144) (lf 125356406513826) (lf 125356406513826)) (node (lf 120410282221707) (lf 1135009369000935482) (lf 120410282221707) (lf 120410282221707)) (node (lf 8255266891) (lf 738671709997269012) (lf 8255266891) (lf 8255266891))) (node (node (lf 5033271307) (lf 878287698908119056) (lf 5033271307) (lf 5033271307)) (node (lf 1433745) (lf 918833285130780696) (lf 1433745) (lf 1433745)) (node (lf 50033618231379) (lf 7248273468) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434676557187077582389300) (lf 747687705345048612) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14161191059) (lf 102265520603176) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 7527091322972686172188) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882073) (lf 801715504489578504) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153060609606975708) (lf 801731997163995174) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 15944730714125) (lf 1135019269370642508) (lf 15944730714125) (lf 15944730714125)) (node (lf 680003) (lf 981897974504865832) (lf 680003) (lf 680003)) (node (lf 1827023) (lf 747674507984289804) (lf 1827023) (lf 1827023)) (node (lf 3490079) (lf 7969876243231931924530) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9463472261) (lf 3408225) (lf 8117540281008563880010) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 900799098364952592) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132458688525) (lf 9298086866831360507980) (lf 51132458688525) (lf 51132458688525)) (node (lf 8389501005) (lf 801722104780570644) (lf 8389501005) (lf 8389501005))) (node (node (lf 1946263563) (lf 1080953530431176720) (lf 1946263563) (lf 1946263563)) (node (lf 102816619585683) (lf 102260219002904) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045651) (lf 6567671468958578475016) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147447) (lf 801730900873592868) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980840616371656237060) (lf 927837191689322542) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 66524279136297) (lf 981870486714220572) (lf 66524279136297) (lf 66524279136297)) (node (lf 12765561280206010400794) (lf 74774038937608) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2056431) (lf 882796793678037030) (lf 2056431) (lf 2056431))) (node (node (lf 121506840682637) (lf 1080983770423492698) (lf 121506840682637) (lf 121506840682637)) (node (lf 918844288368394372) (lf 7896017207143898185774) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1990887) (lf 7748434228663000907788) (lf 1990887) (lf 1990887)) (node (lf 3391789) (lf 7748515317645549535288) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4765048839) (lf 3441009) (lf 4765048839) (lf 4765048839)) (node (lf 1053944579064422562) (lf 963849493148254224) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 120960038027460) (lf 9298140911126400680014) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040714415) (lf 81371108704276) (lf 16040714415) (lf 16040714415))) (node (node (lf 918820095555379332) (lf 112161125400600) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 64324987412501) (lf 1080977167783411736) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632852) (lf 7453151213295266594824) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13872528070710125068344) (lf 990882084149493796) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 14429642887) (lf 98966986227764) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550600218) (lf 900818886352863272) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956382669815962) (lf 972852293551194120) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3219847) (lf 7305739408983605051434) (lf 3219847) (lf 3219847))) (node (node (lf 1319063) (lf 981863889643962384) (lf 1319063) (lf 1319063)) (node (lf 8486466154191170060422) (lf 8855337974269622157364) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876133) (lf 7305793435686459179020) (lf 1876133) (lf 1876133)) (node (lf 3424567) (lf 945863679390810172) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40134926016521) (lf 3219847) (lf 40134926016521) (lf 40134926016521)) (node (lf 1351139265865924620) (lf 98959536488472) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 8781650092016033906830) (lf 1004423672310235144) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 7969939277134040809492) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140957193) (lf 878301993364799516) (lf 1140957193) (lf 1140957193)) (node (lf 134702322573461) (lf 810733698323644444) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116164807) (lf 738665112927502344) (lf 135804116164807) (lf 135804116164807)) (node (lf 2072701) (lf 9002920925262728740900) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 107214866645050) (lf 1269787) (lf 1269787)) (node (lf 68723570860061) (lf 102260219002920) (lf 68723570860061) (lf 68723570860061)) (node (lf 8389369885) (lf 8117234002149041668108) (lf 8389369885) (lf 8389369885)) (node (lf 3293461) (lf 972870985248866346) (lf 3293461) (lf 3293461))) (node (node (lf 1319069) (lf 900799095143464976) (lf 1319069) (lf 1319069)) (node (lf 14564270279) (lf 963869284357554228) (lf 14564270279) (lf 14564270279)) (node (lf 16577781959) (lf 8117540246923703418892) (lf 16577781959) (lf 16577781959)) (node (lf 3293509) (lf 1098999263142838332) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155659) (lf 3260743) (lf 8117459212916736180292) (lf 155659)) (node (lf 417827) (lf 981863889644093456) (lf 417827) (lf 417827)) (node (lf 13490495625) (lf 837769594302578742) (lf 13490495625) (lf 13490495625)) (node (lf 131956832239816) (lf 6125057704176870785044) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 110510650499207) (lf 3506557) (lf 110510650499207) (lf 110510650499207)) (node (lf 11142328850567594819598) (lf 113254932480024) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 647185) (lf 122604942622732) (lf 647185) (lf 647185)) (node (lf 16846315699) (lf 972858890620960788) (lf 16846315699) (lf 16846315699))) (node (node (lf 720655664502898824) (lf 107212853379100) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 828761849185206420) (lf 85767544438812) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8191327264458147414166) (lf 7969741112153366380552) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329366109) (lf 8117540260117842952228) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361555) (lf 1080971125435793466) (lf 10537361555) (lf 10537361555)) (node (lf 11658900734477227950108) (lf 109956800512040) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 139103053766861) (lf 6789140486433576091660) (lf 139103053766861) (lf 139103053766861)) (node (lf 3473689) (lf 7969822200036403380274) (lf 3473689) (lf 3473689)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 9003002007648207601732) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 8855247882485865283600) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058123378647646346) (lf 8855365006862502707272) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846250155) (lf 7748380189865518874644) (lf 16846250155) (lf 16846250155))) (node (node (lf 9597722763) (lf 810737552788455440) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 1080962874132037656) (lf 1466419) (lf 1466419)) (node (lf 133605361344659) (lf 1004423676739420234) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104664576181) (lf 7231889378995314442276) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161436819) (lf 13086916648) (lf 14161436819) (lf 14161436819)) (node (lf 100617327796375) (lf 900805695434719260) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901705) (lf 7231952413996934955016) (lf 8120901705) (lf 8120901705)) (node (lf 1056887) (lf 828753598149492774) (lf 1056887) (lf 1056887))) (node (node (lf 85835946946058649289785356) (lf 1080977173353726030) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1613893) (lf 131948912214056) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 6789167508031340363788) (lf 876647) (lf 876647)) (node (lf 3326245) (lf 972875383295377458) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074117765) (lf 3539297) (lf 1098989367538319434) (lf 11074117765)) (node (lf 1333096278779019300) (lf 8855355968876922372112) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 7315628109) (lf 1135019264605585484) (lf 7315628109) (lf 7315628109)) (node (lf 7584211023) (lf 7453313349478921994260) (lf 7584211023) (lf 7584211023))) (node (node (lf 86321394720907) (lf 89620666875928) (lf 86321394720907) (lf 86321394720907)) (node (lf 8929061901273685835922) (lf 1080973869248479256) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133264076869) (lf 7969624018563054534664) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577781975) (lf 7453313358275015016484) (lf 16577781975) (lf 16577781975))) (node (node (lf 98966516703378) (lf 981880387217866798) (lf 98966516703378) (lf 98966516703378)) (node (lf 66524279021593) (lf 9298140883638609985564) (lf 66524279021593) (lf 66524279021593)) (node (lf 121510733439131) (lf 7969876220142187741192) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658067577) (lf 972868786225610790) (lf 8658067577) (lf 8658067577))) (node (node (lf 990879889489084556) (lf 702640708586242064) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98530627489893313900199942) (lf 7600977388355065577518) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990851) (lf 7453313345080875483148) (lf 1990851) (lf 1990851)) (node (lf 3408175) (lf 7969885253729721565240) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208351879) (lf 3178869) (lf 11208351879) (lf 11208351879)) (node (lf 2885984269) (lf 85764591550488) (lf 2885984269) (lf 2885984269)) (node (lf 1695823) (lf 117655797940308) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723052) (lf 8117450179329202356244) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9731956875) (lf 117658683621400) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864357) (lf 131948912214040) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254343) (lf 9002677715489687502856) (lf 65426915254343) (lf 65426915254343)) (node (lf 8255135803) (lf 7748515306650433257508) (lf 8255135803) (lf 8255135803))) (node (node (lf 48929945346057) (lf 878304194132918326) (lf 48929945346057) (lf 48929945346057)) (node (lf 138001260044443) (lf 98964099989544) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241869853) (lf 6051198665889813790732) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 972870983906459690) (lf 3350935) (lf 3350935))) (node (node (lf 1826971) (lf 6641530507245635469328) (lf 1826971) (lf 1826971)) (node (lf 40136939708425) (lf 918833288083767348) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927751) (lf 882782500026875916) (lf 7449927751) (lf 7449927751)) (node (lf 3391803) (lf 972886377069330492) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 7969903274725300846660) (lf 1204357)) (node (lf 1466531) (lf 7527055287578597376016) (lf 1466531) (lf 1466531)) (node (lf 99740291233317385855918146) (lf 1080963973643927606) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16108011720) (lf 738671706776043540) (lf 16108011720) (lf 16108011720))) (node (node (lf 900799099506311300) (lf 3408255) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452267) (lf 8053391384) (lf 16040452267) (lf 16040452267)) (node (lf 630801) (lf 1004423674189283364) (lf 630801) (lf 630801)) (node (lf 68727597867123) (lf 1098959680724369428) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3422724115) (lf 1134996726765027356) (lf 3422724115) (lf 3422724115)) (node (lf 1098977826827436180) (lf 7527055294175667142684) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777753) (lf 6789167505832317108232) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658288700) (lf 9003001990056021557284) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550627475) (lf 927853686511222860) (lf 12550627475) (lf 12550627475)) (node (lf 1515681) (lf 1135017065582231592) (lf 1515681) (lf 1515681)) (node (lf 138553297944780) (lf 7748371178268217606156) (lf 138553297944780) (lf 138553297944780)) (node (lf 3440925) (lf 909824986230259762) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483101701) (lf 3539287) (lf 8117540278809540624454) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 8855256889685120040976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6241755211) (lf 109959216529480) (lf 6241755211) (lf 6241755211)) (node (lf 7584194667) (lf 6789167512429386874900) (lf 7584194667) (lf 7584194667))) (node (node (lf 11476787339) (lf 878304191582781456) (lf 11476787339) (lf 11476787339)) (node (lf 92487031319406406334308386) (lf 918834384642424856) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1089990970752647314) (lf 1098997064119550015) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 138554908754100) (lf 765702103854563364) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 46731190542357) (lf 138551552344104) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107986675685179542) (lf 8855355975473992138780) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 103972048106303450790821912) (lf 9002839845076273135624) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 974959) (lf 972868784883204134) (lf 974959) (lf 974959))) (node (node (lf 85837127663780156267462668) (lf 119859854393428) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 97926090784102505085681668) (lf 117655797940264) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106994141370981130044981282) (lf 7969759128750899150860) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375401) (lf 1098976173398786098) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13221798021) (lf 3342691) (lf 9003002015344788996178) (lf 13221798021)) (node (lf 3959808043) (lf 8855364976076177129488) (lf 3959808043) (lf 3959808043)) (node (lf 51132458639373) (lf 9298239989218691383372) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194347) (lf 9002839851673342902292) (lf 16175194347) (lf 16175194347))) (node (node (lf 112709673787525) (lf 95668450738200) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339638579221) (lf 963882476215304216) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972254741) (lf 6051198663690790535176) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528440393817) (lf 828752498637864996) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1237015) (lf 1135002774548742190) (lf 1237015) (lf 1237015)) (node (lf 33539064487979) (lf 918829986595848232) (lf 33539064487979) (lf 33539064487979)) (node (lf 120410684874907) (lf 7969885227341442498568) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056889) (lf 801734196187250730) (lf 1056889) (lf 1056889))) (node (node (lf 270359) (lf 819734300642705424) (lf 270359) (lf 270359)) (node (lf 118211393167559) (lf 963865983540953134) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315693637) (lf 882782497342455820) (lf 7315693637) (lf 7315693637)) (node (lf 3522863) (lf 9002956965054864048184) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (node (lf 7315218445) (lf 927827290380009496) (lf 7315218445) (lf 7315218445)) (node (lf 7449731143) (lf 1135039055815114836) (lf 7449731143) (lf 7449731143)) (node (lf 7986913395) (lf 891794097328144404) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745222795) (lf 138549404860440) (lf 11745222795) (lf 11745222795)) (node (lf 64325524299797) (lf 117655797940248) (lf 64325524299797) (lf 64325524299797)) (node (lf 12618104419557713690646) (lf 6789140484234552836104) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16980598971) (lf 9002893903664964468772) (lf 16980598971) (lf 16980598971))) (node (node (lf 48932092846101) (lf 1080971125167358006) (lf 48932092846101) (lf 48932092846101)) (node (lf 137451504222362) (lf 927841584031383592) (lf 137451504222362) (lf 137451504222362)) (node (lf 68725718605901) (lf 6789068428839538032652) (lf 68725718605901) (lf 68725718605901)) (node (lf 3375377) (lf 7305793452179133595690) (lf 3375377) (lf 3375377))) (node (node (lf 2214830105) (lf 702640712344371216) (lf 2214830105) (lf 2214830105)) (node (lf 5973286981) (lf 8855364995867386429492) (lf 5973286981) (lf 5973286981)) (node (lf 13208400242012120989734) (lf 7748542315054057996300) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3326269) (lf 1098989367538040892) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 7969939303522319876164) (lf 1204359)) (node (lf 6778331173) (lf 6715425569931664982032) (lf 6778331173) (lf 6778331173)) (node (lf 129206509478091) (lf 8855355991966666555450) (lf 129206509478091) (lf 129206509478091)) (node (lf 8255283307) (lf 7748371182666264117268) (lf 8255283307) (lf 8255283307))) (node (node (lf 1138699) (lf 3539327) (lf 1138699) (lf 1138699)) (node (lf 131403384971407) (lf 95663149137944) (lf 131403384971407) (lf 131403384971407)) (node (lf 925713) (lf 97863783145522) (lf 925713) (lf 925713)) (node (lf 66528306045013) (lf 7305658340891777351716) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10134659219) (lf 107214463729704) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 8855247889082935050268) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973401673) (lf 7969759126551875895304) (lf 5973401673) (lf 5973401673)) (node (lf 141304224719069) (lf 8117333095634495160358) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698373275) (lf 981896882039767116) (lf 14698373275) (lf 14698373275)) (node (lf 565315) (lf 112158239719464) (lf 565315) (lf 565315)) (node (lf 138553297830044) (lf 9002749775282748817420) (lf 138553297830044) (lf 138553297830044)) (node (lf 3359007) (lf 97863783120946) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 7969939306820854759498) (lf 2483200005)) (node (lf 1035927981531652258) (lf 7600959357463881646096) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59928551710789) (lf 7896134317226884448332) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 801722101559345172) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624500363) (lf 107212048072720) (lf 13624500363) (lf 13624500363)) (node (lf 133602945179827) (lf 100063611633688) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327403610195) (lf 6051162634893771505672) (lf 64327403610195) (lf 64327403610195)) (node (lf 2023543) (lf 7231925407792333471780) (lf 2023543) (lf 2023543))) (node (node (lf 83418980840616371656237074) (lf 878301994572759086) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 31339772813337) (lf 8855364982673246896156) (lf 31339772813337) (lf 31339772813337)) (node (lf 1794139) (lf 945830694041911304) (lf 1794139) (lf 1794139)) (node (lf 2105583) (lf 7453367402570055188518) (lf 2105583) (lf 2105583))) (node (node (lf 121506572230797) (lf 981902379597906006) (lf 121506572230797) (lf 121506572230797)) (node (lf 125907840344261) (lf 1135039055815114792) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 801717703512834060) (lf 1876163) (lf 1876163)) (node (lf 3506473) (lf 101162318004280) (lf 3506473) (lf 3506473)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 1098999263142969436) (lf 2617319431)) (node (lf 129205167055019) (lf 1080943082922999824) (lf 129205167055019) (lf 129205167055019)) (node (lf 112713566560397) (lf 113257751412814) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 945837291111677972) (lf 16040943791) (lf 16040943791))) (node (node (lf 918813498284261508) (lf 107214597963800) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64325524299827) (lf 1135019264605519896) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672045589) (lf 666607515668217864) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643749955258445950812216) (lf 909817289648865316) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12282159251) (lf 107214463991860) (lf 12282159251) (lf 12282159251)) (node (lf 67623924949035) (lf 95665565057064) (lf 67623924949035) (lf 67623924949035)) (node (lf 8191345281055680184474) (lf 8117513223126915891208) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105585) (lf 9002812842170206535722) (lf 2105585) (lf 2105585))) (node (node (lf 516111) (lf 927820693310210064) (lf 516111) (lf 516111)) (node (lf 118210990497927) (lf 1135002771931168814) (lf 118210990497927) (lf 118210990497927)) (node (lf 6778560549) (lf 990868890009960460) (lf 6778560549) (lf 6778560549)) (node (lf 3326259) (lf 9003002001051137835064) (lf 3326259) (lf 3326259)))) (node (node (node (lf 40133852209159) (lf 3506553) (lf 40133852209159) (lf 40133852209159)) (node (lf 7315365901) (lf 85769960259608) (lf 7315365901) (lf 7315365901)) (node (lf 999912930287337614) (lf 1135026961187274842) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7718199347) (lf 8117477200926966628372) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892968591) (lf 878297595318222876) (lf 13892968591) (lf 13892968591)) (node (lf 134702591025331) (lf 1135039055815114776) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804250415303) (lf 7453223270889304653832) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846250171) (lf 7969903257133114802212) (lf 16846250171) (lf 16846250171))) (node (node (lf 84628054252196339615170568) (lf 918841538850160698) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 68723570860085) (lf 1135007169977434152) (lf 68723570860085) (lf 68723570860085)) (node (lf 6241820701) (lf 7453151215494289850380) (lf 6241820701) (lf 6241820701)) (node (lf 3490065) (lf 909820590465564714) (lf 3490065) (lf 3490065))) (node (node (lf 270361) (lf 810727101253877776) (lf 270361) (lf 270361)) (node (lf 119310502125765) (lf 98964100251700) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892519) (lf 7969939272735994298380) (lf 1892519) (lf 1892519)) (node (lf 3195205) (lf 118754504278076) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335435) (lf 3293523) (lf 8117540277710028996676) (lf 1335435)) (node (lf 125355399856260) (lf 7600869285471334072336) (lf 125355399856260) (lf 125355399856260)) (node (lf 129207314800843) (lf 7600977402648716738632) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 9002749779680795328532) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885804043) (lf 89619861667856) (lf 2885804043) (lf 2885804043)) (node (lf 1974447) (lf 927840484519739416) (lf 1974447) (lf 1974447)) (node (lf 102158438002440724053245970) (lf 909834881834975295) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676557187077582258228) (lf 9002758795676143108132) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 12013723795) (lf 107214866432040) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 819740899725983772) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973385289) (lf 7748434226463977652232) (lf 5973385289) (lf 5973385289)) (node (lf 140754468946140) (lf 828753594928267302) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 33537050976269) (lf 113262784577614) (lf 33537050976269) (lf 33537050976269)) (node (lf 1614019) (lf 1080977167783411752) (lf 1614019) (lf 1614019)) (node (lf 761945) (lf 7231871351402665394188) (lf 761945) (lf 761945)) (node (lf 3522847) (lf 882803390747803698) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000343173) (lf 3440993) (lf 972888577434910794) (lf 10000343173)) (node (lf 31338833174565) (lf 9298059812248247402512) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551710733) (lf 963882476215369804) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016824881924623630630988) (lf 9002812830075578630164) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1946296333) (lf 1080971122617221136) (lf 1946296333) (lf 1946296333)) (node (lf 6863008549520194945170) (lf 1080966172666970136) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51132995624981) (lf 6789032397843495747592) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986798647) (lf 9002812838871671652388) (lf 7986798647) (lf 7986798647))) (node (node (lf 99516339626131) (lf 927848737299611694) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524279136281) (lf 1080949679992766492) (lf 66524279136281) (lf 66524279136281)) (node (lf 12765696388745191374874) (lf 1098953083654209544) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2056415) (lf 9002893904764476096550) (lf 2056415) (lf 2056415))) (node (node (lf 121506572181645) (lf 1135026965952036954) (lf 121506572181645) (lf 121506572181645)) (node (lf 8412634141899923931268) (lf 810743598491795502) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 801717706734059532) (lf 1892547) (lf 1892547)) (node (lf 3440941) (lf 7969876246530466807864) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9597689991) (lf 3457393) (lf 9597689991) (lf 9597689991)) (node (lf 1053937981793255562) (lf 9298140877041540218896) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 112713499443340) (lf 1080977168320561230) (lf 112713499443340) (lf 112713499443340)) (node (lf 8855513644349823500462) (lf 1098959680723976212) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1171471) (lf 112163272884248) (lf 1171471) (lf 1171471)) (node (lf 33538930286629) (lf 113257751363608) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762974726248130400518164) (lf 7748299118475156291592) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056315) (lf 90167201726500) (lf 2056315) (lf 2056315))) (node (node (lf 14429905047) (lf 107214464286772) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124557991190806554) (lf 918833285130780712) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810525) (lf 9002983960264349253640) (lf 1810525) (lf 1810525)) (node (lf 3227907) (lf 7969822195638356869162) (lf 3227907) (lf 3227907))) (node (node (lf 1319055) (lf 1080943082922508304) (lf 1319055) (lf 1319055)) (node (lf 8486466157489704943750) (lf 900818889574252596) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443547845) (lf 7453367388276404027404) (lf 16443547845) (lf 16443547845)) (node (lf 3473719) (lf 972885277557686332) (lf 3473719) (lf 3473719)))) (node (node (node (lf 40134926082057) (lf 3375485) (lf 40134926082057) (lf 40134926082057)) (node (lf 1433647) (lf 100059182333976) (lf 1433647) (lf 1433647)) (node (lf 647245) (lf 801717703714160652) (lf 647245) (lf 647245)) (node (lf 16443662515) (lf 8117513229723985657876) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035172900632860393480) (lf 837759151358033948) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101716973625493) (lf 837755296490520604) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 9002749773083725561864) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727732084845) (lf 7969939285930133831716) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1946378251) (lf 963872585778118714) (lf 1946378251) (lf 1946378251)) (node (lf 4094074909) (lf 1080966172666970152) (lf 4094074909) (lf 4094074909)) (node (lf 68725718556749) (lf 666609717912698892) (lf 68725718556749) (lf 68725718556749)) (node (lf 3326229) (lf 990885383758381098) (lf 3326229) (lf 3326229))) (node (node (lf 1319057) (lf 918813493921382416) (lf 1319057) (lf 1319057)) (node (lf 119310502125705) (lf 981883682867068980) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781927) (lf 972854492574449676) (lf 16577781927) (lf 16577781927)) (node (lf 3342661) (lf 134148204101692) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 891820485607211076) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 1080943082922639376) (lf 1351843) (lf 1351843)) (node (lf 14564270217) (lf 918834385179476022) (lf 14564270217) (lf 14564270217)) (node (lf 16108011748) (lf 6272631656766815633428) (lf 16108011748) (lf 16108011748))) (node (node (lf 110510650499205) (lf 3539325) (lf 110510650499205) (lf 110510650499205)) (node (lf 91277957943849737030778894) (lf 5637472280) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7583948817) (lf 1004423673115541524) (lf 7583948817) (lf 7583948817)) (node (lf 16309182643) (lf 9002983966861419020308) (lf 16309182643) (lf 16309182643))) (node (node (lf 1204243) (lf 963877533110681628) (lf 1204243) (lf 1204243)) (node (lf 1098979476296319140) (lf 1080949679992406044) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798002144061571222) (lf 8117315064743311228936) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329366077) (lf 972867686713983012) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361547) (lf 102265521111098) (lf 10537361547) (lf 10537361547)) (node (lf 516155) (lf 963880277192015912) (lf 516155) (lf 516155)) (node (lf 121510733389981) (lf 738667308729532428) (lf 121510733389981) (lf 121510733389981)) (node (lf 3490073) (lf 9002839868166017318962) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1089541) (lf 3408215) (lf 1098986069003436100) (lf 1089541)) (node (lf 30239321546759) (lf 810727105817378832) (lf 30239321546759) (lf 30239321546759)) (node (lf 8634058124478159274122) (lf 927851482454802504) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772246187) (lf 7969741118750436147220) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403029131) (lf 819744752043212816) (lf 10403029131) (lf 10403029131)) (node (lf 32439284441139) (lf 98964099989528) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089990970954113218) (lf 122609103372362) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104664461493) (lf 7305676355290286866468) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7748434236364146507923) (lf 119857706909736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 828762948696850582) (lf 7600977378459460927516) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 5973286937) (lf 7969822176946659196936) (lf 5973286937) (lf 5973286937)) (node (lf 1056879) (lf 9002839861568947552294) (lf 1056879) (lf 1056879))) (node (node (lf 85837127537679366701088780) (lf 113262784872526) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 55531042086981) (lf 8053751848) (lf 55531042086981) (lf 55531042086981)) (node (lf 942183) (lf 765688906493804556) (lf 942183) (lf 942183)) (node (lf 3162407) (lf 9002983983354093436978) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3162467) (lf 8117540285406610391122) (lf 13221601413)) (node (lf 1333096278779019272) (lf 918813496874467344) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 6241755149) (lf 963882478497087564) (lf 6241755149) (lf 6241755149)) (node (lf 7584210991) (lf 7748461254658811691028) (lf 7584210991) (lf 7584210991))) (node (node (lf 112709673787531) (lf 107212852920344) (lf 112709673787531) (lf 112709673787531)) (node (lf 1482805) (lf 109959216431128) (lf 1482805) (lf 1482805)) (node (lf 64327672078421) (lf 8117197971152999383048) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577781943) (lf 7748461263454904713252) (lf 16577781943) (lf 16577781943))) (node (node (lf 98966046916740) (lf 981891932828155950) (lf 98966046916740) (lf 98966046916740)) (node (lf 12416639157) (lf 1080949680529866780) (lf 12416639157) (lf 12416639157)) (node (lf 138003542139083) (lf 8117450172732132589576) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067569) (lf 9002983976757023670310) (lf 8658067569) (lf 8658067569))) (node (node (lf 990878240020267148) (lf 79167521751056) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217785703672605851654) (lf 918829987132964910) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990819) (lf 7969822179145682452492) (lf 1990819) (lf 1990819)) (node (lf 3440943) (lf 891813888537444408) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13355835527) (lf 3277173) (lf 13355835527) (lf 13355835527)) (node (lf 7315218469) (lf 810733698323546136) (lf 7315218469) (lf 7315218469)) (node (lf 5302214727) (lf 1080983764853276756) (lf 5302214727) (lf 5302214727)) (node (lf 1974511) (lf 882786898073387028) (lf 1974511) (lf 1974511))) (node (node (lf 9731956871) (lf 117660831105048) (lf 9731956871) (lf 9731956871)) (node (lf 64325255864341) (lf 8053751832) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426781003847) (lf 6125057697579801018376) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599027) (lf 7969876235535350530084) (lf 16980599027) (lf 16980599027))) (node (node (lf 18143619751945) (lf 918841538581725238) (lf 18143619751945) (lf 18143619751945)) (node (lf 102816283967642) (lf 1135006070465789992) (lf 102816283967642) (lf 102816283967642)) (node (lf 51133398294605) (lf 6124985642184786214924) (lf 51133398294605) (lf 51133398294605)) (node (lf 3178761) (lf 990885382684377130) (lf 3178761) (lf 3178761))) (node (node (lf 1237135) (lf 7379400270195359711248) (lf 1237135) (lf 1237135)) (node (lf 5973286983) (lf 9298077846437966217268) (lf 5973286983) (lf 5973286983)) (node (lf 7449927719) (lf 9002893890470824935436) (lf 7449927719) (lf 7449927719)) (node (lf 3440955) (lf 108858899480636) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 8117477227315245695044) (lf 1335429)) (node (lf 1351717) (lf 7600842263873569800208) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 100063611879478) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16107995336) (lf 7231862348601457147924) (lf 16107995336) (lf 16107995336))) (node (node (lf 109960357789828) (lf 3441023) (lf 109960357789828) (lf 109960357789828)) (node (lf 11745419407) (lf 138546786926616) (lf 11745419407) (lf 11745419407)) (node (lf 7583932433) (lf 1004423674323501094) (lf 7583932433) (lf 7583932433)) (node (lf 68727597867109) (lf 6272640672762163413028) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5570207763) (lf 1135014318951071772) (lf 5570207763) (lf 5570207763)) (node (lf 1098979476296204436) (lf 7600842270470639566876) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 5973401685) (lf 765686707470549000) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672121417788) (lf 1098968476817391652) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698111123) (lf 112161125466188) (lf 14698111123) (lf 14698111123)) (node (lf 2105529) (lf 927853678659469352) (lf 2105529) (lf 2105529)) (node (lf 121510666272924) (lf 7969732107153134878732) (lf 121510666272924) (lf 121510666272924)) (node (lf 3473693) (lf 945853783786094642) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630585349) (lf 3277145) (lf 972886378411655238) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 819734305072136208) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7315497035) (lf 1135017065582329928) (lf 7315497035) (lf 7315497035)) (node (lf 68726792478797) (lf 765693304540315668) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13624270987) (lf 918841536031588368) (lf 13624270987) (lf 13624270987)) (node (lf 92487031301390908245950482) (lf 927841584031383576) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929206034056095482002) (lf 122610311331932) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 134706416615604) (lf 9002776810074652622884) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 46732801155093) (lf 810743601377476654) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107986125593821334) (lf 918820093944234012) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777878) (lf 882780298319200264) (lf 1777878) (lf 1777878)) (node (lf 14093889000144529899582) (lf 990883183661121574) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 85837127663781805736230924) (lf 131954482479188) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 97926681079912863791333380) (lf 1080983764853276712) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 8117333081340843999244) (lf 1892581) (lf 1892581)) (node (lf 3408169) (lf 882806686598266936) (lf 3408169) (lf 3408169)))) (node (node (node (lf 7231862348606289805445) (lf 3457383) (lf 990910672525819992) (lf 7231862348606289805445)) (node (lf 3959775243) (lf 927820696129224720) (lf 3959775243) (lf 3959775243)) (node (lf 59928551661581) (lf 1135019264605880396) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194343) (lf 882786895388966932) (lf 16175194343) (lf 16175194343))) (node (node (lf 112710479126669) (lf 107214061027352) (lf 112710479126669) (lf 112710479126669)) (node (lf 64325255864371) (lf 981896874993221656) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327403610133) (lf 6124985639985762959368) (lf 64327403610133) (lf 64327403610133)) (node (lf 70926621122649) (lf 9002839860469435924516) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 3691192343) (lf 1135014320159031342) (lf 3691192343) (lf 3691192343)) (node (lf 67624059232307) (lf 927837185984806952) (lf 67624059232307) (lf 67624059232307)) (node (lf 138003407855771) (lf 9002902895471056437256) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056881) (lf 7231925411090868355114) (lf 1056881) (lf 1056881))) (node (node (lf 221207) (lf 837748699420622864) (lf 221207) (lf 221207)) (node (lf 127007486189767) (lf 981880382318870574) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315693605) (lf 891789696731414540) (lf 7315693605) (lf 7315693605)) (node (lf 3162419) (lf 972878681830260792) (lf 3162419) (lf 3162419)))) (node (node (node (lf 7305658333200028598407) (lf 3375481) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4093943821) (lf 85767544340504) (lf 4093943821) (lf 4093943821)) (node (lf 7449731087) (lf 138546787582036) (lf 7449731087) (lf 7449731087)) (node (lf 8255348851) (lf 9002902902068126203924) (lf 8255348851) (lf 8255348851))) (node (node (lf 13892706443) (lf 138551552344088) (lf 13892706443) (lf 13892706443)) (node (lf 64324987297813) (lf 1080983764853276696) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748167) (lf 738665109706276872) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315739) (lf 7969885242734605287460) (lf 16846315739) (lf 16846315739))) (node (node (lf 48932092846089) (lf 1135007172595253302) (lf 48932092846089) (lf 48932092846089)) (node (lf 1126002723126591642) (lf 100061195714600) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 68725718605853) (lf 666609714691473420) (lf 68725718605853) (lf 68725718605853)) (node (lf 3408145) (lf 882798992701292586) (lf 3408145) (lf 3408145))) (node (node (lf 2214830097) (lf 8855139796094808195088) (lf 2214830097) (lf 2214830097)) (node (lf 4899512329) (lf 927840487338524724) (lf 4899512329) (lf 4899512329)) (node (lf 1958119) (lf 8117477196528920117260) (lf 1958119) (lf 1958119)) (node (lf 3350935) (lf 115455969345596) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335431) (lf 3244369) (lf 8117513256112264724548) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 6862999522521609830416) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 113813212455051) (lf 927843785873408058) (lf 113813212455051) (lf 113813212455051)) (node (lf 7315742795) (lf 7969732111551181389844) (lf 7315742795) (lf 7315742795))) (node (node (lf 1006739467) (lf 95668450910254) (lf 1006739467) (lf 1006739467)) (node (lf 131403384938639) (lf 819754091852234776) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396716463577138528272) (lf 122610042732604) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 66528305913909) (lf 7969741127546529169444) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10403094675) (lf 100066497314856) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 810733702887145500) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901719) (lf 765686710691774472) (lf 8120901719) (lf 8120901719)) (node (lf 1153060609606975708) (lf 765703203366191142) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 8043618171440365453450) (lf 1080976073842098252) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 581699) (lf 1135019264605519912) (lf 581699) (lf 581699)) (node (lf 1827035) (lf 6272640659568023879692) (lf 1827035) (lf 1827035)) (node (lf 3408159) (lf 1098976173398392882) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 8117513259410799607882) (lf 4630683653)) (node (lf 1035923583015338118) (lf 900799095949033488) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 8855365009061525962828) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389533805) (lf 7231925398996240449556) (lf 8389533805) (lf 8389533805))) (node (node (lf 7453250302387237781643) (lf 963877532305375248) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102816485367955) (lf 1135007169977434136) (lf 102816485367955) (lf 102816485367955)) (node (lf 48933972369429) (lf 6124949611188743929864) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147495) (lf 7969795170742057713700) (lf 8121147495) (lf 8121147495))) (node (node (lf 83418980840614172431630340) (lf 837765199141748782) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279136309) (lf 927827293198991388) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398278219) (lf 972852292208787464) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105567) (lf 7748515307749944885286) (lf 2105567) (lf 2105567))) (node (node (lf 88521223348365) (lf 1080981571400237142) (lf 88521223348365) (lf 88521223348365)) (node (lf 112713432342661) (lf 138546787581992) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 7231925394598193938444) (lf 1876131) (lf 1876131)) (node (lf 3522857) (lf 1098979471933276216) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4764803079) (lf 3375473) (lf 4764803079) (lf 4764803079)) (node (lf 129205167022219) (lf 79172890951696) (lf 129205167022219) (lf 129205167022219)) (node (lf 121509793849485) (lf 1135020364117213262) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911055) (lf 972858889278554132) (lf 16040911055) (lf 16040911055))) (node (node (lf 918820095555379338) (lf 102265520603160) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 29140480991253) (lf 113255335444504) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 7231790284410349322248) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872496543863466033208) (lf 945846087204700196) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14429642899) (lf 963869287243235380) (lf 14429642899) (lf 14429642899)) (node (lf 94902964506261946789871642) (lf 819754091852234792) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9224371956933029675162) (lf 945830695786921992) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162371) (lf 828755793951522858) (lf 3162371) (lf 3162371))) (node (node (lf 10551816850932691550222) (lf 79170474541072) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 8486466157489772093634) (lf 837768494790950964) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2007269) (lf 76973062193164) (lf 2007269) (lf 2007269)) (node (lf 3359031) (lf 891820483057057852) (lf 3359031) (lf 3359031)))) (node (node (node (lf 22541666230281) (lf 3539321) (lf 22541666230281) (lf 22541666230281)) (node (lf 1351112876378849292) (lf 1134992876326060056) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 1071978770998050958) (lf 1135039055815180400) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577896691) (lf 909808495837659156) (lf 16577896691) (lf 16577896691))) (node (node (lf 7600842263877932630150) (lf 810737553593761820) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 99517816152213) (lf 138546787581976) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 7969732104954111623176) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846119099) (lf 8117477209723059650596) (lf 16846119099) (lf 16846119099))) (node (node (lf 84628054252200188107210760) (lf 927848738104918074) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124061) (lf 918836583665713192) (lf 4094124061) (lf 4094124061)) (node (lf 8389369933) (lf 7748299120674179547148) (lf 8389369933) (lf 8389369933)) (node (lf 3178773) (lf 945849387484594218) (lf 3178773) (lf 3178773))) (node (node (lf 270353) (lf 819734300642836496) (lf 270353) (lf 270353)) (node (lf 13490512069) (lf 1135006070466052148) (lf 13490512069) (lf 13490512069)) (node (lf 16040911047) (lf 945832894810177548) (lf 16040911047) (lf 16040911047)) (node (lf 3227973) (lf 1098997064119550012) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597579) (lf 3391829) (lf 972885278900027460) (lf 1597579)) (node (lf 1026919682161262724) (lf 810727103401459728) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8634058124478226456770) (lf 918844280784126024) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943819) (lf 6789149498030877360148) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033287691) (lf 107212047712272) (lf 5033287691) (lf 5033287691)) (node (lf 16174669969) (lf 98961684070424) (lf 16174669969) (lf 16174669969)) (node (lf 102158438020455122562727954) (lf 1004423676336767044) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434528969722038816768052) (lf 6567806592340562624548) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14161207443) (lf 112161125400616) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669491) (lf 819740902141902876) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120901717) (lf 801715507710803976) (lf 8120901717) (lf 8120901717)) (node (lf 139105000128732) (lf 7231952430489609371686) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 51129237020685) (lf 963883583041880142) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630403) (lf 113257751363624) (lf 1630403) (lf 1630403)) (node (lf 1585337443753328672) (lf 747674511205515276) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3178789) (lf 9002893911361545863218) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074084997) (lf 3473761) (lf 9002983996548232970314) (lf 11074084997)) (node (lf 22542605918217) (lf 7600977371862391160848) (lf 22542605918217) (lf 22542605918217)) (node (lf 6241755205) (lf 981896874993287244) (lf 6241755205) (lf 6241755205)) (node (lf 1957999) (lf 828743699323617300) (lf 1957999) (lf 1957999))) (node (node (lf 5167521805) (lf 107212048367632) (lf 5167521805) (lf 5167521805)) (node (lf 8929061901273753084066) (lf 918844280247222296) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327135158341) (lf 630578718649188360) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986667575) (lf 828752495416639524) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339626117) (lf 95668451049518) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339638497305) (lf 85769960718364) (lf 31339638497305) (lf 31339638497305)) (node (lf 12765696388745191309338) (lf 7305793433487435923464) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2023663) (lf 909818391442309158) (lf 2023663) (lf 2023663))) (node (node (lf 720662262378037388) (lf 131954482544752) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1026930679425286276) (lf 819750795330633774) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892515) (lf 9002812825677532119052) (lf 1892515) (lf 1892515)) (node (lf 3457325) (lf 8117450199120411656248) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 10134560903) (lf 10134560903)) (node (lf 1053944578863022218) (lf 1080943083460100112) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 120960038027404) (lf 9298239990318203011150) (lf 120960038027404) (lf 120960038027404)) (node (lf 1974385) (lf 7305793440084505690132) (lf 1974385) (lf 1974385))) (node (node (lf 3154255887) (lf 113262784528408) (lf 3154255887) (lf 3154255887)) (node (lf 33538930286613) (lf 1135020364117164056) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 7969660047360073564168) (lf 1761367) (lf 1761367)) (node (lf 8389615723) (lf 1098968476816998436) (lf 8389615723) (lf 8389615723))) (node (node (lf 963870385950048390) (lf 1135006073083625524) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 102816351084699) (lf 927840484519739432) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241869909) (lf 990866692060708872) (lf 6241869909) (lf 6241869909)) (node (lf 3285391) (lf 8117396148228301717546) (lf 3285391) (lf 3285391))) (node (node (lf 1826977) (lf 79172890460176) (lf 1826977) (lf 1826977)) (node (lf 1646665) (lf 7600977391653600460852) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 7748515293456293724172) (lf 16443547813) (lf 16443547813)) (node (lf 3506487) (lf 990899676335603772) (lf 3506487) (lf 3506487)))) (node (node (node (lf 79791760533807327459983364) (lf 3391869) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11142112669538808283150) (lf 102258474024984) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7583948877) (lf 882782497342480396) (lf 7583948877) (lf 7583948877)) (node (lf 16577880275) (lf 945837292856688660) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956877) (lf 878304192388087836) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025317) (lf 900805692213231644) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164759) (lf 6272640657369000624136) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727732084797) (lf 8117513238520078680100) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 3959660571) (lf 963877535123947578) (lf 3959660571) (lf 3959660571)) (node (lf 8389107765) (lf 102262634922024) (lf 8389107765) (lf 8389107765)) (node (lf 51132995575837) (lf 9002677717688710758412) (lf 51132995575837) (lf 51132995575837)) (node (lf 3375385) (lf 9003001993354556440618) (lf 3375385) (lf 3375385))) (node (node (lf 303139) (lf 927820693310341136) (lf 303139) (lf 303139)) (node (lf 13490512009) (lf 9298140896832749518900) (lf 13490512009) (lf 13490512009)) (node (lf 15503777959) (lf 9002983962463372509196) (lf 15503777959) (lf 15503777959)) (node (lf 3162439) (lf 7453376426261984362564) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p31823 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43ba14bc743052e07a28cbc06d0bfe0f72076c0f101da00921d8c3950761465600885b50439464e2de801921dd43d624590f4a323464425a84cf099639828c8d191098612fc73151919cf6135c80a4f378dd6162438d44ab874612aa713cf371e72135c7134f37899e132c7114e25a322389426b8f36a323130c25f8e22a31f081c2fa9077001208e28c6c4c3202d460e3a69183093620c4419888b110220e441391132317073427551898e9a147c2ba917103e2461e42281a90f271fc43c95185835209d40d3518383061b948c0c49b0a7945fe3768368877f09541b4404180820efa8bec5f50c151936327864d0b9145ee0c28024a2f307c42ba91778e9a444c3689175907a21c64398870a2e307c42ba859e998f45c466381a1034632ca663cce1033a331a8b9c5f50c0d45c666a8cbf033e34e28b7c06122db00f4044516b886a113c6f9511d8bc244728b4ce69204212dc80d51679d164094260904ca2cb0e5401b8137223e0ec2255c6870955458e2cc86c507a614227a0ce2b1e82130479e4ff19cba3fc42608fe2895704942555161974e2b9c03b8a56a2bf2b1c03b8a3aa2bb060424d853aa2b70e8431385c8a2b3010c04950b1808e42c21e0c04d0781455e08d84aca2ab004400c8088a2a700f40a19151802a02228a7c5990a5d4536162802504a606441b6514b8e6a1c728a4c0610471451e2cb8599094d45162fe85f90e850abe10282aea2870e8c08d84aaa2831bb41b550db8ea2436a89fc753072144f61d184aaa27740242339012a10708242fa82348f87420c3e1513983f2162c89a51378dda0db289ac189038944ce31380b504bd19663a286930e19195632c86550b910eb61ca83aca26344c40b7816b1ad944c66e381691af144be89791311bc610d47005131a25e44c42198de4a26310e4897cdf11bde112c6ee512d888e44ae2218431201d3d766868e2d02d63d72894c7470e1910ee21d84372045449e01991258b9a0eca3fdc8370ff5087e2f0804d043d1dee41b877aa24719a433387428433011410c5121872a11340cf90b321ae447e3fe877d8fde1df288ec04d043935566aa8d61097e351a88dc5b90b761be288cc5b10b661be2836c5ff20d9445e09881a8a22b079c14c42318e7608c414c51138a3e167a888c7530e39442610383032211443e1ca84410b9a0eba886c7cf0eed442e0b584cf026d1f3e43c87cea213012410f510781d6041278fcf1f048609047494f1f9e3e08fc7605105a20a174c2e79026a20b3bac2e58eeca2070494257431787120c5a880c02f075e01fc3b4c7690fe943fe2878519159543f601783ae846f08240368291046d43ee0558420a1f3062c0c38420a1ef16648398025030a07a287ac495090628fa879c88b0f8543c641d878b91021e2a84fc529213d437e35d90de81b71ba437385c881af035c00580daa1df082411b50ed8156108a836c20920d943ae2eb8606a1d31bac2c4871ca1cf060429f44778b3603d423b50e581561092420c8431081438e2ed90e1808a087286fc389044a191c14281d30631437637a90db8c9a1d0a86cc5970dee1d0a0e4c687024a0b020e3c1c703b2072286bc2db09ae043409c50d58bd6016c1e450d381021e863d0876990f61da2868cec91f9e433e1388fb0a19b040404450cb9f62176c76482711f9d43263768742a18f2094445877ea18b1d643f950c38e0a135435050c18076040406a50bf81a606c40db81e8a17b1fdc429c86d10a542ee2db85b104b942e638386a08ebf1d7c43386a0a16f1b240ae832a9017202c43c87f2a16b06f40a150b38ba200dc26b83b2a16311641e050af8986043c09c50ad8d92057428350ab83e2075c2cf8795111620e23bcc8550ef142a602383bca14f054435c8177214b1b64851c787108621d2850c4070121427e1c4814f0d760c6484ec6d921371f5c445886e8297176c10d4145829600340a240938152034a048c0930012024284ac3a1212942662fa832100d208e284bd08b0281425631380b50845424e1ce8401077d424637a8368a11f02a4144825ca11b050400d908b0206034a845c117022a07a2844c5010d9511de32d8476a10f166c32d847a8e4309ac75543bb873a0eea38fc71f0e621c823d5c59b08ed1d963b287aa8f531ea4403c837100d421614482a2a107222c42b508190f2202a3ffc39d07811d663ac87fea0ff0e742f083c0a0f30e7483c481b8eb62032400c75f10351f463af87d08eb71d6c400507d840e0bf410c507b873a0efa83cc5dd07810876103821c8f4f21e43d35077840e176c10e4221840e088283ac2070bb608823b9c85f0ee541ce0ab815b004941c60ac8155004941be375818b0aad41b60368238a0d7165c209847683ab07540e886e306b61c3c834c7e3111621f2833c0ad05160982832c2f302320b02359c0bd01f91ab635985b30d59418e290851f0a1e2bb2830c1db03c20712623cad30a32311a82fc187031610927c1c7370e6a0e7c1d0847a9d63113c7ec42cf83ba078c0e242cb9faa0bac76542c985923e0c1678edf05963e5a164ceb105c20b2416e8ebca0bb1cc47c3c18906d50b3e16782e51d653e0e7c18eb19f0e0b541758eb09f0f3b3c1688f869f073afc7c182d91f6d416e24a8a329473123451c50598e6e019403481e8a0af011c82b41498086052282bc4550781) (ReplayFast.packedGroup 6 0x1b043a152298de20dac340c6810e85489e3258282a44b07ec89a422180920882911c6f506d945de2ae856322ee0712910c55d0aca1c743758bfca43f05fc90ec6e306b5486e2ee907aa43309341ad5217905213b290ac6eb23db062c8f643bb808e0eea907c7a50ff914fe907853ea4271bdc2ad52118816117a907c8310f1148360ca8558a4171e2c3cb52098e1e221e3c98886a40f060c372835aa40b36b41398f7aa407102c2098bfd0dc214e438684b517e9439e205841321ce2ff2900c5f5240147fe2ae91fea403018487751ff8dc61d242c38bfd17ea060c1ad87eb0fc621043f7887d0b3e14f425a870ca3fb47745b251fb8bea43ba8fcc18b0ab147de2ff83daa3eb078c08251f3830215bc8f8c6e10a7d47be3f78884a3db104c2ac51eb8a422a9a8f4c41308ed473642b90f30fc6473414141d58dc61c3c0ea887d21e60a0a8f3c41323cb065437b8558a3c707c42bd81810dc21c3c44288410fde167c29f851908162fec8f0c3cd08e9477e1e684790e7e14228eec077154d476e3a186770d5d47661268282a3af43c40d551d583e21d3c2418bef01d6441c05c8457035611d43c583cd10762fec287859ea3a705fc0d551d1815603628e7c2a11801070609481c0a39b07441ad518183021b848c051cb908221828e4c64b0509471e2fa9148a38b1b8429e51c390ce213a8e0c59f0e1e46fe433883aa363033c0e051018ca241ac88087aaa34b1fec3cd5199809241d28c1c46308ba104c2c85179909220e28bbc18b17f945a602e805f03d145363b0879aa24f075c42651258ca211e2890c03b01a6444e0098088a21717448d2510197fa102c873c6e121cd43f601f9074a1bf1d2486dc57b0b3d435e09286870585430e106914ca11b010c84650bf808642fa853c2092361427e35c9182a11f147c8bb4895872a4402449c33b21bd224628d90a6911f08248cc488d8a3e45e2445d19122d12206015910a90ff1d34889487b8b96430a43cc33d213d1ace0f786b2887710f421d4873889e449a436c6e921b5217e1ca912490870e5487e4837806e448241ac03721ad1fc6105908e85070e2c14143c9872e0f2218cc389063108b6100822c845f0804117428587160a1213fc38b04fd103e1cc840e862b0e2418a431387120c4a143c38b050d0a061c58280842f07fc10b42b1840a0ac2156c20505590ebe1ca83ae87570e541d543b3872a0eca24ec39b09390f161cb83c4878f0e5c1e343cb872e0f2a3ccc7f10f311f863f887e08f9b1fc43e647c18fe21f023dbc7f10f6d075e42181d69047210c411479190861e423f7c84310691dd642187748f0f210c3c340078fde001a3f6c7ef0fd91e963f787a48ed71fbc3b547d58fde1f523b0c8370ec1207641b881c8bdb217c2f6485d90be21723e4c85f0f911efe42f87be8f67217c3d9482190e62082414c8731051219e440887e90672204419481f9102207a3f2c8810fc91eee44087ba9093222c424476391161d8a418c88b1061209644588248fc7222c3f147d791161f5a42ac85510cd20be42a882e902f21b440b480f90da203a40ac87b1029211e43c88468eaf21e43ab481990f22062397c8910e5d222644a872e909f2234397484d91261cba425c88f0e5d2126444872e8bdb213c2f645ad909216b2423c8470b591e7642685ac8f37212c2d641d78f36075a3ccc79d03ad1e563cc81d68ec71e540eb40078ec6001a3b0c761000d1d763ae80068eaf1d5c003519d80961ffa1aec38706b90d5e1c3835686b30e1c1ac435b870e0d6a208c399082110361cc840c893f0e6c24f515b84164672020c39d0081452e39d914aa29308248a450b1873a42c21e0c39d0781455e105915aa273033c89c42318746455a10cc207043103c60788230a1f30e8487c50fb874243ea881c687220543961d090e4a1670e54859414b840e052a876c3a121d943561cb90d4a1530e7485451bd8bb2424a837c58920dd41f6024907c8437081c10d447b8b3611ea12cc20b04b10976105825c84b7082c12d50578742415a1dec39d0779154e2cb855287730e741dc44278742109a210c3a10841107e1d0841ea0cb083483244758b3611d2239c59b08e511e62cd8478894f0e8c2534239841208e211ac209046908ee104823a84bf082c12f50678416419a15ec20d05790b0610682c0895f0e8c25744a9874612a2119c20904650f6e1cf83da8a17166428545098b321422283c5990a0d0b1610682c4857f083415f42c3841a0b0a130c20b04c10f761cf83dc87b30e7c1ec43d7873e0f5a211c3a1084510961d08424895b0e8c25645038b32140a282c5990a0941ae328906a8ab7165c2ad45578b2e155a2aac5970aa915662cb8558a0bf0e8482f5197873e465a8a3c3a3228d44ce1059132a213177c884421f840e087a856c5992159072610681c8a133082484c51bb809641e28dcc03d22a205028dbc5d70d55443608682af221a04e28dac173236720f43c1c8730f0506960f780bd0d6607440d251b18bea08e211bc5ff046d1e5e3cb81d69c57389c7158f47099a3cf28d7c037076146b609c91aba23e0ec28d4c5d70c0e16ec35547b190e61ec2415c84310551f6e43987daa34f06240df51a58d3e468e1d891a18ff621a27a0c10d22c938967128f40a33f0a84513519d851602b412e519b8ef621a28ccc06501da)) (q (ReplayFast.packedGroup 6 0x499e0a886b909d549963ed87e6a4c70a94345830ca4c315ec5d44c738baa0ec2513c37b144d3136294851918e530ee61d84831899497e695816b1c9549760f881810aca475e8eb859e8c1f07c4307525b867a053c35d8318a49f21bc0bf837b0dc6476a561d24f15ce147456345158a2a2b0a92cc1a1034635e228ac5270a2930c60ae850a94ef158c53b4aed83ea05da561caed186214a45614aed8a2e146456345158a4a145457652578d721b52928c185037d44ae895912e988f14a4623411f8246047c0f44c2d8a4e1484616524f8a4a147c56052478aee15e42b88b40a2531b842b49128949f123423e8a4ea48b06240f4522181e61944923521583120db2904c18b0832156262acc55090a295a901c74f0c6e1b842b1870e87fb097432983fca3fb47f452f848518b947f624a8483149d477632d80f508f1476e3f1835a984f161490a4a3b984e293c2408a3a984f124c2428c26946b11f42468489146947560c49140a39f19f4357441b88360654906836c96cb078c8ad836c8c1f05fc372856506b62d940d5460d8c1a16bc30751bf8076034a8cfc1cf06b545ee09581ed035145de370870ea2d31ce436186c92286155a873c155064d30062b981f51801300e0ae8508980314845fac59f237e1c323f0c3170fc222225f7c24d03a92f961d183a10aa9106e20d81930ab12f764ae817697af15640f187aa977b221c0d54b658f221faa513c17f0dc648240d5495d8f061e524adc04301a50fe60f18558810f2ef48cf83f923b6300c0fd83f9010e2ef42428bef0b3612345f2895d12b6289c5eb8189226a070c06880c90eaa0a741c8924503d203cc012811906d60d9c37a825c944f0de45134aa781d607e488381c720c2071401e818722d1289e51382a117791ebe0e382cf038a1ebc0824a27977a289c55390e718052a9e1fc81fb07f2021c5de8a27091a2f9460080c901a212145f7865109262f744ae895b0eaa0e449228b6522d203cc5538bf500ee15cc0448d38a2d3166c23c81e907a245ea600cbbd07f2021c2428bef0ca2124c5ee895d12b6071c16781c522ee375423c8185030e03ec1e88025007a34e25decc0122d22ef45135169892a30025dec48317de0fe40fc808712ba256c245849117ca2f740679107038e07143d7c03d010a48d2043c7af144e0a840438be5091630023d7c087091a2f92043c3f90b16300c3d78bbd239e0fe406781f90922120c5ee8bef0b3603ac883808706f22f5c0c481bf17fb422c0a34bfb807a45a40124bbd87f2289c24a8c0109262f740fb87af0b16300c3a48bf50aba0a745de8b6501be475405c845717fa2fec287859f154e20fc03b877301f947562c58c03144e1254600837917ae06240fd8755072212145f7859b0d5a06fc83e91eb16ca47548fe91dd199147f638382711b29475607d827504de33ea5fec495090a30045f78651079a11ca3d7c3f90b16300c3a4858717fa1b843568bf50aba07ec8ea8c0105421d545138391092612141988bdd17de194430187af23fa42c422b81bd08e60f341fd906323ff3fdc72b84d71fb947f62ae8bf50b16300c2c38bfd0dc2475460082a1144e12145f7814b0b3607dc0fd8dd71b0e099c8ff8bd7031206fc8fe8cbf23d700f43dad16901111ebe07d865116ca052c3d782731ffa34ec20384051fea132c7f047af99de092420383ff0f6a1ebc76c84730fde219c90151d58e9247ac553863703ea4702797d1bf0b3d2c5e69c8f2f047e3b6a1fec6270f550fe658b83f907fa02e41508c0103fa25744ad81f109161d3c2418be517de0334063859b01d6493c6018753227e0a6c080924516ca08645de81e902f64754910925106ee2f5c92ac6ed0e39494e1e88474a4a3191c0d58d391db61e243c7823f21e6217414082670cc947560bd848b17ca120c5f780eb018e03342488bdd12ba256c2ae845708ea2fd41e891d5004a0ddc0c68bd6a49f0a84600857b070618dc7fc82a11802120c5f780eb09162f942488bdd08ae11dc3d584750cae0f4408090ef16ca08648f1cd3b1e6208fc76e43fd87f20a8460081fd162e1d3c2418bef220e01c455383fd180644fc1988bf5236707c4290812d236645c21fec3f9054230043a481fd162e122c248848317ca2f745f780eb220e2a9c1c1863723c62ff42098bf5028a11d4290812d07fa395a880c78b03550fe65138b17092a300414e8bbd01be476c601838307f22d9406b84850af62fbc92791fd0d6634e43b6803b1062034c0779100a49f289c2428bef0ca2124c5ee80d708ae11cc1e683ff07f62fec55380770a3234da8edc4951802439e3aa895d12b6124c2428bdd17de166c32886010c06036c8ed871887f302f41c183f90af637521fcc55d092a300414e8bbd01be0e0c05e81ef09261214246874917ba2fbc5f28651249e01c4359876d0ede1dcc418878b107e439c0d7859f08e60fe46e684cd17e9493e1c180bd16ca477465f524d8b621704357524b8bbe086a906c25d04b2189c90650bba0ea086c00590baa49320a441e524787a211e2922d0710691490e374825ea483175c357523f825a069a91ec833107548ee90783b0a473176c3055237819643da90ec17f243948d60c28187004948761bd921ca467062c0e2432583d20c9414c5231831244da8d9d1b302f148be2ee86aea45b1ccc39c871ca457) (ReplayFast.packedGroup 6 0xdba21cc4391df23bac2198f0aa7a301b487753cf8c6e18e45cb53cd8a5227729e5c05527752936526847d14894f26294851f15c94f1e35d8a76985b01ac27b83da958730b456151278d76053c893532780124c9a9e2ccfd07ca3bca9e1c057277545e63729178a783006c06953bf823e12ba77bc6bb0db110e677b8ee908723b8a77bc43508963bda9ddc02f277546968d290b2a77b0ffc03192fea77702043b48842a773115c8765339a6721b6242dc87110b54ede05480d4a58b4b1409c53b5a04e411421b8e02a7670db490a819101b14ec601d80d4a75f07e40df53ad972618ec5da53ab8ce6043415853a9821a4d9a9d3c01304b94abe28d92aea7371b049cd50b985da42e253bc74514ed4b8e2e592e2a4d307c49344c018e92300220dc6f70835427e28b909ea73b132c9ce53918b9a4e42473c1f111cd4dae2b2936aa74b04048df52f780624bda953c38b254d30b62948c2ca30315ac8c0515d8ad6457243cc74d10f14e862ea93a0a4eb1b0493a52098b0e48228f6c58723d90efe37a83be90e70e5443953a3807e41da837c59720dd4e8601c83aea3a3011c22a91d0a73f12145c7539d8ba20fc41d8539b8b8e1714839802507aa14223d7c1f90f5d4e6620b80ef08e9300e3648c02a72f17bc2f88742a72b19f417a86aea5db17d49764a778a3e29da9c9c6bb062d4e4621a83aaa71f062c2ab500385c60b9c67e4d4d9a9a0fbc1f490029a9b35341f08d44a71b187c213538b80ce07a29c4c4890926120451f5387892612442448a44a70b4e1471c82d11c2d4e1617482d31d6d4e0e0fc80e703d14e0617981c2a6ff1a04161537d8b3603ac0f448e78aca167a472c8e511ce17229b4c51726d14dee53a812f167d4de631380b50b16162421253778ca617229bac0b30a9210929b9c0a904bd4dc639a873b0e2d4dbe0fc80cf220d4db60fd8390a6d706040f881aaa6d31d3492b43c18bc20f029b3c673055d2e8e28b8ba2a6cb19f435553639732120c5d2536189062c0a9afc82510dd4d763a6925ca66f314c2428a548bbf177c99b535b8e3216429acc03f04394d5e261869ea60f1f3c102884705621844983535585fe087a9a9c035026d4d463fb88530c794d3e179931aa69b0bcc9a5c1192693010c0a350ff807243fa62dc0a904b93146628857318b51e8602a87a0a68f145c2948aa0a68b0184866c03b21994d0e023907aa523011494853418092087299fc01b0016050a99ec4672669465e01e9151028d323e647919719454cee368933990e2212a99bc2ff04354cd602d85eb078d31662948c58a667203c96e533183ea4cbe3a6859f265b45d436c532b80b21d5a448c34511211d7e3af87f8a5b34b643fe4b418b2e2d042b28c68a65302d43138426a64f004c06953258b2e166c210841f001616c43ff532388fa120c56853219592122c56d531f8b362b5c2418ae4a63b16642cb9102a63704640a3519b826e2bc68cd86a094e329c42b2857b15e1489e0719226a63316645705317821e19c48a653158d762232989c5990b2e4c428a3c67b228d4c4608d84a8a5a319cc08683b10fe61ff43fc87cf0efa4b42881c3a322054c3e1778216a61b1d24388530b96822cee2b18b3aa6131bdc0ca836ca3ef01b48fb4a778ae61a4443f91750da929c653b8a70a1931d4486451f583b247d252dc52914b54c1e1a5825ea60b016c11653038bea4b823f0c6bb0fc14c061328d16a5ff17cc1ec52fd8b82097a97dc26f1a754be639d8552903b20743e952f785da067485752f58dd6154a979c6c50b914bc6621852915954bbe3138424a5db0a2487752eb80160972974c58d03161652973c58d0b2a4b960c5855aa5bb026c30b92dca5c70bb485c819d10d21dec85752e1863608e296fc6ed0e314b7621e840ea5b7137c29852d98efa04da96bc6a70e3130c63648c30a5ab0bec8e752d38a8208c2968c855056220d41bd86a0844f0804113822922994a8e22b92a2a59f0ac43ea879ca59b010c965c11b02854b262d885c10d514b1e2eb86a88ecb1d943fe52c58eae1dda961c7a704594b06006801b01a94afe00980d4a173130c33890b8a57b16cc2dd860aa16b010c85a482d8f3220b493352bb8bc2438240dc81b081d424e2eb9092a573085c90783aea56f170413052b58ed20ec2959c8070f354ac6004821ca55f054492b92ada14605ca955c541094d3d0626b8f40a477002400a8146a1ff48ec10b4c478c4e02d41304acda1fe311c56652a98c3a103a402c49d100320044024a5b94b614644ef52a781c6075a047c063011d4a962ec919ca547150487252a18802183294fc5410b1917762ee90b0a53b19ec354529b88020ee62ec83b8a533049434382c4a153176420090a8a52f176494ac0470ffd46f602591bca527191c14088898f9a2222948c5df04394a3e12d8259251b16c4005821ca517012483b5289837a0522943c0a904b14a1602b83c8a50713bc8a1528189de0fec2f983daa4ff19d4089849ca4fb046c0a34041880a010293dc6730d3d01062ec8040a4f319ec11852678a36499a93bc3870dc6212293ac4a30a151a063428680a4e71b8c3875271819e07e40e247a181061e8410b526f8d7205443a681f5214b42940b9526d832a1bdc2ab4bf58e922fd2935c0e501ce009235fc6bf02a60c6290fc383049a487a934c57b0355))) (q (q (ReplayFast.packedGroup 6 0x4aa2a80c4b709924132a7fc4cf098e12d473e4d9784de098c6cb4cb984c632e2a7ec4d109723562a7dc1fd227d3c9e121823f1e4d3a761208e9ca9f331042418c329d2b015402b8e94a9ef390472684bf1c8d53d608784c122c952d618794b5060d53ce21584411aa13cfe2158f3ea9e317e487754ef8bf20a4487754ed8eb24cf2a75c02f221545368a684d709823f328a6cfc309863eea68ec05b0402028c8a64ce58ce219cc68e4cdda9d6335c66e84bf19c953aea7584d709823562a75cd4b0986350aa74d33d1c25539e2608f02842f08fc10b54e58ce61a82a71c441290153860019164a9bf19c435054dd9016103aa6dcee51c1e130c77654cf847e533aa6ccac32195535e6938ec9047e3c82a6ac6a70d4a1932872c65321ca522a612c47d1849534e292852715192e165c5851f1709534665c826719694c06664930119f5085e02a8216a40b099c90254cf80aa173c10b50d39c2e05a47644217805a434c10b54cd9dd63dbc1318fe0a997098c7fa5499841a5262a64c03709ae442aa4bc687292d531e2e78216a98b173488254c380aa5202686cd0d04ce33b27accf5904ce3b02611cc1f157e148c61154c19b9610c47e552ad867a4ab23f4c7e90f92489aa5fcdd71ed2099476e54bd823e12a2a5dc24d244d4b5e3a092d6a97339f425f8e64a96f120c60e5429a85214ba59fcb3f14e950a6a14858ea96b04640a154b3a1e60a128c3d1870b3d52c618c949b050148fe0f6923e90b7216c33254af90ba1992a56c16b1c7d3196632851915cd52ae2098474a95314a428f9470a94f031c0669070832345fc0c89140a94b076c0f38104a9131ae42744feb9fd610fc2168fd89fd73fac2158fdea90b0e7c1ce8408a7eb1b840c0856f0a794e4e39d818d27ea0dba443c8870e1d312ea448c4aa25f1d043108261290a02b40f44359a726073c1ac512b8d22147c2b98bf4887744bc895843b08a2113480854a3943a120450c50db8e8a14a486d54a1868614a4a285469a8d24872a4fc1170285458e8b185c8a93b0f34285549b8f921f72a4cd3f50049525e09284aca92b28d49c48a32a927212437e86d0a8df0acca37836aa9231a2c368548f89022942a46ccf707d23bbaa14c73b0e7e50a29fac741023a4fd2a42c0b1290931c663885290a2e2baaa45c0eb08e9522624584831871521e073806ea90b1884130548382622b9aa1dc697284a2ba236dd43b0db552062e693baa8fb029c05281e8a61b4c34a3e89fea8ff011c069547d88fa27f2a3dc48113fd51e6310825ca8ef15e45c85475816207a2a39c1b101b151c628b8ae0a8df0784195546d8012004c06c5463867a518aa35c7450a5215dc2cf53eb825a16043a4852127d530063718379180151a68349272a2f345e447346598d261d3432c54678aca06048555417874649b44de52698af6505c93454658c42096a852c6b902a24292a31c74528c550fe291943ea8c707b4291812d0d224ab2a30c12d16c1517e0228092a8bb1cec39a8718a8b750cc0e79188a8b30ae47c35189825a46223c3d3930fbe1f5c420878710de21fc0b984d50da91a262f78608894312843445457a612163aa2ac5bb0b821972956c14f0d764ab2a29c17f254d0566195832902b243ba0c8c19104b951463a4812b0af64faaa27c14f2865445e0bf8373222d51360fa8a76a8970624159836aa893188462d53eb83da167c41e883b0f061e2c9f581728cb319642cf54478bde181a9bbc65726ed511615c836aa88739fc2598e66a883004400f80d8a87f04bc34b92aca87b010c0a1543b87460e7c2815439836a0362a1bc2ed1e1150d616d8eb6a86714840fa812d236a45c2392c6e5030614f236dd0730a111b5e36d87250dad50c607b81e8a85f16142ac542d8d2e1a4c5d4542b844a389232cc83d107621c443386d50e521962a05c5092816140a627c0ad04b92f9e627869717cd50a62ad81e10a15509e0978b04a18f431c57654258d221a4c54f4887910e06a2a11c699010d470e8e19176835b03040d654218b161c72a0fc58923f1283e23e8a0ea55b4ab436a4bc5890a12345e247118e9a0dfc31d86930aee1c42a0ec01b002a03da3f0c14f0fc1506e15990b6a73f0574197530d891a4e7a797cf2f26195066a0d94191629506e095812d17e550660978b3ca82f43c42cf54158e9a2eca59fc521167d504e28c8baca6f704ac9bd54118e9215cc2cf540f893613aaa06c1f926f9502e0ab84aca8130acc8a05407818215e4a015405829e4e4aa01c1f123a70ddc8e94c4b98ba11f462554018d7213b29ffc14f02e54fb69f6877ea7fb1f6c18c41ad825606b29fdc03907654fe6845815ea7ef1aec19e86d892bb25740b953f5824207a29f9c195031a12b20bbc5290e9a05dc85186d4a7e3057419653ef8072085a045c01501154c162f59304a7db1f5c18c52d7823e12b25dec181177a45da0d7c47d172506b60d681cb035d05e639d873525ad05d60bc81cd02e94fae0e781a8a7d3126426d4c7195e6146463853e797da121451253e5a7ca4f9c4e5833713994f9e19e834314294f965178087066a277a9f1ca07090627fa9f0c06904714f7e16d8e06a7bb435c19753db950204ac57f53d995162ecc28d8baaa7af2a2c2908ba4a7ab310431b8c4490c7161438b47c18f82218a9e4d3c915e6148463553d3832a) (ReplayFast.packedGroup 6 0x16ec2d9860691bb237446d8024a887126c93353f9888e11146f242af82260aba989c4430892409a8a3d3f903d141266c982631b6131ee2208c7a9f3f09d46c24f2f841e38dc7cf82d71cd132c622484411bc132be31c863b18d932a62dc85b10c0d32962de85b50c0d328e2df85b70c0d327e24d90489933082ca9d4c9398064f449f84c8f8bb217cc1fb860a991b48d40df4c87aa1a3dbc77582651bc9320e02685e1077931ee221843f1c010c0e1818e85203e13048244303a886133425b901884431d34aa44203965215ec62240bb995e32342ed8c93193e3264a9f8c830066088463d82030ffa1df483b821b00920b1c1818c871e5e323c05d8138844332bc9d18c8c8407324c64f953f190600cc64c8caf191a176c1018843075a17441818cb1228e08846544c99888632946414c93995e4474646420387be32bc6468ca329ba327a04cc20301321d5a647c303058e0e547978c8f196242cc3fe877d0272067464c4c8f9e5e0b1c6578c8d05f2324c64c8205033a04e43bb8757191e4e8c63d4303995e32349898cb10606451c654cc87098232a2a9fccaf21c63232a6ec04d2a7d32962cb859b085210ac87d8ca4a77b004cab4531389ae12fc9898c86991f16642cd805500ae323a651c59b07c20fbc65193bd18f54c7621594dd27414c4e9898ca8995f32641388cae9e5f043c0868c93263a32a224fc7491e5d0d6608784c30ce2127a153c337054e1aec37187450d260d6443786d286b31f5c3f1835897eb15ec0f88bf4a69747540c491352696070a8ebc1f123ad064e0c9958aab3707ec0e2559985f20daaac1c5330a5e0f34ac18478ab2f0f34ac4559587f614c2ac8c195242612acac85593832a564637b836aa0f7011c1e7907aab1f16dc2e386a8ab1b06cc0a1558b831e0092abfc4192afd5626282850303ce1cfc23c558783f2441aac2c47308ea1cfcac1c1e70a1556060f1855aaaff161422d557d8dd6156a1fcc47308ea1cec1fc557b8be6142a909c1952425426e9fb909b280955e637786f30b9155de32887aaaaeb03ac23c5573809641ea1ebc5f307ad55c60078021028555be14493d0a5e701140694817902e200a33cc679075d0bde17b931a811f1b04979403f807e023aab6c815101955ae00a8142aad3002c0445567879a1022ab2c0ab01a9558e01e92caaac309f4151555f814a02ac3d554958bc618228b1c5d90ffd30761ce83b522c50abe33a82ae8823185c2084a35a92a28d42428c1c9def519462387aa8f6f089477b82450f6e21daaadc2110c6e3b32448c1f300ee2242295c52b27ed4bbe05a92ee87b301b41ec4e37aab60bbc16c8e3687b317fc1ec555d8d8a1422aadce0f05b63ad2aacc5b90b62182aaabcaff00ee29a24e1d5571366270c34b8960aaaf508c4d8869312a9508e3489422aaab1a0c33f8742aaa71b043a186830a15554625d8ee49dff12fc77f4e1989a2135c70c554f988a2f843498c42a0d341a41ad4a33957e28cc03b8b808cf3205c3fb46778cf219dc3a1554d83de0e0c05e81aa903b19cc0899367103a12728e4c0e32391552e39b81df0721552635c851b0db150060a8851b280154e607a865b2a7211da9efc3cd23b93a7e9ef8e9e894b12942ad55478ba220d43398af0aa8b011caa1c5d920f5550609f80d1038d54f62fd8742a85b50b4a9e553f8bc241eaa9ec087174e1a645db553b84120a62a9cd13305311f0e3e1828491130e2c3258889050954de1d0839d08b554d633d84a6811b0f5c1ed80670f55018e031808caa67188c20f5531a6e654c412f53dd8c02180c06d413b82ba300c85693d127b904d609d8001026954c605881c4a173172c85c52e380624b8a84fc55f213d4b360de92cca80b0cf4a02539d805e4e72a2cc6f128b1507e375941ea7e31b249f853d18bfe4f4293ac15724e948263799208a59f0814967526f8a2e49ba949c38b2525542e39d87350bde1c64353860a9b8b11242178dc49be3542c6f8552faa5e11042248dc2aa5f3f042218dcaaa5b09cc75050638e9a167a7dcc42f1f7131968318c6528e314a4a3854bf9b0652faa86d50d04e609b4752550d9b52099c6c44da7936e26ec24d89ae9b07360c6d34df19be210c422190109be337942158df09b0709d413582711b05369ea868d8704ce369aa86c2732a1954ae5c4848b170154a62488489090230daa93c0b106be04840cb55258bde1972a91c3cd180554864459191099a12cc740551f84621624965551d8e761cfc28581e10aad5426059854d032d2c7658e822516214ae62ea80392571377e2618ddeaa0f36041348e8ea9cf2c041bb8b76a9a7534ca738e1ca9a712fc26b8e14a347174401b84d723461a8a0d7c1af091654225c2d4d317094816902950682f3199c0bc54b381c652ca2fcc5f904693cb67968d37047e3b62a8dcf1d1a4608fc75f54138a52504aa8cc32d0589545e8319515950e14a45d35513986214ba7a3ce271e8d54461378db09e4b176ca234d099a123b34a888cfa9a133c94a88823d1a113c96695823f1e49544612182411d35543e7668dcb04ca3d82a86c26d04ea3a8aa68d50d29a148169028ea904da363a0d7c1af17395436136827319d1542e217844908823772a84c483171d541e7bd8dfd04ca3c1a0bcc179288d54165c184831711540e26883b2a96f52dc61052a98146)) (q (ReplayFast.packedGroup 6 0x2b04328828708e6102c2098ae303021b8429f936a850f054c537857b07061d140c889d7017a07bc1e183cd15c251c435c859f24d220f40e79216850306443d942798de251120eac6ed2221064614d8ae70322092c0a98a6f152a093455d82a126122b94571874b0c8e09e41408ae903aa0e0c31b81d383a645da140c191049607f43a986ed22fe567c89f42798542064454a824d1576092c0fe8279226e45fc0f2913f0dda1d4c1a4831f050e1d0a13cc15314de2a7c1be82a115ca2b9c57486ad287618dc7fe41d3a95e220a0c8c29b152a0a84572864703222ba43a381d503a6054c53783830c6e2fbc55d828115ce2a1c0f8866504f221841088841153e418ca0d947085030d1c54f8a87042209e20c8c29b05021d4c0c8873b0cbe0a1e3a0871884ef0f34a45419185424c7c57381d30ea60a8457281fd227e0d1c13b86ed0e861c64361831f0d5e16c40c8427783a62a1c0a98a6f03fa44fc1a38a9f06fa08440a28abb02fe0a1c13b80b903fa12442418ac115ae55d41ff9106850f2a1c54f821106822aec3a58a950c8e1ef43dc87b110e243cc3f182490506489c1ad835700e2037456b8729054a441c3698ef704323a7a13cc2790f8219920e9c1d305030a8457241d395ce074c574874b15621aec3a9829b152a2a1c323822506760a043e3929310e21b74369827f8d161c620eac1530af629ba0e9c2a115ca18dc3a38ab1150e0a6c54a82250c8e0a0487988570cc907461128313062a074c396828682a72b9ca5887bb15762a54126815315d20de435f874511c2238c13f8acb03a22ac41a3936d0e6a1d5457284950c6e191c4eb81d509061244067855d15ae2a9c56041d18f762aec54a824d02a62ba437187450d7607449b6875515ca4a4c1128a868f771afc0a98ae90e8a06243e1936d0e621d5490a944b15ca092c55886bb0f762a5413f84951596275c9388a870b0e089457186e125251eee3e1936d0eaa1eec57247c38d7e0d1c55887c3053a07423e1c6bf15ca0d1c55881d10f770a6c3d9c49513ad1afe0a98ae9153e0dfca1286ad0d7e2a1c1a08fb68d7f054c5748a9f06fe50943568a87042207ec76f90750432086c42c800b1bb216c40c4825f0adb3ff41368f6a854f0dd415341d186621aec0a98ae90e8a09fc5658a950ada2b941508889150e275c5709471044a07dc35f81d10fbe2aec42084850b3e2b5c2ae856323ce2b8a2b6c33102a62ba43a28a950c6e191c54382250f8a1f0c332427f83f609fc1c8875509162b9213fc15315d218ec5438a9503f60cc43dd8a9f068e2ac457382250d761d140e88abb0f8a36c43ee856d0f661f2413f8263048936c635f93192b1515b63ec87dd10ce1f24142827f0e56092c38793090ada2b8a3e2c6bb044a074c06f831913ae1f74150885d15ca191c33241d186f21b8c12687c503a2074c1ad926506311eee0a98ae90c762a1c54a8db1157609343dd8ae5054212344eb4db1950e08440a98ae906fe0b1c31d81fb03123b7442cd07d043206fa0a9c1fb227e054c54f8db113ae0a6c1508ae5227256a23ddc64704220dc413c87b90f7643cc3f18859050607441ad87230cc944e65438211152a162c0679271227241840e381e528ea41f4ace4db182a62a7c0fd87531b620a7454a8a8704221234565858b26961c7c38e86e904b6492cace415382a652c614d829d13ae36c624a8ae48eeb1a2c38d41538ea607ec89f95a115760d1c5588a87152a089457386bb066209340a995ab13ae037c13f87c70fb61afc18c8ae1029a1664a3a95a682a72a543a981fb227e568455d824d068e2ac4543822515ce1aec198877513ae0a84572874b0c8e52c4140814d02a61f1c8798ae10f62215c2cc82450cca51d41078d828eeb2a54ad08abb049a2a1c11286bb066203e406f827f0f8e1f2c3ed88710eea1afc18a831915c20a940a681cd0b3251d4ad28a87059e071c83e8db0ab4f1d4c0fd913f068e2ac457395ab13ae569c2468acb2b5b162c38f55ab8542033c57295a989162b2aad3c2f506020bfc54a95a11576093454382250d760cc407c80df04fe1f1c3e587db10e21dd435f831915c207346d881e3038656962c595a3891a2b2a6d8c33113ae16640f481871b6202e485f80fd061a01ec3458ac10e9a121436a8ad70a1a477a6d8cd831b620c340d9871e9b630c040e3858b159602fc6d8547584b202b4a3a55a18dda4754acfc2f50e3156769188abb213b0dc41268ea291132ba45438889213a1ab454f942504220dfc0a58edea13b14343aa936d06621d1414e8a950542275c06f8a8703f616641a38ab10d7608943e28abb213a562e0c4831506320a940a6836b06ce491437a915a91131d549b6833115d21d1414e8a950542275c06f8a8703f6562c1a38ab10d7608944448abb0f8b0de412686e304fe1f1c3e287db0fca467e8cf83189113037c0c488890e7248541b5824b054a09fca4d83149113062406f859921ba2224125915b04fe07a43e3814d27f92226a2c80df242a4c2436e940b11122b5c1e684931581562e5748a870d5a2a7ca12834904220dfc3648edf027641f410c91a6aad30d1c9f847418e761d0439a939721d553de2a184a6a29b4534a7b554f972e1a445ca5313a626380c2208de6aa7f54fc043834516b954fe19f834317292f9eaa7942317cd54eea4b8c30aa1b) (q (ReplayFast.packedGroup 6 0x1ae435d9444abab54cc24a95cf090656941c388bf11d6267484f89690d7645e4acf8902ab9f22fc1cf83a1074622d484f88b7090656144594997abaa573c4cb8495115d573e45f839f07420e8c23e95cf091626bc4dd909f2b0a26daaebc49511715756ad295cf08fa5742ae9c6450c962522ae8c483132d573e4d2848b131926fe32394911279269e1d083a30ab64ba42a948bfab9e26fc24a88bf090656944d3547183f60624a384e5f88ce397aae7c2a12b42269c24288beab9b06f422e4e5f873a0e7c73784bf1cbd39ae1cf83a1074639c42338e6a9bdb135c6f681bd1ce1572e3a688e6835b0df40d64943873e0e8c35c8942ab9317142da85c30b7a0e7c1d186b90d76239461888d4a6bb02f49ae55c7867e0d14043546b83ea51aa4cfc75526d923a61d083a311d125a61cf83a312d230c44cf48a9873e0e8c45454b1873e0e8c0a8814f2b55250e35d95aa926b0e7c1d189351862250a47dc39f07461ae435d88fa9f9b1cc41c84fbb9f76132c2598fcc91d752c4290851f11d552c6a5888e2ab8b12dc2668fdaab87191c4d255c186620e42adfc1e50e8556f61398ed8a4070b1c3574e73873a0e8c7399203097a134c80a55b784e6371a739c39d07420e8c7318e731cf63a0c29b84b92b6d4fbe2ea93eeab7752444a0480b87c2119c71e880b25b956e60c48366a657027c99555b7935a4bd45f29515136540d61ce83a1206a4082adac2eb05d23a1a934c74924d10d5e1598329064e1ce41ab5485a90a40fe2da85bd0c1540d66ff8437207d40361ce83a10746403425f9034ab670e741d19191204256c674384c1209556be39c8718ab5725c461889b8ab53007c2e1825d2461569e2c292f4ab4b0e7c1d0948aaafb0e841d1957caa431434a904bef86f22fba8c0c57b03e21d242879181247a167aad0c39f074226c2acfc39d0742033c2c5846090c3220c430559d864608e2acdc6931dbd23a6474921311b122a64548c31116d562e0ec8390a4b71f6c92d55338e9a1d3c4df5531935211f44cd490783f644fa47dc8fb1862241a65cccbf197232d297ac3a107464bd2a8ac57b0ae62412a1dc65b073e0e8407a847aa85b07840ed81c2a703411c80e84bf20a13df63908ff91ece099c76d47219efa1c847855203873a0e8c823901d09823a0a7bec26304e23df25f2c18b17c9159e2be8567137911be237890493631944239446f88de078c1ce839f074211d44ce847d08b626424aac39f0742037c070943a8e37450437682fb0e3511bea168955240611bc4bd914110971d4c0fd938088df50b44aa88e32962480c0fa94a117ca26b41cf83a1070e060c3728753284224949b689b102520d141a383010e9a05cc4b5871b0efe1e0c35d873b0ec6212c239846f133952c629489b0a9430e7c1d1814f02a25112901c9b117ca26b44d9856311c607d429490631076219c901508781ea421a901c1fb294225ec5f289ad1366158c2e1953106f2480c7b389af049a0a744a054a1a85a2554acd9421036e51c400f85c304ba524614e8ca4a8e30db41b3873127034e049b6544592d630c44d5543b933a421c4a0543185d63adaa16c2c7004600440a39420a84b061409e81c2a84307ec0e1541ba8360bac430541ba836387416a8e08a8370b4c1768ebca73f1d0c2a58aa68a4b14942948a98a6a70deca34532382fe15e41bb80c123ad38de2418b82975315dc2b88ba895c338dc57053218a52053c19e8aeca63f51f4a1846998702528224fc6990a42127a71cce871c2e0b6471c531985ca0b747fb4b618a3e2d8224fc573093d4b7e28f9514a33b467454552658a82164277cd22b1dd610ac77c522b888210bc7715217890a2e728ffc1252159479e7738efd0982385a8edc67b095946ae2468a24a33b2ecc1a18b62a27347fc89c8e4f0996397289cc4cd099e3f8a87fc6c90691431e3a992de9f773eec25a8fc29ccb39a42638e649e5f3cbc74284cb1d193cbe26684d720a53bde12e82591d3f18941b54e3d888600cc1d747d990661f626d8c037075d128e07580e508450f4e1cf83d302ae128a507cbc5141d141e33982b08947141c25185c88213058c084935297af175487f4adb890a2b6a5dec517068a054486394009627162c2314ae787fe477209ad1ab02692b8e364939e95c33cbc7764ad78a82525a560c3cd2ae92aee311854708492ac605a862704b92a9eaaa84ac94df151ca9948e18cf622262a084ac91070b6417582ef1c69218643082d705d23e5a430ce5d05a238f242cc2c72859207e7fd84d71fbd1f7e0bf837b03551f762b78bbc8f931d4ca1047c584b203bc77b46b18b62170435847c389062c4a3e0c459233908ae3e782010ce60434423875704564d9a3dec5c109591eee2cc922a8f73476c3c447b38d020b123ccc28f21dd1d0628083dc8e5307e40e146bf81d6477c1e694a508121154a45453f8712053c3cc44dda6464c821abc1e106d50c562cf84dd0503207c41d419195ce054e0c889d70502054c57186eb092a12342428ae515962b5c143c4130b0a19445eb415385021d4c0c889d702a629bc0f788e111c61d3424a848d090a124c2b28ae515962b5c560859b0ca24f7430187430d6a0a1ca38859f107a21c4a488718850f0f34047841508e50a06574828115ca054c53783830322275c05e857b091a12142498acb15ae) (ReplayFast.packedGroup 6 0x163c91888bd003e170c14f825c891f11f44bb447f873a0e84896847f194a1d44ad084290226123423e89771166123c2158de3288206240fc934b0e361ca2247cca52b4211f4089897708fe054c01185b5002222a41d492d523aa050a23fc57102a50ea61ce83a10746403c81b84bf20850e4e43893f686a310a42bf857d0ace243a13fc39f074625fc618896484775244ad44153874210a400f839d0022054c15080d51be1054e4d7839f074211fc4ce848f291622d2089c11306a224140a98429120217142da827f0d5200642de83a10726270c1d4863b29222504237858d134e1cc49b6834712d608ec49282251e7d0ea613f85c50b6a1aa41a8890102a6044c1c989c3085218ec482834b0b8a008c00f85c3073a5244130846f0b1a269c398936d1fc23dbc1a3834d058a3e721c9c39d072618ec8134393885618ec1d090448227054c48085c50b6a09fc354834b117e008c00c801f0b860e4c1ce85bd073e0e841d186910afa13b4162949104c208ec08988bf1202054c27694910696008c2e282c50d2210a42da827f0d5216541d485b5073a0e841d390e1037a0c321d4c15304fe13b448088bf0d2217142da86a90e190e9e9da916b202610f46f34113a086413481290311f563dfc7a4867502260e9c1d485eb0c3a3472386c39d074237c400c85bd0476008c1ce83a325123fc47128375121513b60a989010afa22fc34885c50b6a09fc3548023073a00441d184ed0e1a2f94426c14322cd1c361cf83a31862054c48088bf0d2210a42e285b504fe1aa42ca852f11d640d40de95b289db054c480857d117e1a442e285b504fe1aa41ce83a109da410c325d025086a4152276c153085209fc2c6415382a60d4445f8901120a1a44a8a87450dc613b41bc912b0e1a072c83444ed86a2524412688f482a7054c1a8846f17ca22fc48085c50b6a09fc354834b0046007c2e186910ae621f4a4882c504c23eac7bf834d1ff5054e0a98901117e264434880230032007c0088c0111b911a619e944c82a7157445f89010e8a1b8c1c388eb08d2228c49a9491133a2504325884d1082167c0fa815288d315742c384ed117e2404348846918025722234d4910b0e24c423489470c96191c4d095a1137524c634887450dc60e1c475933a88d352441cf83a1074611a4ac295d32b8624f2234c1830aba1b8cad083790d221d14895870d03ee22143f791f108d20a8445944ed920222fc27686910b8a16d42e185bd1262300447244ed917e24043a286e3070e23ac276487d917e24043a286e3070e23ac1cf83a3186221f4276c8a3135a26ac0c18935133a13b4426864b2b7513b6420882b0fde167c8f881cd08ce13b249ad5a52b4222d424a89ae90fb240445f8691073e0e8c61883110e8a1b8c49889b503060de4386887d29221f8c90c89349263240445f8379213e1ae434887450dc644ac38681f710fa22e4a4892772b4a251c32589a08acf15745f28566920309fc1a8890f120222fc4a189b3070e0e7c1d0874d127226f42af892d1072212431f893108e626a249cc27f06a2243c5f289390b0e54c2498c64b126124e613f8351121e0e841d192e50e760e7c239492d90fe07d4477490187420e8c36e86e525ca26f21a8c5c50b6a09fc354834b117e23ac0118019003e170c1ce85bd074605fc48089b30aea1d340f8859f107220ec3c58939292209844a78949058a25c411d8351035204a4712822512590d461ce83a306a20d3c7a78f55097e3d424a4c90104fe52444a788bf03e223ac3a689b30aea167c41c89390dba0e841d186e5137a156c0f181d910761e2c88b896121e60d1c4a4835107223e0c91389a89293240413f88bf136605fc8c488ee92731d344a18387109224c43258647135256844e04931a922253a480c1992a2a240447189012b7652840f6817f243e1fac3c892a72a9a24864ce95a5116924061bd88bf033217142da827f0d52008c1ce801107461a440a18ff0913f56144d4457f913e160c2bf89b2913f266c2c0899084ff227cad3827f054256941d1906f28820e741d08df12ba2263213fc89f074641bcad3827f1202123444d48bd891a11f4459427f917e1d341d1889f20de22f497a957d03b21bacad38597117e23ac1cf83a10ea60e441989155290a50a43a186b522e220f4438827f0da9242e4988951044a245245ec89f25ea1574abe81e302f60e1c45f88eb116a25543a690ab2942238a454c39d07420e8c8079037098239d2451c8bf073e0e8ca22489f917e22f444f874d11d60e741d088a3132a56844d0848511721174acf845b017224242ae817f06ee475a451c2a1091a22e244fc8bd054222fc45e890b2922252484f801f002203548ca9193003e0d2c2e18261073e0e8c44f8939132624841268c31132e259a44fd193003e0d2c2e18261113e1234451489f849a123444f88a9132f0894788896d9b2e541a4a4c9910542123445a490b917a0e841ce845b0b16117400f80110542034a45ec8bf073e0e841d19533132e26fc4d789bb213e26dc45e94911292192cac289a4917b0e7c1d1909f136e30c44b686bb0dca157c1c388eb22f22124485883910fe07dcacf88bc937f265ca9989bf135a47644d095a52bad4766ae790f30c8a52444a380e323b1573e475883922e21254484959f117126fe24a95cf2b4a575432289bea88b))))) (q (q (q (ReplayFast.packedGroup 6 0x12d480b439f898e1314258901a86df083410586f706dd0e768fa81be86a33b0c2338ec4853f17441d8427f9a1a34aa0a9c1fd0721044e0ed839080475344980401f8e92167a00cc0df24165532008c39d07460e84089921306a200640fa88bf0e9a23ac008890511f6007c996887e80230d4414f8153002226442c5846e8023044c14f91d5054a006445f88eb04fe11fc47585c5004616d4008839f07461abc0a382c12a2656ca23fc11303120a7c8ea86ed02a6512c4b3858b109509fe0fa874d0d76053c3c3411386a200640fa88bf0e9a0a7c0a9811311d60e7c1d1897b12ea23fc23f95a70b1626042af887f107a1e0c43884e902e604a4739852f09be50b413f850b0d761ccc39c87750da913a614f848f8662241a1a8c8bf0e9a006414f8153022623ac1a8897b12ea45c4ad3883d130220a423f9433067a510c13f447f8032044c0a7815104fd0d461d183a1242622fc3a6801911d652441ce847f06a226b4a50894128ce037c071892088ff22fc3a6801911d60e7c1d19171107a21c4a1991b3029a01c4a42852f0a161ad436c439da922006408988bf06620cf41a283431232464c23f401991c622fc3a688eb0032123c14f959f118e45c441e88712b921b6411dc33129f5006608988d9053e08ec14f848f2b4e006400f89ad0aca241200fc55f0aea242200cc29f091e569c45f8019003e23ac3a6887f22e207dc44d401f917e23ac4d695cb120900664718019073a044c24d88e8803313a441e8871117e1d3414f88eb0b8a008c2da801f0b8616f4008839f07460062274c11311b10e7608988d9107a21c414f88bf11d6171401185b5003e170c2de8011073e0e8c274874d00332394ae481431862006436a94910ea657040ec825d226d0066471868b11aa00641ce85bd0746524411c88cb2856233a274c11311d220f44758829117e1ae427581cf107220c429d853d0c3613b427484df207e0f7c29788eb003e00441d191951dfa119c069931d013637d2276c8eb09be0e741d1852f2029123e0a980230032007c00888dc88ff24741ab891487531a3c34691a486a30e2cadd429f853e24d44ce8485090622d415089ae853f0d4427684c108fe123c1d4829f0b8a16d43548113004600441cf83a107461644909856712ee119c0a18e6e89db11fc24783a9053e17142da86a902260e7c1d083a32056119c2c8921312ee5684a4584ec88ff0ea445f8691121e0e8c1d081131316484c4de818106a2135c25f8023002211fc0a18e6a88ff243c1cf83a108fe26a44dc943b291611d44a788c301ba0e2c0f788ef296220b2247c3a906a217142da86a900460e7400883a3091e15a425c884c8ad3008c00883a3209a134c0a18e80891f008c00883a309a212fc26b81431cf90ea60a983a90ad2123c5f2829f0b8a16d435488bf073e0e841d1857320624134233856b2b42522cac28da7092a54dc457456b8c96126c4d0448f8ad60ea61a888bf0aba0ea434884bf09ae23bc4a188eb073e0e8c0fa94b110fe20f43c1882902e613ac19e95aa87530a7c2e285b50d5222fc475839f07420e8c1d4904b2056119c29784df2b0a192a1d4c3a90b1a0d4414f85c50b6a1aa445f84c1091e160424d857e891f0e741cf83a108ce573473743a982a6044c1d083a3091d0d460a9811307420e8c1d4857d091e15f414f88bf073a0e7c1d186950d2226f41a8900108ce26a4ad295a1118612544e043518d22157426183508d2b17142da86a9073a0e8c80d83a1073e44ec2c0849b117e15fe2bf95a10c9515fe45f857f0c9726a44b4846911bd15fe1cf83a107465694ac2857f116d16061cf83a107462684ad295a12b0a22e42bfc4951b4d15f61d4829f0b8a16d43548153073a0e8c5f2856b204a406c29b9537132915ae0a988bf0d2215a6a9b899a87530a7c2e285b50d5222fc1ce839f07420e8c1d4857d0ad215fc348890f282e15ac80b90050936119c44f89b88aff0e741d19025203614dc4848581282d15a62e285b50d52044c45f839d131626043488569204915f62e285b50d52044c45f839d073e0e841d1921307f2262c4bb869122750ea62e285b50d5222fc011839d00220e8c1d4901b0d22243c0a188ef025a39821d4c5c50b6a1aa4089839d073e0e841d183a92276164490989770acf5694ad084ed915a12544c2447f873e0e841d184df2b0a25a44d4890328c6237a1d4c29f0b8a16d43548113117e008c008839f07420e8c34884c31316484c4de849b137256144d481431cbd0a7e2e285b50d52044c45f839d07420e8c14f900b20261a4425d84c31316484c4de8351893626e41cf83a3186225c447588ef125a07d4a58833d23690a7e2e285b50d52054c08983a107460d4414f903909720ea423f848f8b0e484c4ba447f8b8a16d435483a1053e0d441d1903909720ea42608e79037a0e7422e858c88d31aec234429f86a217142da86a9117e23ac1cf83a107461a4434a84d1201a12fc1d49029053e0f8471e88ef0a5e1fcc26f8c31125a1d644b8883d21aa496a1a8c02300220e841d18351097e135c0a18e7086a317142da86a9004600441d083a3207213040a18e78853f0e841d184bf1bd9054e0a9829f06a217142da86a9194a56842148113117e0e741d083a3091e484c2c6953107521a44325429f994a5684214811307420e8c23f848f2426) (ReplayFast.packedGroup 6 0x1d34a2d432787025142154c4cf2a01089e0f690da834b357c0b58e8882eb118c2c38426803b173431e400f8042005c00782270552093400e87730c960c9a00ec01d034a227200ec48d123e0084154824d0416089c249848d040e3a8c0ba801d0b8e16dc007858b1ece1c7c2ce8f6521263d8c90192b885570fdc23942a9841a082c0ba917f055622ac1138017001e246c04488d700ee0aa2155c01d06ea033c11382aa86eb0834105817522fe0a844c18973044e18e43474227834a089a194c0eb0f55089e38d8175044e1d4400e8021002e081c104820b001e146c44e824d06e222942de8089114e089474783750651146e0ba801d120e0cc4113875121d21c6c010838b040e037c28d8927049a0dc40c189130b7a232448b892903e6053c0eb87950f960a0c39385290afd146e00e8175044e1d4487489070e36008410382090416146c112824d0d29146e1b88021049a005c103820b001e022428d85bd11a601dc32c451b8042037c198838b041a08241a48959010e2344571818303e601dc4ab851b02a22f7238dc20d041605d48bf8987041a082c0ba917f11ae1d343bf820d041605d48bf88ab044e1c6c3ba89628eff007424781748eeb0834105817522fe0824571897d0d7205443a8801d0eea16f44a9477583e60834105817522fe50fc4bc40fd80ee03f238dc20d041605d48bf88ab0042005c007891b011201dc11283288627526c1894227aac2008200ec71b044e007400782ab034a034a113c20d041605d48bf8021049a081c00e800f044e098c134826b11ae261c3a685290eea034c6c94775841a082c0ba917f130e0084a7d891b06620d1c3db89628ee7082c103864b1a1e0404a5f471b834a082c103801d001e034c6c182ab040e082ca888eac8e1b0fecaba41d38e8e074a34acf1704e23a3a347c021040e082410594bf1e623b747b48101049a34ec11f891a82eb06940ba468d86f217161268f6886df089443c425183f648ca0bac02104fa0a8c1288017001e05d4193c0890553081c1058d0f19de099c69d417584a21d540108017001e0dbc0ba8089064e16f419485c5044a0aa449545c592de0de44b14329840e08241058ce704c633fa193c207003a082c00780d3064e32e41bc832886df00841068207003a0824105800f2b720da41b380d30e7207844b6832f06de24ac112896e86df00841548383044a23e2128c20d04160dbc46085c507060de412845c5913a00841068207003a082c007864b049a52fc45595b901a50dbe106820b03ee171449582a9119224a4294868d12360dbcadc892726ba23c2346c6e32256248a2e2c0770d1a1714476468d80420834103801d0416003ca5f80d32b72192c12688d68c97081c104820b1e2208fc75145c587060de4462820d041656e446b43758412082c1318271047e3c5a194c8fd017a22aa193c8c1040e0074105800f01a6243405e8cb88557081c10594be85530834105838306f2246cadc88f084a322acadc8898849f090474b4227844e0dc41be88fc844f254c1bb88f682eb05d44a9837912bd05d61bf837113110086010829d02e9085628f941082eb0854127802102ea1254113424f804208540ba88bb090a268a113c4831161085614d8020842716dc2df860a82ef36646c2823f197905d607a865b1931050603b817481c33fec76d82d91f25008648888cd0042005c103800f0282328c15080e11141050601080170412082c00781411e2208fc68781a5011105061098215112e171449b8021028224cc128824f04ce05dc19382ab0552089a193c20d1f2905de4668021002e082400781a51142022403b8d00828305dc1a3892f1222084401081a5028105de106820906520c9c0b8c733022500862e2893700420dc44974021834a05c41a38933119a053c4a586bb12220cc401088a103e601dc0bb4171841a081c0b8892f060e0c14ac789072ae105c62e2893706e60dd447989071299008610682070d1600841648307125d008619880210d16171449b820d040e192c497830d068e04a44a58933034a23340a78911002e081c105800f1142022403b81710efe1f5ca02834d0cb333a41388d1682e307cc03b81708c9700842e28371126d00860d28021125e083400b8209001e24440a082d91e3608fc0448d1a828324444508017040e003c46680e1811201dc6774021804223cc34585c5126e0e1c1068017040e16dc2df800f12960c1c1868331068e04a44668911126624fc0a785230d2225343a98f37128a060c0d288a1011207cc03b895d1a6e181c305866701ba03841fd847912750086345820d040e2334010892f060e0c341988347025224cc0a78141034b0a846514141922223340f688a100ee05c43c087850f161dcc0d24021919a06640108207001e0b1c09581411c1a083444145c5841a082cadc88f306ce0da4466820903c21ce419789330b8a25344a59463127d186e7998edf047e34f21b7c19506dd1716106820b22fd170e29486588b7b0d1c9b645b5849a191c8e686648b031ce4399958b06d515fe35d814f0f061f6c4388173280a1b540949262842f17541f782168afb13bc8fb456b86d60d9c2b4c62518b5159eaa4935f280113b65528637155113a628f8ba28963464444595212b6111fe6a683a387da0e8a237cce51a4219d46ac43a387e60f9c69f43a18996)) (q (ReplayFast.packedGroup 6 0x3ec24cec0a72871266e0178942932f08e4441878103d12656aac825e9327078c0ee81c2932306ec0da81e88b4300bc02a85a0931b02a43139133113e109a2d0c08127761d9c2d092c2902f205c24b498b948e29043488a4888633b544c3809b0862103a4c4cfb705de38fa4c3ced508ce3b4a4c2c2e71dbd035649080d4930704640124981820603fc0f4497f8a1e21fc924948892fb25f44bf89cb026227124bfc12d025e27924bec9d7143e04ac4f6497b81b61c5a4bcc2b7124200924bbc2bb04ae0092292c525010d155e0c985568aa700442a945d3823a057a01ac5d3006a4c3a4bac77f0a0925ce1778ff692bf1a04160448192be12044af849117d9258e4b189731bd209947b9497384ce09cc6d549718c46109a2a7c54f2b7d25be4fd8485170525b6249948e86cb00442ac426186ca09824b5c27112d309bc6fe49679c720bbc16b8fa692cb0b5c1718f8492c7362c778826d1d4d25867558d9104da3c2a4afcbdb09062f624aec2671d852566249947a92af2474a36495590520412459d309292d218643088b31c19254e4a9849113f655d471b49539712281c240957517391b6e04786da85671074379958108f5044e159811292a3455c22e494fa2ee47bc8e2457d87ea15f24a6c0ed0531252e1448ab080d301a403281e88e1f078c87c905f0ca611e202cc3e1088617440198673072e043426b90b303be0b6c4a187f30ff207b4885819b0f9e21549d482b10d42053c37187450e1e51a4433809900b21e5a24ec6710939021602f808500ba243a4a4c35f03d1251e2e891ae928b0b6c9d4494389ae20d488f829e928324240d881e8927f24fc4a08e8109a239824a0c4b9097639a249fd4b91d1524f6294874d27ee428c990493b816207a21bdc6e306f62fd249cc1fb234d231e4638937926e05bc0b58e0a926f33b40b68ccc918f434c67b40bb8176231a45cc0bb11711ed605d87b4919702ec46545f7817617da49ac0bb263d24ce05d939e926302ec553492f8176451a496c0bb17f924ae05d94748f6702ec3d94927817652f2492c0bb2aa5248e05d937e924302eca3e491f8176555233bc0bb0ced247605d9382923702ec9cb49198176448a48bc0bb21911a0605d8680922b02ec922411f8176047a405c0bb1015244e05d91ea864b02ec1924911817648a214bc0bb052d243e05d90be90db02ec436490d81764512485c0bb21b9242605d9096920b02ec8454903817642323a1c0bb0e8507a605d81e8920302ecaaa93be91ff11dc1fe45a58b4a103a47ec5ab0d4123ee5278c39090a291a47cc03b020223ae88980d48f4316ec2d986088e7b17ac4234737a67a119c99988028b3303ec22188948177453c05d459799521fc205dc5990176322c6558271192d10b620485f30c0d0eee22c83ba83cb00b411f87a083bf174447540bbaa96438c0a582ff20fa077c0f281bf085a02ec39e87370b2e4d6a3b4c5bb0d5d020e0168c730ed2020a47bc061260523d61638348810700b402a823f010523ce00d825e91e3276428b89de91df0b1c0a548ed801243ba2ccc59918c923ae16d8f4091d317cc1ee480189c2237c400927e91cb17d43044135806e04d2471c0370272447c1d648df89c2435246ec5d305b2539246cc6731185235e16d954691ab42cc01b92d891a34fbc2ea920f27f510b6468842d11ae23545a048d78abe165c2ba85731689235621685970af62cea469c00b0036051a2cdc5d908c510b6468855d03ca10b4938859b11a6157c2b18c57090a2962469c5970b36233c2428c50919f294c2b98a5c885b23442168597119d23462ae873d0e6e1c72467c8cf0ae6157c62448cf988a158c61f445180124afa216c451088a10b465344518b2e166c87d9325119e32842288c80919f112c2268c848657147c8b84113868e1604a37832b0e62044a466ce0304ca3e02465c03b0f69232696f8ba70a422a32463c7552aa923164628add0a2e2b62462c51918b1127608784c10939230e2e884d108961c143af885e91834c2416248ab9156055c28248bf832a1bdc984836b156222f60e4921285070a0c395921890c71bac43148bb84da3c3a3f4c24d0fd2487a45bc587031622da45cc06b271522de0fc91b0916b1094311871c91673b7c16d8eb2916303cc01248af819e4eba456c67b27e645021ecd3d108ee0f62455c50318061b0416048a988aa43b42d89056914f4acc1e348a59ab60fbc80f45bf8b7e17d42f9806f0049228e37587188f9b1f3443b48a1814e51ca44fd26d2772484a44ec8491072007a44dc0c702092266025927c8bef17dca9e47a98f524c1244bc5110d72157c24d918b10fd00460089578811f004404741938022064a447c0111919222e00892369107004491a487d80224f7243cc0112931213600894d490970044a53482d80224dda3d7c0110f5d20a6008926a8cab004432a480b80222fea3dbc011111d1936008864c8f0f00448614785802243da06dc01101b51e0600890708eff00448394025802200922e4c0110b911dd69a38086895f1a0c2a184ae8ee7104c194474187f61822393cd8104da3a3a38dc10d0ce64b3a0bac17508b91a560f892688743131c1d0468f8b9a202a32cd3891469192e2fd87408b6f1a0ca7b44a58dd650ba0c7c18f094903b6008827d004203b22bfc389224d146e872957486eb) (ReplayFast.packedGroup 6 0xcae3a6832a8c9701ac325418f8dde063a00cc1ef003104ee364813a8f5f003c3d74c39a03a121461c8529159140764e98529148d3d0e7bc902d1e86028c81d4fcb85d20bac72649af885226ba658ccb1203e110c6fe4e65888210ac7e54cb9898a32e2731cc33090a2902264ce63099239921d6c03725b20eb2731d01d204213547314fbf9e8a40f481780a31ef53dce7b98fbe9ddf3bbc7544e939dc63a4c77080a31d4944ee7138f3c9987003c6614cb9899632e2896d01f088a4072723c4b3099a391a7c1cf8308b9406e0bf917a9d730bac16a8eb8989312f4624901a9ee710fc2228fc0888f3dcc89684471b853efe7e984411f7d0ae615c83688a3b14745655131801e20a2896cf731f7d449e15b836685af4e1472b8ed905ae3e426c5c71f1146163a6a8c5c10c4a36ac3a14cc38c9a362a21bc437198610d46644437889e10dc6a84c3fa2ce30fc8c6893ea22f491c88b5123823e24c288bc2030ae615d459851138c9a1d0a5fdcbfb0e853d563a886ed1b321c7417a8f552281442e3a8871c85ef012417b4e61846a398411944218166108287ccca5058943de03490eea1cb180c2e450dd818a032c01250db885e3502869c5430b1943260ad888aa18719dc92050bf8dda3662855c6eb0e85428e09e813f0049427e0fc80cf0209425e93880cf23e9424e849824304823a42849ccef047a3402846c4d709863f6a845ccd51c4208fc7064ca18e7232827f2c441089237321f3c3e707e60fa47f2507387d23b82681cd03047a33c2692cf1f1a493416121823d1a0941c693684ab192d41a64868234a0ab2b8c9e88c30a09316e42e086cb1215410e0088918971b34bc7d781691c9d2bfe5c6857b15fd40fe0c985549b5f09bc1318dae960b49845825039910624ba81bc30d095612c2132cf671baa099476d5035861a469c16250318e924702815c905028540a611291c8a02f15d42b98b0aa027404c58085711609404e2ba9476a01f212ca52500d8cee1aa27b9c43f0886372278bc59108c53c467b98cfa968b157c5a24e9b9e2e3a6a40dc81b04ce09c47884f739ee6345a7abcf571d7e099c7da4fbb8b5e16e4975821c99ff3eec9784ce799ce099c67f500b98ca4812674d00b19d209ac677500b84ce09c46874ead920a50f26c7d4bf209209a41378eac92d7363c4b58dd29f6f11247394059906e0162476c21b20ea16bc4764da59b4a09ac6e04f858b5e16ec3544f83884e15242314f7f87de3d427b9c2631a753c2e1f78f0a87cf34c41f38d369eab06542c74f518baa08fc9e54f3fa9963dea77acf3f1e753bbe74b8eef01463bd27a7ced501463b4a7a4c4290ffd3cde3bf8f369e8303340124f378f0236aa673c10119cd33fe0808cfe902f14a4998461da67a119c40b40a38c3a028a747cea104d63afa40dce8f04d63a42051c0a308ce206c99e4f299ec2098c7da4f179e2e098c7984f0b80aa08fca714d1399e6099c6894efda91a0fcc1f38cf29d63189412d4eab84d636a2753cd0f04da32fa745c515194e182a740cc9318c91c9e6fa8023048609043938d089cfb1724527868102b139e631287429ceb356c1218f069ce7119c96e956d092d25a67fa89691e0d37166e294c09ce309bc6e54e6f84e209cc6e04e6b84e63f02734c43d1d6139862d792b09cbf397c13a82691ec1397e7da826d1ead38e62c788a30b2938de10d90750b62002c2114df9883e4a342104b6796ce2a3c1a18bb69beb543c6fa826d2a5937d66c282671b4937b67e795b71d9137a600491fa9b5717c43654da780de220a6ccc7510e31365e33b868106192f761a2833d13ed2b665ee8ad880f3282403c8b8a9b27293c19748d589ae23526c8c4fb0e85362e31485c89aef10543144d598162097a1e9d39b07a649d26a6c91b21d5265e2fa8069132d34fe3a586d89a3b347c7d083e51f3934362e885d5298a3c3a355c5d70cee1aaa672c4b1032132e62648e8a9143010c4504caba3fe42da653c5f32ab932963a18bfd92162ff2650c629011d229645283f307da352264cc7391931222e062888a993318a45274c978dee4f4a646c45d08c610642c84c8b923e44f220bc4170f55170e0fa85c2990b01a41194c81863e1d0a639c90d047131661918742915707244554c5198a23ba426a8eec98a3134c26b8f0c937b26f482a4c4989a624fa61fc93f09ae459a5fec6f10b912fee3dd86c50b91259e71c8967286a3c2224fc1f5093d2fd602293b6919f233c2af856314b127062dc89c097cb120c52549a39346338c0b68d5a97bb44c4659816d1989128600884a0974715049944b838982135c6fc4b41923e2cee08f913c95e335c46bf84bf1aed2b668988cbc955347749944aa78b2a499422e4a5d94ba134c26a8fc294bb3efc26b8fd494b713447244a5789ae135480e4a538a52295a264c4cd099e13248124a4f8d8e1b0c2e448f194b623c22acc01103261562526c25f0b820b1251ad0f5146929263118742946b123452649c39e5e407a4e0c5c10d9526fe2d89372937b135c26a902293771a0483249b989f2057a4dbcc5b0b6243824dac9b51a620f8469749b587d20fbc7eb49b395e204e24cdcd011e523c6c710899b1e6526be84a8df0935b02a42b582589357029c06949a9801e1d4443e8718934f05a469d49a58bfa56724d1c16f02d23a124d0cd23295a))) (q (q (ReplayFast.packedGroup 6 0x32ae0a5872b2b8e32ac754d0cb22e6535a655ca870a52021a543c72b150e32acae3834115e532ae543872b04224f245b34a8782961cac5438cab049e45cc2eb921699571cac54395c706820ccc55a8cab05363a02655d5c7068212544ef4a8782961cac1088b67150e32ac5b38d058a3e0642655c72b04222d9c5438d051956241c53a82112906382a655ccab1a0b556c57b4b67a196086c764490381fe240a543c72b04222d9c5438cab920e0512543c529150d2d9e0a58936950f1cac1088a8716ce24dc83a82190436002c56c89390b62097c7ae826d24bd2d9e290872b2332556c6374a878a420514637937b0c6e392a395c8c919564674543872b0ea60e440fe849513e91cae53d919d16ce021c3958afb090612545af89f509164dbca9f472b8c6e07d43a6857b044e0e0c818883f0e5652ba543ccab11923aa4682890714ca0df4543924b236a0b8c76c4a87920e29947e88131150d3f468d78fd11d0e46647844fd182963f428d7c2e5235d34166828b669d5332ac46483431d52241c584837d025646d60a28e56a35f05147434fd185ca051470b4ea986862d9c1bf8637093e2e9a655c8c924d529f66558a8d066e29f2655c34306692d865b08086858742dc65590c7058534161bf86371fe9333e0548b5b851a51e254ccea904d63b62127cd05049d091e03b824692cb34b4363cf271d9d149611e8cce87cf01a48fd40798a4a25942928b8507ce1b1c54c91ff0c1a0a8403c92468d8f14945c283e72196086c7e845258d8e14940439235068a48cc54c46c787ce2b0c914923487cf0f9c363896596b648c430646c787ce2e1492586c712ca46d48d7860ca36b432c30692bd236e182c33491b492cb2e143458a9917162a048658ec90e9a07d49328b87239e25921f3d24b248a4864292924905420f9a90cd5c71532492c1a082111586363c90c8cf6a4630a84918526ba196086c8685269854228628d7d1af0542491a8d7c2a106862b1e2498a08953346bcae38ac706822a624b2d0b712ca4ab45b45265950207d45c5874d16b6432c34592af27b6259448393648d8f1b1c931d2bd24814986694823f1e45496e2ce8eca9e3b3bf4138823f1e39492692d92491a09496e67b82411d2e49262eb88e4971312545c452478926271a922cac3246948de649823327a208d40ad955ca46b432c10d917d29ad48ce6c78493139548a66c79228a463124c4fa5229ab8e0d048ff8ac7243301ec4ef4079868601e28ffcd5d05ca0b9c67b919919bd46be8d78b8a849f093c67b51f181d2313a363c6c723e2536410d51f18d8e47c429290d0a3e31b1c5618fd08d8f363c8f892192452149430683e78eaa0e440ee81db16ae0a74649899f2ab225a44818c5b264e47ec19691ff0d8e33a440d83db04820f9c5ad5229a42e2e14ae382110682277c563807b19fa0b846774efd99da348c1388d2a87cf0f9c1388efca433447410c8462a42f4c6476c82e11e1126264c48ebea41f3b2c7d982711fa53f467648fb105d63f428f8d1f11b1e035c9b687550c19482e08e82c2a407370475f82731f6947fe68489a314f547de9e793aca3e3052c6c791f0a18b571c1a090c4a3e347c41518755072207743338d830cb22ac43d551f1853a1832238c61f0846153423881e8a3d720b423951d9892a282202ccf951cb63ff47f08c9b00b2375a5a2c5750ae62d127f3c4431fc1016602c8fe6997332e42644d8f854218324b5c46308ba151c4b8496992d2363c4b5515182ea45427a7cea31e9e3a4263dc37920612f1663d8bc4a04712344784bc5a7f2408c2248de294c3534ca6d4a0d978a2832528ca610906125452851d7807a06e40d987b4a39b120c54e4d8f84ea56f26c1cd831b1d028e7178e211ca2028c72951c1826204bc5354861a83621828d6c4cd09663952816d2ef08ed09ee060827a99330f3c20a85c895b7078481649d593aa125456d48eb807623aa62fc11d21cd312639f8c9896af021c54b808716ae0cf453d4a6194c2121462f4c3f806e46b2608c339182124fe61f893f09aa31228dac713123546ce376891aa36354fc5414a97868a2a5a8d7cb5b06862a028d2c61f083d04862a79122823b048408e81e8a32b187c21250c586662ad219ad5c7066a2dca855d0c5274129263a990aa8c3f187c5245193aa5612445c950f5974a12545004c37905a55d2522d0f5148a121461b5191891a122c5034be3aa5252da5efcbdf09062f8a50ed3e7092a120c50e518d96be120c5b14bed88fa2fb28c5cbe909062fca4eac9dd09062752897c47508e647740ee81e7225d0cfe19f8190952f0cec54b518993a612545684a1b97c6125450d4def889210bc6f7517ba2aa2ac28bcd1dd135d45dea058c64a2d7564c9774dfb9bf606747414c0f868a0ce4607516786be4adc16245278b7216c42e089508a3b149c28e48c5918a31c28aad1dd212945465538462a18b431499a4ba388ba2e8c231514f8972412a8a3ca41092a3102462c483118927be59a848513dd45169f19217092a4f8a8a0c82d08f1437e5c9849513f942265968483164d40f688d890ca07700348a8502d83b606fa4bbc20b12ed021600980848b330fbc2cc501d872e4caa447c00f111d295e2fd90889287133c52b48d7806e250a44dc0e511351bbe26b88d685731bc415c465383e2437a159c6530565) (ReplayFast.packedGroup 6 0x182c7458d09011e3bf478e85f302ae0fcc92d817711c2140a0e8c2ab0cd20c2c33386770bae003c561900d0c0221f42e489190d92074435f906d0c52415c20441d18556003c56186670cd20c2c2eb900d10fa246433b86010b921a2c14e86c90d6a184456183df119202e426f82ab0542197c03c936d227e2d9c06b922d060a076c0ee842908b2115c2c282a523be18a4a4b8cd1049634947238d091a4a17341d587f90fee20bc429863d03a22684138893683a314b43a686d310ea21bc3c890f30fae33fc2428aaf03a22a4a67fc9db138a0e0c9b54cd19a12424c6538271118e1cae39589de994f0d1419d89cd090a2aba649d02315990c2e18582ab0cd201e4544d36d19250c2e155830b11922314632495785562e1428a88c5918a1afc65b48c58e4e0a7491b430b8556003c03c86690cce2b0c63286030c020c2c5fd85c90d0a0c1a185cc6515861a8c15586670cd20a8403c85c106161d0c30f886d0de645dc1fb83d506660c3c00782310ffe06f47b98cfe86170aac561860318ca232435186670542003c03c87390d920c2c20483d5079a41b46848d25088230e418787ff80862d9c09e80c900490c2e2e0800f191e011c82b87ff0c5202a40498975241208c4a4b830a8f832b0c300860307be31944648df50542197c2e086270c4a371448c86c9153e05dc1fb83cd12a230e20bbc1771a1209cc2248ced1d8a3b0c07d8e728667164422d80d682e30a7411a416f8a0605c4282416d82de05b41998cd104d633523dbd13f03b244da2fbc7430bee1b2a34ec013032e01a2192c0092ad50aaea8682ab0bae181c63292c7194e076c89f42ab994632a4306869d055601e419287b721c6342418787c1118a206c1208ce88f8317643e08d068f6f0aac34e8325196e4474544860c864b01e46d291730bb2176c2fa8ca90c1a1fc44ab830f060e010c08c87b7156a0a8c6e5936d03f606c482c83250471372e03c91731b4a176c6494da5a2e6176c6548d8325da0a249d34c9399260c3a65bcd09212632dc13a8cb5048236020acc159210532de11e824304e632da45dcd9511763aba6c2d1dd0545341e2ce8cab995633e411e8d069957090c1208e9895d300bc03f4a9d84d609c4750469d80f21a742eb8a9d20ee438c17c800b121e32a4a86860704be17c42f9959322ed2a7634e85d705561a8c30691730c0e17cc20485dd15391a76306869d00f22a5c1874a8789961334726495785222ad4151490f9cbe36946e5469d80f24a2c3068ca919461a8c543869d118b456c462813d16cd23160548043004a255c462890f02b6319234ed28b1dfa0aac5b0869d0bae45cc40d823f1d1d1a769458a8716c23d64351869d195606f49e4871f241e18dc2628ae8995701e494586a31927010ca5a4b67a87a4cfc08b81151302256a4abc04311424edc4ab806b08112d867948ecc950f1a8c2ec87c10b3a483a351c6a3240639c476645a38086168c049469d8d3a2d848718a8696c34a2c34ec69d126e0ccc13889a095b30474162469d8a4214a41558079195254346518c6527922d846378ad90d3a175c351860722e6023c02185f30a06547c54e4b618c6e1a7256cc71f060e1a7408c90b50d45231606388c4956b0a6c551d3d108112316012840907aa0f4446240d98152036254fc28921052a762ce92611d952a5e88e8a898bb610b2543cad9066609d44d046bf851248da351d2031cde3e7a34ecd091f6a3b3491b828904c63d82284d3e10a11168e08180ff1d590cce4d1925e85871a8c2d1869c85572e14155849527ad0aae15582c31516122c54142c38a422e4424593d685570b0c1998a8b05560cd62418a8486670b0c29082ab26c50b0e4e3852114010aae35f951680f30ccc19a82c3054201e40a58a8705562a241278341053a272c8fd9221090a2a72544c33324d50aae5438333066a0b0c03c926b02961d5453d8a7d0e9a0a844e386010c06003c333829d1cfa324c2468a8915061ae4155883d10e21b443459216855707dc83184850aba2a1420a82ab08b52a1e0a58333066a0b0c1508079010e2a344ef821116ce093c14e91fb24421cae2428adc86670b0c3958333053a2a1c1a08a9719261dd2543d51716c2324c53e4333866a1cac0438a8d06662ad4161829d1d011cae3958335058601e40a5851f153e568c5434a9f8a3e23241ef8aa30b3a2a7c214865f042233b476580fb0cd2199c6c28ecd08ae11647628ec10c2e4e442e687f710a618f437d86930d563b3a551c51f150f0a844eb472b810e0cd4546821105860a844ef8079029633b407d859d090a12346c28ecb15ba2b4c22c8409079a319219ac2c30542003c03c86030c021cacae38755066a0d0c5ab89f5090a12345af953f0ca20a7473e86c3882a1eac276c1dd07210cd616184ed0e5601e415095c71412052c2428b9f0ca2021c19a87552b8e003c5d3812f150e21f44838743028a1b0c463924105ca3a1a543c6ab242d299e20a845a8e5749ac276c2c309da571ca8b8b6114fa0a7464944ed8a522324161814b0542021c1088ced0a424582161c14b150e1cac65580791d522d5c0438aa50e9654347ae824f22e6175c2ec8e7509da18e43a9890705862a6c4318a67154607c42b2818111ce20ec3c591850252129c6724f5d96ae2a943ba952323993aa63958ea9150e32ac043851f153d)) (q (ReplayFast.packedGroup 6 0xe0c1bc8afc918f24dc4d3893702d23a9a182ca7d218a2d5a17cc20300f214bc9f883fb0cd20a841c8936d03ba4494463830514fa571c17c48c781ae231a182c0790a5e0fec33483910c02180c33381db124a0c144a88d82860b10a416386010c060a8400780790a5e199c1fd866904060e440ed89250b9218440ee912503d64db41ef8b67061e1a2c96386fb10fa4444436855d08ae1ad42788ca10126009c150865f060a1e8c4878b8d1812329c73381691a91329e95c8c0f9e02130470d4c0984e22e0467881691c1d2e3645f8a00860b34248498b810609007685e801c96c327c42428b36921f2e3495c8cef02d23832463c8c726190c166848f1f04e233c2101c30521c619a4333829d00f214bc945860307f618041c881db124a243c150800f0b920e440ec899f2a5e086c03c928f12a21894652959909e236648a6859504062e440c88a4100ee34a254ec55d102d22fe2428b9886673d647e0430580f214bc03c83fb0cd20e440ee91250cce076c492936d053a4fc430182a10d462d9c18286af06a24a1c863833286a32d8454e8f5686672ac494388bf06650c1615086a301ae10a43008603001e1724308807907f60f7c32f82c7060a0c3c96386fb10fa4444abf886d08ae525c6508093004e302460783511d8209c47e04351a5723b1c705835109822e62607cebf25723eba604cd091a4a2e062e69351221d2ad697885210a3e2b4a557c1e103c601ba54ccd2d05de334a549c91f094d2a2633b92c6950f11046974a7d94fa2d5a284cc030a1127f67328fb91f810da60078ca50e72330c340836893db03dc482469d802a1a7205fc9fd018202fc4f649fd965202f452049a386762ab237cc6250df1268648690f692af06f406b42c1823a0b0249bce2f1ade09b472d490b87ee117247fc3d500dd231e65b86a28cbb1d0c48d865c90a707f488347ff824207a23e0c47901e647ea17ccca70e55093e5438e41099e3f0a116c91b0b91085e7e782170ffe371a10bd0e3219e3b220b6c06b0efe174a03cc2f90c1a2a5c17c80790bb245cc6478ca32a1a32a40b68217240a456c8a08ded049e45140fe8104842f0be403c85d922e6323c654816d21a2085c3e0882e842f05b412782f9054647748a2407982da25a417c860d07be32a40b68079058e434411680f90f82214c55a88c71ab63d1410b901e918f099c78994cf1a29214e07c860d07be33dc7738f070882214c12794c31d2d214e55a860c8f830a6c62d422d80f205b417c90d1045a214c30683df2a1a0b1c842824f0f824ae421493b701ae010c48392c7061d1f063e0901e845b0be403c816d21a20b1c783822d105d1e7e32d879e845b0a8c13e8ca9210a456c1278e9719ee01540548ee7005e18341ef84092322437c8a2910f0be623fc3f9860708ae1e9c2eb8f05045a3c242d388c2918b2e043fbc48d13f50e8e24989fc82ef05dc1d18b950d870cf45b542f982da1b0c87185db05f2182c14e8fbb0a590be60b686c321c60be4296c52d0fee3dec1348ff48fef09d41368f648a5b36b46fe826b1ba50be60b686c3118a1804361911d081241dc005928b0bb6438c3338669054201e414e825d251e17044a881131216354427d852d079a0be43fb930c918b438c6e38fcf0fff09d47d846c382da01e4361830b240a1ffc361482f905e214e79f827104ce3d92417ca991e0d1ffe1508755053a4db499391fa8d8705b436189688f3f03d414c46c38d86551403c816d0d860b1c150875526da035c214879f049e199c9b6839103ba1ffc23f847912dd1ffe99385f325fe182caaf85d710a51e7e6938ec929ae3ef41f792b88d8705b403c82c70f3e0a8433486c3191e1ffc0b689688fff4db402383df001e0b1c8e893270126035c2148eef1f7e1ffc13385cf1c623c4c68a816903c91b0e0b68079058e1e7c12786c3105e25a2429c95b061d20be3348a888d87102430086030cce19a4150800f02da19dc2e4882f12d24db406b93270d860f72417c6010542180c334866702da19dc20483cd105e48144a8930c905f10241ea86010542003c30186690cce05b433b85c90d1601e49b683df058e035c214900d0ffe21f489f871d10da07ac2ae86b50f46231c4d192b90f8309c47ee47a38322423c546479f9a4e3b2479094d7005a432c1ef8fcf04e6531c6e3879f0f461d643fd910f1f7a323c82b8fc5267a3f2235fcc0f03210e8e0bb834505570ce460441778d7e2b4a0b6c17720ee0024155816d053a47ea0b6cc65055605dc83b800d2516438c2ed911d27e205b41d188c91586180420487c1121e1fde2588c0f19c91f063338669001e24c427d90428f2317041848391058a0764911458192d61c6464643a38cce19a483b800b2516438c2ed911d001e0e8c3058409079a26bc2c085c90c4a254448c92f109f654822c0c00f0b821b04652825e82db0aac33481772516438c2ed82a10b02243c0b6839103b6077474591df0e561afe65389c7090a2a122c0c2ab02ee01e42c083a38cd241dc00590e3223a18042f9891b1f7647741d1917912d6308a2c0c6690cce19dc17c85db001e17243128919053a14b62c0928e82ef05dc632430b85124bb454f801303a3044c12c4177855619a418586670cee175c00781d102ee18042e488c9118a1f020bbc1d105560c2c2eb800f0cbe2e14aac895722fa) (q (ReplayFast.packedGroup 6 0x3abc5094ebf84ce3d8a75cc203265d3a9e7f28ea69d5f08945044da39b4609a413a8f5311ae3dba6d1cda311ae3aae7558de49b47368c1358dbc9d53436c6a44ea79fce375a019c033196535066b1844b1ac110f66a48d41087a3302455cc0311553a8606b81bb01a937be1e691ea98a3314470740d3801e00946f780d291e7035c02188f293eb27d42428b5e97d32fa42428a1e9d33029407b4e8f86fa0dfc5854c7b8dc631ea745c37d196d3a1e1be837115f92fee528869116851a0e047868317f539f628b8a429c2b0fd423a44b389663852385c7450e1530d67c2929d0ab5292e23e848d149526261fa850a91d3051c93e8e7c85c323a420442dd890a145c61a42cb8596262417082dd1e190f3e1e7914097ff02bc8a049eda67e27b40a14bf197fe2fc26f7c883024d170e1a185c29973143465c4be3aa522f8a6d2c1172b1932860589166888b11146f740f381e6494a149c06505250a5631082948877157421d4983841a260a63ac7452925265e104899684570b6c11543d38b660f4a453c397114d0ea61ca83a880330e2c00c4b458e7e32824bcc20d12f125060218940916b02ac45a471b85b61c6a321cb45261519063208643108d2f965ad8da696874cdc24a8be4949f21541614a45948a16cc8a1465598ea2d2c2b18b42856b0ad4527832d0caa44521e8c3d11ce52586101906282830d140a0426584ca25824f7c1e103ce36924f5c9ef092a27aa0d1ce81034606846b649eb93d627ba0a4cb6f029131d62bd856518e9375605e83831ba93a0671f8fb3033e370273ec1150a15140628081e89b5f494481a4da786c21d0a3cfd02d0f3d2d6657d837716b10a5614a8c4e84cb36bc1324d55859e41846d381c493133b6c1728ffa930b262416fc2e305be261470642df85c20b7c70e498993123f2c76782ed1c150b2e1658fb285c70b8c16e82e51cb9329e6538d5492e725ccada94371c2d080e0fa82029ba334d407d8dd09cf327c409689de9ce3396476d82ef1ff5195e1e7865708e52f6e90a945692e7395c4b98ed8943339c450c8bda9bdb11dc9e88dec905b20b43d54a39a70e28e273ace8320a2130c8234a45a622062c5224293852608ca045c00d01151ffe27984f10ffd372e6e58a1c8d071a0c2814e73916211e2738c49109262892737c1930ab5105e01288b1082d1a7634e90ee9ccb3f8c7f483e51a7922f6727816b1a5d216e35c885a857f22f415f4c47988e44ba14bd099052e0f9a72fc13f0efe06e25dec077177939364f2849516292c1680b8b04911f07ec4474c21976e15ec5844a399842122c51c4e47827e40e2718c4a709611b563a686d49b23247c6c84dfd805e00dc6664df591a62182612c1b906492f8e5f1848b184937b623a847301e653c2522d143262216ec1b24a35946a29125c4c1e303ba06fa1b1c31d063e0d8cadf81e893f72e244fd4ddf892612445034dcb94a21a4c8fe4dc7a322437a458c0ef116130869c3905b1841371608e87b293d7120c4f546458c8e19145a74a19892a28620c7c18f057906e60dc81b303d1337e5718cdf215936b65718cdf1861364611885431b220e8242dc74b10b634fa6d2c0b70efd354618688b309612a86288852315410d8e0f48363241534563c0832e832f1dfc0cb80250a16019c0f44aaba07a43ba25ccd1509722aaa693c0fb1b0d0e8648f9142873f0e7c1d04aabaaa23bb2515caab00ee28aa68acf0d1dfe3ba2653d4fd1a8612ec6a54bf197ee158c5f8439f873e34542688ca69a2b0e7c8a7902097ff157c2b98bfe9a0f42b463243a1a7020e8481284b32099207e40f8e5899ff062c2aa4cf79a8a3ce411f8ee68bfb4f4411a8c850bf217f40f081e30242142a66fd4972612435a070ccdf01c1048e09195088973134425c8f0299d733f416a8cea99e751546cb4cdf9d723c341688faa99a3334466f82d52861337e7d382d11e1133467fb8f9105b23b62653c4bb202922ce45992989437329c50d4cb79db638340cf8d868a1f1254287852113b1329e24591aa9853057436487ff186123ce0db80d486c318941b088f30f65156e008855a95e32bc45c1cb831bbe379a368c74d0da1302601b802f19a9301645c81e9015a009249dc0ad12752dbe00693c087c30f848398cf087c30f841f78cf296af24844ad4b1f8232248a361cb950d862a0a3e3cbd5049a306a0e0c7c70f961e0c0eb817302f6070253ec4d10e0a007252ec4411cb524ce278893294b70f8466c4a3d9852121451e46f986c21be24d7d5930b19269e6748f1092df0f846a7495999be135c6ae401d803a217a4a8c00b20ed1ea63d49334929329747208a5b1c99249673c9372918f44b421f8441209d05de0bb853300f11e8e4ac896e8f232c0c1c18ba08d7f54fc8d88a9b06822b4a2e9cdcd0b033d8c1368fe089db13c490942f98ba62522101c1f703e227120f5c86f0da105de17c9077001a002c94586030436438c101807907f618043348667054213b429793f1133e0e440f581d903b624942c081770c02180c150800f0b920e440ec81eb0f221a2c963887d222221b489b855d0d7d05de4d781768b03003c2e4846308ba25ac2c089510aba187c1b6868b0d7f1ad435f87a3118e269c584837716fd269e19e908f16dd1afe35f89a7068a0ce44638c0506ee2c7a4d3d08f0e5513b62769124921f) (ReplayFast.packedGroup 6 0x27ea738c18b0826116c1b2845f20f60fe272ecb430ae629423b2c2a91ce90f961f293050eca210a70ec40100f1254e07c89529aff3a3472e82751afe438c1388e1c857f3abc65441c98bb242c2048c1010121063e10f8e7110c216542c8845303920afc909818e89431b0425050918dc2158c818508f8926528a2d2d0810eb2015c23385a5078d30463bf8efe96eb4d640bb4ab7837a1c7a547cab7151e2dd419e8bb6956f2adc6088af6956f0d1419d8ab6a0e7046c9444d55a2a600f476380910112021401e8ec7277a40ec8b790731aaa4894847825e9aab4db44cf87351aa9423e2e085b1120e1aa2839cec723ad41860d084d3076700dc09c911f0765416e29a9496a0b322ac255504fa6e635640df44b38966479a826c473052a11d280cd019204e130c73345018a021d0a3bac77512d13cc62e886a09c8f05e46cb47178e2e399a6cfce47205515fe0f6857e85831a041604d9b9b3e09cc1388d9a9b3f3cc41378d9e95f74134a138afaa09b04aca3045b58e8e18dc1bc86e30b69411e323863717dd24360f69452846b1ce4399890d0469257e399831f12bd410e3389356946f28dc2468c1ea07b006c00582531299293e85982e7149e1fe24a3c4d7128d40e622794808c0b175c302503586360a6c841502d87e22f5a812c4590781408e306917d02ed405e1a391489eff110c07d8f7e80c73b1c1ff8062a02b3b1c7d6c3ff01213e5e1c681e89d7b0b1c4308149920605226dfcfad1b7e3af41388f969fe73b1c8504fd1880253726dfcf9721c636fc13a8fac9f8f05ac26683f102693dd62ed85f307f6182a571cec701210ebe86b8ae280d301a48534033875e210c0194f5ba32a006c4984f338e6656ba772c7150e26246c303422d8e2a1c4c33b822c970311045c04e31a81638c2712ccdd14c208fc7124e9f892629026d7c1e3030a16fa4aec09102ed1c867ad895d1f8d10ce21c8d210e42098c13884331ee935564a682a29677218c0f44a6f801e35524f7c00f2192418216ccf331d220b6478d49b38b7a36ba1b1d3cd14bd0b061b182c0896726cc26684b293673b9425b8e0e9197245459d48298202232a3c2c1bd1d5910f62a19122859f0a8404841478ce604344d941438e9a224208bc04903fa050c49641159d8e0124007811503fa045c0628954822f0124007811510520e3c14d81fd05421e140a383470bfa3d5c3064115853604f408d811920aa0d2205bc115016e045c07f8143859e051208bcfc9022b04545b389ef022a003c17e829b05e601240fe852f267e050c3bf8905022e10f24f7c8c903fa012408a8143120a03fc7e84115801e0bf414d82f3016e012409e811521ba03140d8891d1dee26be3bf9517080714bc4174115822a1ebc2994115919225a205bc11505fa3fcc0de88c912d23fcc0248115027a3a7c17e81bd001e20a429784f30efe14cc0d9829b06020bcc05b875302f247542c5871915823ac453789ee816f0a6c05b909f0806405422e40b7935e405405b8eb125cd405605a8d829fe70124a4f811505360bcc99f8ef7022a2d9c17e8d829fcf1d3ca0a4fe5a4fa42b41a44fd1a0fa25a208ac04903fa36940a2934f028e06f44828115053641f421ec43d1b053f3e0de8b669f9301240fe892c9f833e9c3a14e6b8e3225ac6c5404980860a6c00582a1195209740248d829b873b047358dc29d8f01040808fc11be20a6c9d18ec69f833f2455a93a31f8204044b4465d8c3e19727e4c04102024e8c7e44fcb956220ba7e4c29b1f8b3b1c22e4fc18542101c3064fbf801e00927dec09100f10abe33a82af04521e6a7ddc5c923664dca7dcc2db27553ed6144830b21753ece2c581c681ef017407b412783c6049a11ac32304693ec603489a488c344cc2304be597ca3bda7d7c45706513eae0678b669f0f097412c86251f0d3e9e312825c9f3f07e40e2813d027e3a7a6fdcf9f24b237ea7cfce571ba6067c7f94f7b935a06249434f7988b21c7a7b0c0a907f93d7e067839c9eaf0f547ab4c2f8e0a30ba1cec1f9073901ae035815e995f32bc9ea4f5d95b624ac56d89149e070c747814f5995c60574781cf0303d13d5e3bf94869677482c197486389e62cea37cc6810df21d0a38bc19d1bc919fe43189710e2d17ee27d85fb0cfe1b2a79fd50d248126be8ea89ae9d3f44c40dc4c4f88fa314a21ecc4f1d3e24aa21bc43708793b3618f8daa8aa33b348c9426181661544adf40b1816256fc31282609e73409c6b183e520653ca68a68e25047a2982790d53b216d225644a83329a1b34348824f1f88025512743cf5f1d96099c7e94b599d0e2d6278ed309218e164270ad1d11c293c4e13a8cee8aa3154421247698b5e1da2526c0b1023a0d7c5264f11823a0d7c3d94f0595e224dc7f884d70b0131661488c589e0702c41af92fd24153bfe047850a8573424415c4ca199420c32690c26304e23dba675cceb05a20bac6904ae995d200bc95a4efd8b721704365861e97db0a845f644218a9210823afc5d10ebd2fb68838be297bf2f7c2458bec9ddf3de47f982631e093ba682790510e0e3fca766c4892a550ae615c85c884f718ec13d4ca5885e4aa2650c1e9023a3282093c1e7024e22c258fcca5163d3b268eb91b8954748045514ec79562360a762c2671b653b0e86c831f2b253abe334861e945f19fc48c4a13945e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39b407d867300ae166438191731952181c714933d266a435473b84650fc20e341c78105123603944b584a28fc3338c07d848324de297a381c50d0662197c15089a9092e262c23681f508c614bc2ae84df079217a440b869b0e061bfc44e473d9eea3fcc2ed917d0e3a02e401987f30eb239b471492db21a91c768718d7c8d970f24358c4df255519162e586a1234221ca318d1331562564c55445a1a5de564c899457f87de210a2b4c62722d64dca276c3970e7906a6a4a884682234474727400185fe0bf46bf82f1058e13b42b48e351f6a44747108e4f2746438c83b85db19aa30246b7800b089e15fc12f825d069609f42278673118601541ca82050b9603ec1f7910f0b3216843f987fd0ff21f3c3b5885505620ab400281110452030c42381ed035218c43c580010d3620ec195457f9ade35fc2dc860b0c0e0a844d4852701f6262a2b4c2fd04ea44742b490e31ae115a613a82ff05fa35fc17885690ce615fa2b4c2fd04ea0bc42b4857fa1c635aa2b4d0e305fe0bf46bf82c70ad200bc461820509da3ed488e82750b96359c6bd907700aa0024005800d16b615fc2658af10ade35e494085411ae635d41f485eb0c67119c30b88a68aff41dc00582fd04ea13b47da8d670ad20bfc6bf87070b960b1c350800110d217ac3fd8d73273a3dd46bc456f95e224c425686692a1915a613a82fd2746438c6594001840a0e542e586a110ca21a442393070ff618cc000885e89db0bf4190d0e3126e09ac13a8d6883a734bc1358d10832f338c68f8d6311ae35220c7c321190903760c790e3031e052c0fe8ec7020a039406e91f5016e0e7414d818f032e0a841a382f106ce074c27684831e2513b614d838f031e44742ef82a10e32228c2b786dd12e225ac6f88b7717262a0c5ca8b0116d605fc32286630afd065e4db90bb020a47d417880e51ded063e3f080b7071e0a6c0fe82a1032e1c7476384ed231a063c082944918b60b043588860831f2ac40f180ff01ca456c14a8ef7115e11747d386b1160a3a3c640818e89db3b1c1c7871d032e0a6c3f08ab1016e07f4150834719e623242b481e303ce03fc07288af17ca24ac22f89690b2213b42974569801e0414a248c5b0ad202a406685b90b621d0c365900d0efe32824d7cb891eb91f8619882a11b0603fc08081d30e3a427c0cb848315162c1c5d28bb507064faa38ec2a1035d17162e282711d7d1716752826b1da1065e15081af05360e3c4d7871d03aa3ac46c186eb03fa452c07f9123020248b43f0800f212e031c066860f0b8a065c29749af8fc20e3c15088bd8e2635323f0c00f071e0a6c0fe871928ba1c7c8638eb11b0603fc21e87e11c72031406589af13211f8614d838f0e32431c7588d831b1e3ccc00780c7019a183c297877f07f6142a307c8c9105d17160fe80ff023e04741c782a105360334007852f0efe41541a486a71dca003c916957b216915be4a8911d071e228c8638719053625c48718df112d62d345bb94e70b89074e150856f03a62e8430790c90bbe56b40d741d38ade0a6c5a7838b05422e743228a8506621d1c0e9837f06f22d7c5bc8347242a56e45cf8b6d0dba0a943f041d385422e7431b856f053619145a780b703fa3da41268b79261206245cd81c30aba074a2b7c29b169e0e2c1508b9d0c8a2a1405b8b03117a1e445d086370e8e3da472d824d02562de45af9309068e2e6c5cf8b6d0ade1b8435d91c2917b0a6c5a78a85016e43443078f691cb6093409590ce8c1f0a845ce80b7071e07f431c8637171e2e843078d831f66447476385df08ba04140578e6a8c1f0a845ce8637174218e45c7874f05362d3c54280b7071e02e408080cf1606434445e8b79049a183c5cd86eb1a9a228a45ec0b92612431c0ea917f17361774a4b925d117a46b45cc50c9950a07d41508b9d0e9e0a6c5a78d830202269c05c80b7035e033c864816b1cb638cc1318e1aa1932c0c86590c921a30ddc1be90cf96f22d7c86382f522fd432692e8f691736093486450cb96061e445d0925d0af631ec5cd90c9a6122de2449d0f30fae224a789cb53160e2ed43f48b7c99f709cc65f4983996a3c4c67d41b3858e0d24007829b009242f408b81b311a61e0448e89830366003c1638349217a41f4862cef71b0542f606281b10d671e044c04285829e089406f80770d661dc43b687db21e60c643968284a16f1b2443650b581b61c721f5c05707d60f1a850c10d0ce6466a84cc589292d0af60f081db03ce047418e9137057941ee0dd886313210f4e2e083d284f70e0c13d43d1802e0f42250c5c709410d863988360a08f3e9c9064e818ae63a024afc73f12bd1e660328798831b063489350419d8e427a44dcec7113500fe1ff803e980b003c3a8911288e31cfc23842b5841a0ad253ec50d22ed24ce4998c8a8417082c602412183b20482445c1f911150f4e2e383d287a300241e844a18b761282225c44b14f902362f9808c86c31cec1b045398dc2158c29c4ae9899a1734a708ae89d5f19448614bd98b921064661448197b2120424292689d0307d4290801e8e5f0e243a286bb0e5d2ffe49d825c884b14cc7de441f884a2ffc20f4c4f8916313a59ac48b08fa2cd2724c441087e10ac8204dc9a126546a0d1c1a31d0237240ce8e489d1b09341bb860e9bbf1d1c8234ac593a2125456249fb9bbe) (ReplayFast.packedGroup 6 0x438c07d8db481670bc417f8dbf0002135c01582070b960ec43fe877d058e02cc0b58fc7110253d4083813506ba438c6da435d800202cc163820702d603ec574413589be0bc417f8dbf0002135c10382c70e0e067414f866b21c644f46dd40b385e20bfc6df800109ae00ac10382c7066204d40598707033a468c35c8707053e19bc2e583b10ff221541ee86630cc24ce48718c7c816704d417882ff1b7e000426b802b040e172c1d887f910aa1fcc3ac82c7066232447c5805701663e3ca6f904309ce1c0437e93390bca11b41e340b385e20bfc0008207074a00749d182c721c602cc6da8f930d1e09b47c68f4d06b71504977413589be0004015820705e20bfc6df82c7026a14bc7c841358b96135c61f810b026a0ec43fe877d215e1fb438391a3053e499c33788270fca09ac1ae8384840f0bc417f8dbf003a4e8c00082fd058e0cc47ca8d1f192a00ac1ad8fa5077a3dd47ce8d1d1f42174426b83b100ae1fcc3fe87590efa0e4c1e484df20ee00340228dbd040e4bdc7d184af0e3e3ea40e38709089a2cc2257c4af227a1386517950c8727135c2d385e90bca532414f87450dfe4ce21adc2f1003a0d6c1e08f9c86b70bc417f8dbf0ba200049d182f11a3e0b1c7e390e3040d0136026801d20fd027626f849c80a7235c0ef81ed0f9e3ee40bf8945021a081401b839511020e4c1ad84e100a602743ab439387261f9a250c17f24e6289c9a988850132014c0eb4419899e05ac01590a087bb23f45c040c38e0e19cc35088650f9e0ddc7dc40738efa1dac099800700e6030a103cf95033a36f2018c4d500620b1c38281471f12048613a8db68167067c0d080311b9a37646eb88d91b69007600e85db0be6182c2ed90e1003a0fdc22e846305fa0bfc7ba80b3227214fc4d483df0be6176c9d1800105e2081c14e8191043a2ac400481210332164420c841307b90486215816b1eca374c1368ff4816700741fb82ff0a7e26a47ba85db2746000417882fd058e081c1a3829d21c2118c22e812109622ac405941218eaa2a9c2fd854d1712199c09040b387ee117423189a907be17cc21484a11b7e18b4086819d016637fa250c3df0a5a319420c85910332368a018c031094118b66df810d11c6409c2d2c2751bcd14fe00e85f30bb6181a00ec5db21c2447400e44a1805600dc660447f95e20674188d08d1fe10076188820705fa0bfc17885db003a14fc29989a90c0214bc231845d083215342c84419883212842e4431185fa00049d1801d0a7e0a841988409068e153423f85a516322c945348311127916962a682a10c5a2b0c6fd85a50aba28ac8af86bb1d7118b65c28a8116d22e2c6fd86bb1539169669b819d198915be2db84b08a7f176c30385f12746117410e800b0a7e0a6c0fe9107071e25ac32e454d83f606fa29fc38f0546246c8ee896a89c314fc43b93f68167379c0598cca87c732ec13a8d1e875336fc69e8fe31fee0434059c16b075901662e585d11fc1007600e80b308b900760f185db003a16ec2e08f8308f21944303401d8bb6078c103914108ba3e0c65482ff0bb6118c2a4938d12d616e430583df0cbe36643089329274647d40f181d90852000417882fd058e1d541f1821d224600340138f17033200742b78f0504d2368c13a8f80803b153410084e11b4610ac2e9805922c200741d488d70bd63e2a270cdbf021a238c27085d28a9b266c6d18f1904d63d2a154c7650552135425e904a8a2b13244a18cb909a641420c2c1850a9a1ef482f44e982024ef2044cec70111139631c862d1332211a270cf7104d6409a215cd3d1a5e235c68d43e3868e0a74730429f8ebe0a7a188d55713cd0ab66ff8f751bd509263848e88807f26744c08ea0806726fc870400185fa00041248e6d0bb600fc8be8e2900b6182c2f180331d0a0ab473383e305fe35fc2e8871d1c7a1fcc3ac83c909be1452156c03f29b9092601f85db0be6182a01fc2ff05fa35fc00082f11c7619cc72d80331d0a0b1c1ef82491cda323c01f8e6719c61744797873d273a1fcc3fc87cf10aa3cc4215831106f20ab2215c03f19c6323c7338e8520da38a402a90e31afa14a42cc424987be000417e82f11c7600cc74282ff1afe0b1c1248e7f096a1384400881d1c520eae188918e84930f0c17f870313520f7c00082fd19120bc471d80331d0a35fc10785a51cce174479787e100e20d1c8e38e2904920eac214842b087e39dc94f8e88849317443398205058e0cc43f987f90eb213b442a933521aa49ec798846d09be139436786df109213a43d682488fc300cc20445a587be176c026804119c63d2432f8e850b4a167474445a5878240942298d7d1cee03ec04d84670b4a204c24b473d9e5e53aa381c3df05fa00041788e3b00663a142ed82ff1afe0b1ca8691731952181c71485e30be639b43818ce30082399c2e88f2f100239fc39e83ab1c7a10ac21f8d7d1cee4a8c744473d87be38ec4008e7f00b635fc3398e5b0fe61fe43ac8855267a0f243508e7709be1c249558e888e0700cc0388a968067000417e803308520ef473384430e390ef62ed804d08020ef2019c2fd000200cc7e88e6680673dd47f982fd0066128e1f78a5a80670bf400082ff1afe17447ba85db05e21cf438e82c71fe635fc2e880b900661fd440a87f910aa1fcc3ac83a50662338c71d8e5b1912)) (q (ReplayFast.packedGroup 6 0xde17f8033009a3f8c01893a31cca0fc47ba8ff680674e8c0268075136a01d41638001016600c4019804d00b2014c01b83c3012d01d61638001003a02cc0188033009a0164029803700ea0bc42d0858080eb0b1c00080b3006200cc026805900a600dc03a802b021a08147348fd90732026c039881125ba01fc2338fd680ff01341638001016600c4019805900a600dc7ec810d00ea00ac1028e690732026c039881125ba19cc30b879d0c9221ac17f82fd07863dd489c8fdd0d4249ec88692c50dfa1b3439780550bd901d602682c70002007405980310066016402980370ce600ac086820505e201d403f816b025a3f7435088651eea3f5c1cb805704da1d5c7b1809b0b423f6203fc2fd05fe00040268033017201641638031005601d405990a108fe44e400e8053006e067c7ef810d040a3dd47eb839700ae03ec03f826d0ece3d8c3ab835b01363f6203ac001009a016416380b3003a00c40198053006e1bec0cf8fdf0332165201bc6730056043426b844f10e6191446a83b30fe61fe438087cf10aa25147dc927b006e0e5403a852b0132493a029c04d006600c40598001058e02e47f088371fc2135c1ca8c9b00b219cc015810d1d4e42cc46a83b307de1fcc0b3816129920a7c3e7874509423ee2019c03321c6375a019c033006202cc00e8001058e04e40b5812d026a014c1de80d8827304e41e080d882730fbc0ef4135a1c6374a029c3ef006f19cc015829f128e532438086fd0fe61ff43be8052806700741e080330c3200dc06cd0e31b9900de2e580b30ce600041028395106a235c3bb83df108e178c91c4033816619cc000803100560b1c198803309ae44341c4803680670004018802b0166043416380d902721ddc3e78fb9069601346e680331ec5036600e800105fe0bf426a84cf09860f0440f8fdd1b9a3d8c7ed90e117ea03642d885b30725048628b9062812f00c400e83df07e6320c7ee8f751fad00de2e5867300560434102839509ae3f1c3778835221a0ecc38086fd0eee1de43bd862f0f9e16b44348fb90d7a49ec99c86d90bce21bc3eb87e3233d00c600080b3021a00749d182f105fe0b1c19881211906065c0188d3d18f2016469784d7026a092c01b8cbf0ad203646998199086a0eca01bc4d7006e0e54339810d089e191443988d507661c0437e87f30ff207b40cd87cf10aa25147dc927b029e487435d87e70fd61f943ed81d7109e0c6404b8613045504d69d1801d0242320c0188d2f032e0bfc69e8001006e0b1c05986731186135c1ca805918f2043410283311a1e186409a90b311aa0ecc3f987f903da1f3c4238855128a3ee4350814f06aa0d4c38081d304da06aa0e9c6bd0f1a1e243ed88490bce0c6209ac19700624e8c00e812119062a1a018d3a305fe000400e80b30242065c018835d19060b1c339870703a6135c79888690ff611048594031832e00740908c83000202cc08693a305e20bfc17e82c7026a081c2e58707069a1bbc87180311a8d0d360cc80d9198d081e6a58d611a8217348304135832e4e8c17f813521c6081a09ac197003a048464180b32746000417f82fd058e19cc2e58707069a219435084cf09ae33746a28385026a00cc8708bf528b216c41c9d1f120f50d360cb801d0242320c05993a300021f3c7dc834b00660e1438383770ddd065e00e8121190602cc9d1800105fe358c69d8d49032e345c1c986ef106a1c243bb87791abe1f3c40c87f91f7242cc1a58033086e4bbc1ad853506b2355a0cbc2ff2746358c000801d0242320c6a484d7016619cc69d82c7069a3ee43e987cf0ef6219441a83831e610486059801d2746000417f83df0242358c69d81971a2e0d347dc87d30ff6251c1e08d48832f4e8c0908d3b07be007400082f105fe0bf41c983c1032d0e4e0cc819d01b23322090c01d07820bfc9d181211a7a02cc33983df003a000417882c71a5e10ac01b88c30562066469c86fb0b2904861ef80b3003a4e8c00082c7024219cc38382b121c60f041c2c27519810ac601b84d7053d04d606c81d28243048400080b3003a4e8c17882ff040e04d495d82b1033203641aec26b1a31036602280d88563352c2e6804507be04341638c3f09a613346b08d5d088236c43f987cf056219ac135899d1a3226b401f828b03b6218a103c275199504d605993a305fe0d2c1a680331a31048617f93a305e211bc1ef800105fa0b1c0268cdd026a1c1c0904135800202cc08693a305fe0b1c6a585cd187e06748718cca8243172c35088690ff6251c6a192e321c63302059d3a305e202cc68d90e307c502ce00e82f101660f7c64183ef07e60fa47cd8f751f3102ce00e83c10166081c1788f8921c60482059c00105e20bfc6df82070b96176c00e93a3058e0cc4059813506ba3dd42f98f911f8e0664303860b1352445c2ca8f9286bb324426b802b0b960ec43f98759074a3e2c02b90d5078a4a1478d86490b4e17a4a64829f0e021bf48be93390a1a102209ac00105e20bfc6df84d70056081c2e583b10fe602cc3ac82c70e0e0a7c2d38135250a09d48718db8826b0b1c00082f105fe36fc103870709ae00ac2e583b10ff221542ed85f306b902ce17882ff1b7e000426b802b040e172c1d887f910aa176c16380b30be604d4383835d8c0e197c1ee413581663dd41788001040e0b1c7c8816b15d2) (ReplayFast.packedGroup 6 0x396c0cd8cd5033e01849768e2f04da4d146b7419f833633549d18e21035239442f5805b033e38340d587f30eb20f2426f933d1ca6074c0cd8ff319a9074e72b88df1caa12ac72d82670c6238ba0d5c039221e396a0d4c19b19aa02047d6419f833633540cec3df15c5066e1f7819b1c1a396c0ce8fb5064106760cd8e0d1c42001c0ce82411c7d067671080550336383472d90e31ade03ec81c419b9cb606740cf819a833b06740388078833f067c0ce8e5707e2083c03880811cb60a8c1458289051a0e341c78e21211609cc6b781a9058e4ae481680a10c72148c5d941a9841e0e9400782c1035244e4430902c8353175c8d4867719523eea0cfc19d1cae0fc410780711cb6199c33480790882099c71781a91c42422c7bf92b91ade0b1c0cf90ff2a2d067e0548743053a3e9a0cec20f00e2396c1f7819d0cce19a40cf8243211638fc0cd81a9a5da0a2400982351f81067e334866714ba396c95c8273058e099c6b78e2f0152430c6bf8859135242fc4ca419d9cb629740ce82671c5e173404082a3210a09f471083e51ca20fec306419d841e01c40408e5b21160a8c144819a832f13446bf41358bb217cc1fb86088103396c0168429089211046b792971c9d00b607c81351d8e33541ef819d1c1a00b47278f511c4206a40cf402d833e04d47638cd5033a383401683df01f210041fb8e571ca2015c0d58e21211617ac04087670eb20fac99e8196835706740cf8e0d03530a8472d85970335067e72d819d1c1a09cc6b7419d826a3b1c66a83df01f2396c88e8e4f21c635bc1368e2f1f6a388402a819f2071065e23288a91ca504d672d8135032e04046b782731c1a17849ac4197826a0a842ec88e50bb20a8488e86890c12422c2f98952826b396c72785cd032e3b1c66a82a101f206746b791f504da38bc09a8e211e16015470693bb033f09040038e3e833b396c7638cd5054203e48718e0d1ea2388447285b10fe2066e1338e2e832f393c1f78ec719a906160c281971dbe09cc7fe419784de09d478741859b2a380c1388dd880a7014c7c082691c05059e328808d1361012e025804308c5058605e8b0682b33b1c88380cd113603ac15083cd15821dfca55873f0a16543496b41479d8e529209cc77308264be209ac5f5051243dc0fe82a28267313ca7c40d980020862061c2951f8102ce0c88a65026229ea050c5cf03c9026635d86d4812f13bc1eb409583c6062c480407f900a4a1203ec5f502b101ee763916c80eb01d413882631c6501d670d826b1c0d01662e294cc809b383c7118ff3047e335a01bc001043d00ce458847480630e343da402b800243f200eca3300f601f44e940078296000600e83c100fe0164026803700660004018802b01660434102801d05e20bf416390e30e2e379403a85a11f6a404479d8399013601549628007099e202480f8f75267a401a03fc01d07be320c02c804d00624e8c45283e91eea401a03acf6f04d2438c7554059806600dc1638001016600c401583ef09ae1744968404d8bb602cc01b86730066081400082c70b961c1c03a865f00fe219443487fb009a01641ca82b121660f7c31581a880b302cc0198001006e01fc43287cf1f720d3c4a282c70bb601d432f826b0062172c3838419005601643398205003a0cc404a86070bc6139204ac65f0e96181c2f980990c820e6c04b407f858e00040598033006e176c03a865f04d600c42e58707083200ac02c8673021a007419890b90d421a6c26b874b078218343038ca907be178c2f98097012a198403f40958b960d3c30a871a80ff025c2e58673040a02649b387d10b5a185c03f8057040a02649b387d3100e1d841e39285012a119435c8423193a4ce204cc3890d764ce204bc397073201fe04b8f6c80eb00cc13582c7000202cc01b85cb00661c1c026807509ae030c3774075806601fc13a8074812f40147ff835b200101d616382fd05fe00040598033006e00c42e587070832438c04c8f750056016408683311bc631fc6ed809700ae06640a38af100ea377430b80d90266059c0b080a110a237c431e40a1872e19cc08682050f9e1d5c80e884709da251405087950bd24ff206cc5cb0ce608143bb87cf09da25141d58d9c813309d46f04097a1c600cc01b80b3000200c400e82ff0e0e172c01582c7012e030c0a340978e0e02641ad80971be22cc40968ad4813309d45c140979e665174524858e80ff00cc87182751b5101d600e82fd030a1532039c2a11515016638385cb09aa06840a3403780660bfc02c90e31c0600dc1348f80806f016417f801d006e0ef481383951eea40cc9d18f39000200cc8718e03033a00c401580b3021a081417882c70b4241141d3809b1f6a01cc7a5880926790166871807505e200742d082ff00b101d602680370a1a00cc000803100560bfc87180751f6a169413a8df31b420fbc88787f329da0ab203ac2ff21c60166019805384d609d46d9403780a600dc019801d05fe0f0487185a480a700dc00e82ff0782409a01bc001006202cc08682ff05fa0b1c1d2803720a63cbc0b583f1075a438c989403780620fbc2e68031000202cc08682c7006e05ac2669164806f0bfc01990e304ea37fa019c2ff00663ff40268fe3003a4e8c00082f105fa0b1c01b90e31bb2113c0298f751fd209b43478f6b0b423fb2029d1390751))) (q (q (ReplayFast.packedGroup 6 0x65437b95991afe17442bf85990fe61d641e4863106ae137c93782f903fa47f22c0d3a30ad3392c2a7c2731c150af60fd82bc8a9717cc3a045478a8e0b8c54c454799da400c666448189020fbc4b7454587f618120d1c1a3024514fe03c840102ed1476334833126d914560a8940e8a2306d406580c50d6512f61e680f50cb630a2238c75121d10a0e0bf824d05050d6e14e8ab0828744043cb412394d62cbc0918b2b06b60a844f4814316010d6e0918b2b165e11c4596835b165e048c59586b91a7e21d4415874b14d6499c0fa8817214a12f459444718a222ca21adc515165d048e0918b2306b627a4150849116590d6e28e812388e21d5409189e9165e2c04535807706b619441e693df13622c342958b1b0d9230c43a1854b1eb514ae1a286bb2642053c11293ec88e32cb4091849513d1048e15081230e6a2b04224412396020a8422493df161a03ac8f083cd165e29ac29481f51d8e048c831855d01d647841e68ac11d8e07f488391d10a3602ac204951d09e611c2091c0eb05422cb4597883911262c6c0ae8c3103fa441c0f4851b032a048a28ec493164514565358345160112a69d1807882ab12a48818a93002a0554a78832e89db37b42a385491341139e02e805f184902ce57d80b289cb06dc4a044c9801e193487c44bb999232d41388cbe895f385c26b8f08882f003c20b44a18b821a0a1acc53506b1120680483e91a9511fe4998c8b12620d94278854e88df220c49a446da11e1202230c5d12a050f761ee89230036106408e444f815246fa226d4971159112659a9088886f175c9ca426380ea098c2608f76886b206c74d44219302481220cc28b04b10f962eb83e487e3143468343eb802a1eca1f2d395120d0f8e07f888a87bb0a34a3243d7a4aa24921e3c11912bd0f1665c84c90a2a065c74143c1946e122474f43bd858221821d8c5d70cee17221d6c4f10e850eae2a28b3a8557556495e800f258e175c920950b045903960728345134503961558ad280fb3b1c072807d294a47d4182832d9f3e1532072c07d03f20a84198829b00f2041488394a523ea03941f3832d254232a439981750b7a108c6f886be80fb003c0fc833101fe032c062807900fa0eac3c093f118be0094aca806e8757438c03e90930662033c15094fb02a60a6c54787311952316c6848379242a18ec31b8c1480fb0cc406280cb019e03fc0fc82a120ee17d44cb8189114201f4875830e80fb0a84198815305361ccca86920b00f90e9e48a920a87134f1477642bd8312070a0d9c37d014500860408a11004207cc54a402180422a520a6c3fb0802067c2038176804300845e68bd3010228443a6889116a100860408a11004220f43c1814d00ee2d42010cbd303660af42948081142200842429063091a2f242ae8bc70ca20f342398413179e158c5ea831f90fa442a0a6c2bd0eaa0c7c0d98bd3010228442948aed264212140a68bbf1792548c3648651079a560c4d88933024a067c197431f952a2f4c1a28b50857b020415141b3978602042498a1082b3081c594408182b2052c0ac829b17722d441088bd3054206441a180811e7e3b3c3498bd5120e2c440a2812b1c15020676382a103fa06cc6548081020a456ca5f4081853605645dc8bd316a2084476381b305423cfc76f869317aa32a4a86834903fa064407f8c5b1f920204430812b063e40d415e88cb162106ce0ac834905362ee41be837106fe2c445e08bd5036606248ea839d063a26021b9c373203505661c481910a520a6c5a8834505422f440fe8021090612445e48bc301d63b1c0828f61074e0eac31f885b09162f340ac8bc6875703ac1508bd10e9611e456083c30ace2f321d3c2a105362f4431b8bd502f253ecaba800107370fec417438985362f4a109c21307ee4d541c4855d0b16114c3898715001e353415089b1073621343a186b512d20e9c1d5851f0a4229d21d5c68b054226c44b483a7111a148439543a99b3636021d3c33118aa205c0c843898bb2084c1fb935507110e6e33383928713117c9ca838887273cfc3a890c2871318c46c14213a6aa1764aac860b0c1a084c32785f1045a245c6c1913308bd0aa61c482a929fe35fa1c4c2a91cea35fc25d8e7a870b078c21093750b8245021aed22d229611cc524919486b727a42428b2686ab06c485181b711710d4e32185650aea15ec634434fa33200041c8419789a6065a1a6d13d0643515448f4319a6e61182186c97724450b560b480a285a70b4c16a8d7e86131ce45fe42ff97c60a8432c42fd83da4ffa178c2f30232257c1c682fd071e0bc217ec31d1e0624ec8ad828b018619a465442f1a0ca26ec333950c855b051414fc37d052b04ac051426f8d4a1a9c2e4422b833205141038be70d5a35fa103c199040e2b2c8e08a9a840f04ac0968be083cb147461141df993220b20ebc4cb099a35fa0e9c30d00020c220d5d1dd156241320cfc65123ba1f02051c19b1c9e17640cf93430336393c0cf84011cae06ac0cd8e4f03a6028c72d8e53085e101466a8ded07ee39442338081171e28fc03b8ac883a7066c727819f0353176482b40a38336393c0cf80470102028c22a95648147066c727819f008e396c0408e53085e06a41ef840107ee395c05193b7035711642ce8e588353066c7279545033f35bc72d811104e63832088c1110337) (ReplayFast.packedGroup 6 0xa7488895ad1d62177c7be43dd8ae615c42af8bb7172a2ec461383c7890a2e7a1c9cba7151a3a045db84951766124c2468b8b172a162c18f41cf907a20ec3c1878b02e6073c0d342458aea2e9a0cdc2a1158e2e2a088c0eb1d8e0f348f091df08124744a52401d803a2b441c98111024607f401f8ad5003a2b4431b88db09ba0a6c0758a911d8e04147b0816d0d1a2ae20b6c0c5019603ac0fe9309122a56e428d878102d904460fe803f15aa007456886370e8e15ec0f8838309ba0a6c0758a911d8e04143238bef01723d8455c87dd26122b3a01fca8315a600fc00e8ad10e96134c1988753068e2ab435d811105362a443238893044a1eb442b886f048a199436982670d164a4c36e8718822f1d4c6c54111803a462201fca9b150608440cd803f040e193c088812306fa361c05e811713a5081e925871e822300740e38117231100fe0cd86410ea62a6c269838d007e0df41b8812315721bb48ea91a7078e1d0a01fc4d3071a066c01f86410ea60f74925919920ea044438c800b0c92174c1038b89159610f426b8ff087bb2a6c269838d03361d4c29b86590dda360c32483dd1be919663a987190a6f007445e44d3803a2b44a7d8393892a274a0cdc753003a066c45e819b043219043a98a9b1506084479990c7157224941b88ea3049a2a4414d92c112ae248c430419b843200fc3208753153648b40ea839315722494021837100b23df40cd84d315950e4e321838d043219043a98a9b1506084491681d514922ae44928acf116a0dc47518f7d1daa093429b8a911dae0a6c93e80d7285a035201fc6410ea62a6c1c98643008e0e3401f90790e3d00fe023821f20f200fc0f382c1077a06f475e4393843e19043a98a9b1b060e4c86386490036248c95288608c9f071c74581228c931d4c86392430e3119063a9864128b9190e3a9936d29f6035a320c73b1a9a00763208a9b1506084432188db003a0dc41be8ab90c92048a00ec14b0cce0a8400e8cef15c64ef47f9887d21823b6435f8919159a43fc351401d8eaa0a8400e90c31351190e3208a9b0eaa2b54541837f0422199c0a586ab2b362b4a320cacb15a62ad415089d30e9a19043218331068e2ab435d8493157e4cb43a681f70b3e157418f464d9eaa192685f864587ca4752321c6410e9a2ad43aa82a113a64db41c8812303ba0a742ba80bd22e220ec3c59403090a2ae4564957715621eda320c2a113a607dc3aa8ad50ae619049b6812301ae16546ea464186620d1c9e38aac8c7f15641dc463d9b0a28d231dc2ff2aea28e231cce7d148d18be054947e897712ec4c1827325f518b600d80a9129918ae8618f32899b085c266819c85cf0b9c1728e1a8c2b147c51846138c024392127c24f042d18264e18f2f1cce133c81346058cce0ec22abd38f064a155a263c4c7185d0a0e87987e3050517ee7639106840f048c0a2820702210c8619084ac8bdb292c73145e9947226c432c45e59d8e4dba2f0c0d1009d17462dd85b321de364a276c2351bda13b422b91948b9f4f442fc8478863f003c18f45cda02e021a2e4d17b1b0517168f584750cf619f40934569882a47aa26ac2ef0e0a13545fb44e789ce0222033d2830b7615a49408067184916b627783fb2502005495e913c8b4b100429940178012005c00a946d12a9168610790930486168469d820f134e09cc2cb8cbe8b43090c69d820f21260cc415089a704e64bb465f899f264d0dee4f28a29142e508c1bd45998e9e167c8e586648b031ab4a118d7e8aff176c8b9456987f630b22acc0411c39155601c8dfc8aa750640a280a2826b0a8409a454f941e28321dec2c7077a2612244cd5308ce353a221cba116f2377c5a742e985d20bac6bf440589121fda08ec4432a8a10042ec90b1252a033c063842920ae0a8420283f707be011c8718fab020603fc007830f03a63de42a79035023a0204654950d0ab209f462d913d18ca154c1a98f428a073c8c7e98ecb299e34a2221c4430bb24a5482b800f2a8a10041fb804718061554a3f80a9168a140c99f88b303a5155606486db12ea170490494970462074a221d0e30bb24a547bc90b108865514202840107ee011c2aa8c650afe50b42b4457f98ca01e417981b10afe0a744d6882e8aff31945288b431cba47f434890508ad301e487181d3132620bc179800f061601bc44194208aab438c2ec92951ef242c482b800f2a8a10141fb80470aaa154c1a980931ef9155696585688aa7154c2aa903f0bea2aba2accca90db5154e2ac8553064a15a625581d28a9f074c1548125292e1a1c25591e518060b12221d54507ee17640d483ef8cae26c430343c9a3ba311a1abc0dd02a50926051870704910be61b69518833b067472082f91ada010478f807885f3392c2a7819d223a39020cece4b0882067466983ef0b9a210c3f9875905f2197c1ab8e0b20ee438c2ed84a9001235b42a5826d1c8638b49768e1f21aa137c297419d85f2110432f8ec7033a4e8c1518e0b27421fcc3ac9081079235b401d80631c8647742218e45267a119c70f8ca5051238b2221c65f015646fc483863714a10f269d1854e85f30be46b68e4b21c6382c1abc2711c7d0be617c8e2d04da392a17cc5690b02334c07d83ef08860e942ed8fb500f2086c83b8e1f02ee002402a854b1c8606ac2f5861d1c8a189c899932922b6)) (q (ReplayFast.packedGroup 6 0x10ce00d800b03fa3b1c4aa43d793ba27844e78ddf1391094688e81771bd241da10fc21f21fa23b40bb41c58aba10a42378ba9120e1d4c0fd922d04a20f5c01981c5030e465421d91bb0e3d0f5e2ae846f1752241c128922d0ea610a40e388b50e3e452c21985df07ae42a43074433a45a1c7c8a58feb0bbe0f5c219434386860062128c1fb0316094401981c288df10a48094355882609da106d4fb03fa17ec06e41db8af602f43ef41b78d5a36fa0cdc00f08dd046e3a9867e81c30bcc08c895f041900ce2798043001e06f40db80e10236066c06280c90156248452284fd006628d20cdc04301c249f4180811b09e6076c00781b1036e0d54405847f0c190386279860d01c2066c0db81b110520d1c18084f30086076c007847f06aa22e405280c9015615c48f08a34833706dc0d888290602076c00780c51b1e0d5423f40e1836e010c496850b01fe076c1a483f1036e010c49690e311a613cc9a7800f037a06c4070922d03363452285c349036e06c4021892d11a64d3c00781bd22d2345414783e681c31ab46688bf101c203d44d68eee89e7076c02184f31fca0c0455b84f30542438c021934f03b6003c0de81b1036e0a744d6891309ee11fc1aa83cd0156248427e8cff0c5a04741cf44f7958620ba279c1b121c6010c9a781db053a26b425ccc65105d11fe08e840883b7076c29740e19cba038450e41db801e010c23f877f015613dc25c9087037a03240ed829d146912e602181bd08fe076c9a7800f0efe02a4adc84f3015633fc06490a902ae4d24180815b22da079c83e8ab7071e2aac15195770c5a4c3425c8ca7047e10d223fc5330362260400781b703d2010c285811b01da06f4151838f0c02199c301847e8a17010c0d88981269e23cc0db892103d241f400781bd0a2e142c2998739245a1b141b585570f3210643158301027a22c440582c707be10a4200862d0972329c320c43500b208fc95c462d8322269c7be88cf00ee22fa315c51721fe142a28bc3fb0a65048628b925722ea048230fc9790ad50b6e16982db014509ae70d8e0704d6028a2f2c5db000e4474811451581a203b214bcfb1052d144e2898514882f194420b40c3815a030a04ac1d901290c263988308879f056c47f418f83c2063a1e3c731079d0e8e0f083c683b7076c1d1439383c60e4a130c61f04c1174e0809120850f16bc14343d38d820f4a2a2c00b0c591066056841889cb17cc2a244a9800e12a2122c1e304890f4600a83d0865f442418081450d5a14bc87f83e506920574197875321d249e4618956f0ed21e642728d828b7748540c4868506cd15c66cf892c8a6f07ec4d942af84020aba28dc00f17b108361068b1e89c70c944f644d38b0e39c221ec0091ead0b7624682dc880b563c61a43dd89ae293a1e7c73b087908b62eb822c878f061c6d743a383ce27ba1c9c1d91e210ae600782b8850f16ec1e742838ffe2d02122c1d91499066e14782a282e7231420283a282cb2b640e9402584c63fba00cc173176e0094584819b17660a8450480bd0706308414e8b5501be00645bf940305061e2200cc24502ca0062122c19b17660a845048493171612345ca8173176e009458480bd090a2e7c1c1874903ba41ac8928a8d17620f34a09925c8033066c5d982a1141212145cf848d172a124c5c5829d0ca2006455882450f56557c0f18ef68033066c5d98173176e009458482a1141202f42428b9f0eaa12345ca849317160a745aa865107061d246108929192e2ec40c0936b24ba00643c48831050e4fd437887bb09c62eb20b2c19b17660a845048485173e1d542468b9509262e2c14e865112521a040b28245050f194430986f51aed0916558890b035505960cd8bb3054228242428b9f0ca21d54340849317160a74494955f02ca3d8462d8ab1018616c41c88def1d990596012819b17660a840b98bb71612282405e8485173e1944aaf92f3237e0a745aa83830e9230849848bb10302497400c89a702ca2a320cdc173176e009458483830e9230840f88637091647642488483172a07f45c58b9f11360a6c76380eb220e3d845aa80b9019a377c3ee8b7f17621dcc2098c9701e621e20b9c025161209140b98bb323b2066c0b98fe71766009458481f1050e21142cf84830a1a2e14a8b8111173d0a1e54687930ea607f40a980dd05363b1c07591071ec202e489b817b247e2e9a0cdc1731fce009458481f116fe05fc5d3857506ee2a34464812d230d05ce1508a0902e60a8450483c7054228240cd84931715066e14e8b550ea219441508a09004a2c2405e892910fa180c3a1828717620c7c7468b7f217e18ac352822d022610546f79048804b066c8ec8bb3004a267a0cdc2a11766120c2458b9f0bca2e52012c2a1141200940b9c48d172900960b9819b072600942ae83dc804b0a840128a0887bb062414e82bd244a0bc42b54393831224a490a92230de2184a0b9c29d16aa0a845048ba716fe09341c9883921e61f8ca5d83dd173e134c3e28bb706f2481c7b3858717610096269829d0a361d545db8ba706622a344648393033620f43c18025010e508c1bf812f1afe3fec8cc8fcf030900960fb89290b7a2dcc0a7817302520af449c81d301a2032422b82b7090a00940798b9e8a372edc5d3868b0d5a2a3417a830118022dfc0c4856b1271134e3a8858b24aa) (q (ReplayFast.packedGroup 6 0x51ac63d883b1832219c089871117e501960328331167a038c05f94fb18da32bc2c183830b2a3fe2032cb3d01c602fc2bc81110a1a07f46c78081022e3064032824b027203ac2fd8e152612163c7be80d91ee504e6071813280cb020407180bf167a04442868117183215e45728139035a2fcc0898c0d026607f413e80eb0bf601940398f61044a4c242c78f148273020407180bf022e30640fe827d0f121e3c87987bf244e09ec6298c6d01d617ec37681d51ec22f6a08bc24d2646501c0bf83770e461ee2088c0e31b1e045c63181110265045e6358ae5167a038c05f857903da1d3421d812118da1a2c08b40e39b1e04e411d80e318ce04e40fe84f3167a15945728c6b2792572c41c90f3029e318c0e08c53158217ec13b817908ae0dc20e0c07302720204a5d9227239240a460c824b044630348bf90c7086e4fc20a7d5cb107a21c411041399b1e31b409c8bf315ca07d476380e318ce158c63593c920c620e4418814f028f033c0a391f50659053e6338c6d0e922cf42c8838324ba47cc05c921082732b941bf8d8f01c6319c2b185c318d5038e1898ae50102003c0fe8c7100e6038c2c38585167a31b432988390fc6487c60c813918a6053c5f9833f064d04e60ca889b1d8e1dcc20980eb26fa2d6c9c980f3201e057a071c1fd00e62b940fa831318e2226c6318151010209f4763800f208e41c460c80e318a604e420980eb220e047c0798f4081c702041c58ae501c652ec3e5890d167a033c03e81c0862701cc1aa8c53067a161c2c28b3d18da0dcc0a7cae501021fa460c81132b263034152814f067240a4112831286e731b459e8ae517e605140b6433d801e0cf459e829518a60d5c636808104fa106c3f48c1886e32cf45728bf318d61d3434c837318da075460c43578dd6444219ec1f92082033c45b92091136079c073846309fa428c44c83b507ea3bfa14ac3cd08260fe207ec0df01f908ce0198144843f124457f417382e60a842a841c58df616020d9c6690c0905b61c0829482b30314065877f067902fe05a83c1016a307c1508491188102d60ac8b91016a0b1c10880bf02da06cc8cb88f900564ef4327854d1b0624e49748d59249a19220d9c159016a2e4405f8211003a290403b81b319de260c4d3837f06e202a46228c130c8a19220d9c16d016a2e4405f81fb033200740ac8a4100ee0b1c1ef8219223a086c83e85df15b624e42d98b8918260e9c1b8842b014505b605a8b91067e084400e8159148201dc1639147053a2ad410f82171fe633b20acc2a1026602d45c880bf042207f4040829b058e263c07585fb04323d840b6909d182502fe163812302b205140d940b597c200745c881c50ea602d4150829d148200841198c07068e044c2de86431826048c05f8c4306ee0d146e0423380ee14ac62140b598822e443a78179016a310a0e2c1c5188232bc1198495148108ce62080810c8e00740fa8b9118862ad41a2836f10b6120c2cc8c07187a30cc88b815d067907165c8829d00420a84520801d00ee1d546228be118862ad42958c07022616f460981c5024502d6620914702661244aba8c1f003a0f0c1e683450ace30f2056c0ad016a11ea032c23300ca173a029c35700a63762134cf5304d236f21fec87d1d5e1c621cec5d7180a45ca131c27104c50e6e14e9082872326448df437d8a8624621abc0530ad90406080844e841b2d146248daa83df3b1c51c83ff0c79076e6c1911d08b9058612c8d82825f07ec15e8033226901ce5458073025e2d8c5d2857306fe170c00c412f80e62a2c5d2812f00321a44600811316f904be00c8b7100e62a2c2348ba480e72a2c5d28bb5025e2c1c0968073140e07cc9eb857503b607640f7801910fe20f441d87830f160bf45b8940916fa05fc0b0923e83df2ed40978b0703de2a2a0edcbb50ea60e440ed801883df0df45b141db86622ed40978b07174a15d49eb8a8b025a01cc50381f310fe05840e7412f974a01cc3a990e9175e157c5038a8b03e627ec8a282a323ba04bc1e18bab093625fc00c41c583de194c87881da825f4f7c8a24073838a2c1c0978bb500e61d2400c829b0d3214a41138b5316c620f441c88710fc6487c5be811327ee2dc20e2c12f176a01cc106815300320a6c0fa852906ae07141cd8b7d0dc60de48958ba487371ccc49c922520ba0bdc2c389690a5e14cca4b8fc5028e26220e2c20d00e6006429481f50536054c39a8731025e2ed45c991f7038a31ec5be921515620ca40d74357841a0a6c5a98073003214a40fa81530e6204bc5da80cf018a032c07f8b9323ee0714a358c7b10722df487993b304960ff49138b9c841b3b1c05b812f176a003c14d838f06ae2d4c7af839d01d647dc7b0816d0d1a2df2097c07307362d8c5d2812f041a2c1c1bec37d0aa508363a989070536083405b80d906ae03fc7b0807580ea028a1cdc17929f60a6c10680dd1b1e000407f957515823d849ec839a850b0ce41424405a5d210142c6462d8bae3b94237462b8066256a307c493092227722b8c96926e620ba2abd15300f1024645d82731d89021601e8089010a0242285cccd09ae33f227ec3b707a630721d6d0d3075913ce763858b212d11be7c290ea88771464329883d10e21d24aa4437383ea167c878837283bf077c8a0433d9d8e4dbc13b83cd0e1e503217ec33d05f9) (ReplayFast.packedGroup 6 0x24c2279593004e476c0b280fd003105967968cf702ca05ec78384b31d6e385c5c0810d0706238a0bdc271047e356a0b2ce9704e23d120b1c82f250e25a20b0c5c1035a1aa206ac02500de008406a40fd8dae45d44b0408f8bae181c7c2838f1a9a32a401080250dda15c2010c0210d5a4b2404740218bae03f43578001004210a4037808f19520a847aa829d01ae360c1ad82591be2002c8b140fd8cf61a940b040df81be2782010c02102ca32a404740df8a52298a010c66901a6180400781b3030e059417a81b5068e412433380250bae0c241b581d903c607840bd82b90542564c1808001156a01bc198912302da14140ea83f70aba149c05c8021032212cc18182712b8a028a010c8c904061484010838b14a6037c07e87710eda1dbc3d887630f16058c0d38b1d048d06d600783bf0365068e1a3839a830f061c2e085b902ca000455a80d3001e00942eb8ca9053a05b406d831f0346330c94382131f89068e2e085b922ae068a0d0c5c1082a37ba0c3c165011f003c2eb816d18ca09bc352808f0be617bc5248a7c82cb490433d816187e20d22093c0d70975035606b896881a7175c3058f850bae182c0129263000217bc2f88ac32ab215c448b860c80df01bc03fc5d71e7e1da4357924d0b8e06ca037c06f055601bcaac8301000200940fd82bd209e13da037c30100de071c316806f060200042a68939030e0a740b0406f80de0c0401285d700fe07bc303842d008e17741d1942080ff1804150806f001e00942eb81b30cd2199c2e081a110fa06b4238886d252e23e422881b50376102403f90fb0c9608344c8828b126901fe1e685bd0bed01be180812700de01fc007816d0192162c916914b08b60afc06a406f801e0c0417a80250bae0fdc1db80411ebe059422c9057019250b44c9816d0d4a48b4a0f940b2a6a034c00a806f0b7e036c1ce416d8bae3e1496481b30c0d059618081279f663e1496490eb001e06ca03fc00f0602175c093807f07ee0edc2e2845308aa071a093c3011d8e0ffc8ee82a307fe488489290cd171101fe00785d709a6009418082f50002178420483cd085a19442eb86690cee077ca9a8126809b28744f58a5102da2752012c07f004a175c2d281650a660fec026929d03562e8c0f9845b0b1616145b791da83e716940b28533004a01fc00785d7009a4a741fd81ab174602a433d862722ae184c2f880ee809b14cc1fd85a502ca0094026862d08b6118c0e0c1ab131901362998601001e01342e081b2809b14cc300865f07f60f7c2d281651fe601fc00780250a1a175c30991570c2215a4293845b21c6157492086a90df621b42c586b501260c2c8ac80270a7e0cc4a89829d03822e0475c801918aa01340f984851cf107ce56e812d166d070675c801918aa07042428add1796302c1428b368383284c4ef89f1025a38a20b2c53307f601fc01285d7038218b4875846f0be2116c23180ab02c9070629981c10cce19a4544800f0c0206cc37481f3216e14ba0f9cff302ee0a7483441c18cce19a4544800f0c0206cc43686e90c5200942ef922d0347115c6c1419f93aa0d148fe4165801e03bc43e891881df511c65482a323ba0356524842680ff0a8427280250bae363c200862d21d6511c654846308b617c4aba80c7084e29247c2403f888e068a012c53307f6003c0778165033e00942ca858f0e261c542a082b312360ec413786511e7d0096077802525923e1400781b30c5900961fd80d5001e03bc2eb819f070a059401f840708020f7c389871526f20f940fd8907000e0a5c316832f0ca20ff40df8677058e14bc960888909be01d44d38059086a11040128ebb1e023bc40868675098217ac03f4025847e2f5c2608024833f0fec0b2800f0bae47ac33d95850a5d059607781650c5a03bc2eb8405007e03542008df101ae1c4c38a891b001e06d41f28667036618a414e89ac82cb0fec0cf816521f637e42e4419f81de18b406a840707f6035c2e485df053a09420b2c0ef0c5a1804007858902c903be077846f0c02067c077c31f01de0356150803f07f610042eb9447195218b4aba8bc521da392414d8feb21c610e462d8d20807f070406a94fb007e070418f80ef8ea6003c1fd90eb146a0a1c077835c807f070406a84070c5a053415088fb261a0a7401f864304a20d1435141c188de0686300819f801e059696481b281ab035423780d521d617c4316950d1952175ca239173001e177c197840707f60f7c0b29575035e29240ea829b083e096c7be8d83134e10d411f8f4f04d6068409180cb07461ca206ac00f0bbe0cbc20383fb08020f7c33386690c020ec433b924d03822a2443686b50aba0b1c150864d01aa23ec1988817007d035637d80bf0c22199c150865f08f211cc0cf841d079207740f3858f17124b0406a8889004e01644d38b810c82303a0e0c6670c02003c33483b10bae40340d6d22d10d903f60f980fc82cb28d42398a49083d053e67682711a4504e6a798ea8822f0d1c0b2411185420ee44ae40e389ae128a032c06514aa2d0c2498c2b15ca31ac151806514aa4f7c8ee807318c60f0c5de40818b0e0a52032cae5010201cc63593c900ca0dbc606406580ca3b1c07180bf010209f400781110ea616f48748c670ac211f462980eb2b0e14447b082191ef9044657281f501c602fc6368caf0aee))))) (q (q (q (ReplayFast.packedGroup 6 0x1c146c789f28053009476f8edd0b9646f405185d908020104677802901723b5402a83990136185c76b860b035a323c2f18e911d2a080498b40559dba3b5430b8d8700aa4b7423280970861015602a8d871daa026c014880d101e1d6c102810d1d6612ac26f84ef1da61004aa1800904b23a441f490d484b33b746c392ed04da3a8a02ac05500ae3a442be8ed2840b3b541cc875d040208142d48e911d6615f42558ed309be261c1e5424d9f9e028a125c31b153d08ee144823502dd017621482a100ba4ec4a974237848a074a116c03316cd088622e80be807b00f4273418f8aea0192058c18f016207a20ebc60f1589065e5a191fd0a4627520bac96d14790586293817482ab0c44051408f871e0e34141406d8e6613c4645405b80c2016c715806d02aa023c84182891aa1023e1e28323180615bc48c808e82ab17d43cc84b1078a065c1c781d70646300c0b0829129de055400a854108ea0d320ebc38f0962420c8538291002a058487f8c8a832f17d4334866702c20c8c0b8406d871e17fc3cc823700da269425883c50e860e341e3406180b63fcc030416189620f1448f87430a8638c2071c4b1058e41640b040619d8e038c0eb90151e8e17d490088f7202e01840b0819681c744ec47b8161202a44ec0718061878a01842fa89a5238e4804284856f0cd23162071cec701c6389c2fa9201202e065e8ee8a1c81c73cf481080610bea269480b85cd0a122a8202dc22100b6092c11f8ff31a9209c4697405b844208fc111805b07be038c571822c81c73fcc71285ad01c6120202dc2210072065c11f82230476092c7f9860d1c4a54341fd805a8477199c334823b04971824123c271227108ee01c8197047e088c7f98e25123e16b402dc23b09ae338c6708cd90882443c2f5805b21561fcc23387590d96336a11dc0391a9e358c6b085eb00b6110488790ab0fe612243ac86ca845b075c4ac422194c205947f9822d04420f7c11d8ff30aaa092c88787f30eb216b4123424b9c36135c7874247848e092c26b94e91c21092e779933d1df5091e0cb824b1e1a091c779424b89ae386470882478a8217ac94284df094e16dc270423b84420f7c0b28ff3045a01546868a6104023bb46288eeb0b5a003c77085eb047632a4a86824709be4a1440488030faa203c12592a31112150456b8d89020e006c5708eb504da109c2838ea506960f22125cee32456185c2338633081a19cc29a94971d6908ee77085eb1dd60f7c10082230cce19a448f8613047613c4123c4ab25563ad477186730c6508ee7758919057e18949158e92844305947f9822d00aa3434530820104423bb46288eeb0b5a183477092bd07c20e5c2f5853109be13c494289191012201c2a187d5292e12b45708eb5020e141c339834b0f3618cc30c8ee322663a92110c1651fe608b453081970aaa08847878f0d0b5a0e2477992bd221e17ac3f98759267a4a143588efa844305947f98555045a01546868a610402135c70c8e1b0b5a1834708824b257a0f842f58125221e38243f986730eb218cc94286b11c25022e110817705423ca411d823d02ca101c045824b048e3142125c1970496091c786424b9c32091e3338669191624c4278837c82cb05942578ee6847708840bb823b080e38aa11dc2cf02ed08b62858cf0844b08f468542219e521834a86822d0442089412784071a490886794822d044a067426b8220845b4fc425590e72279089618783048443093c36384071a59084e0ce8ec71a4a135c4b2420d8d2244a20f9c57300c9077694581d283a31be40e941bb875612b20dac0271a1906ce1f282fb0d5906b62ec917c833f3b1c8cb416f815205ba0c3c31b07d64b820bdc2a304ba316c219416f999e3e9c0b6c38f0e8505960eb8e0f099e3bb204bc3f5012d058657081d712cd03f60a580efa746001c2bf85db21c64a2c83b81d3195254347928607001a17c407780fd0546054c8fa94a50e620be207ec2b505320b140ee8fcd16c903be2ed93a3000e01e483b800b0a964474654928b21c6097412f81ab053624e486391fd146a27ac528915107062d0c5fd8ff081cb0d4c7be40d59d3a1b1a069ceb11b0502861468da681273c8c7e980a11d9502260cf91448027004c0058088811f1024306405d93fa02aca974027804e328c0b680270042009403c81ef1d8e4ef42eb86070be617c430685591952511c651822d01de116a013c0250cd2199c0138093054200840478079277a034c28e91bf07fe19dc007861300ba189c2548463207623840b7900a81a70094254800f0cd2199c33b808f0c26009c01080790126017e02e862706a1017615093bd08b61174866805f00ba0e42049c093004e03546f886690cce19dc00785d7011e0094010807907fe47ac06980fd01ca1b0a07ec217054230e2069c0250126009c06a8df1011e008403c83ff1806034c07e8acd042d03f615093bd0d7e0a740e840d3804a12a404982a101a5035601284a9001e19a43338677011e184c31380931b05034e6499204812700940108079054223aa013c027011f0a8401080251f7901fe5718078804f1564010c007004e0a6c01382a119520084012806f905e316c4b440278042034c1ef800f00de0cc401285d70d1601fc16382f50602023c32f86010366184406a842902c2157414e81a3105e25a40b185dd16de) (ReplayFast.packedGroup 6 0x47ec2ca8caa80af0a8402b81af0126165c1a840939d8e34246c785591a4a110403c80250126084c05a40939b1e0f7c01f8ec700f2009407c8fcf0596140a02bc10301fe363c1ef803f1d8e10a484f80cd021a015c04e89091f9e0b1c18580931a510276086810301fe363c2ac8ec700f20094150950d013a064202bcec700f200946c785591a1a0fec1ef80f904fe1c8402b8894821b033476380ff213e040c03c802505423ab40ce811f021a04aca5a918a823f3b1c07f909f020601e475680250542261418787c31629046e15080fc8213042412082431c0904262928ccc807f00fc7638079004a157438f8137023e052c0a882a101fa050c084803f1d8e01e4012855d0e3e04dc08f814b02a20a84950811b08b50546150807309061e420a5cec70542425c03e81ae826f3b1c03c82a102a6183439a870c823f3b1c03c8025023e0a8407e86a2824b4dcc3108924807f00fc0928137054206bc06794fb160904de7638079026e052a00bcec723f61a74209801682970a842a880cf00e653ec10f41259b1e00fc87185590aba3b1c092845b0296546c4a58350829715742ac803f024a116c0678ec700f20fec07f8025023652acaba93710401046e1508ca9018e15747638079004a109c08d829b019e0a840a88195029605b40be83450af629b20becbcb182e16d462e416d98c20d1456f414b8542120c0a58c77068a2bd20a5c4830542052c2bd834514e50546007810321c63b1c4c083e7109600e46848705151d052e150857b09062d1a09bc3fb2aea1cd40a94125807e042408fc2a11952438c14d8c5b06a1042603e94fb222d00fe2ae8ec7021204942ac811f178a007409b81432682000c3d782d5007d050e76391f5294a0a840fe829b07ce1c9c6548bfe826f3b1c08491f5294a16c42ed81fd05360f9c5ff8726824b3b1c2ae8109024a176423181fd17d904967638079054223942a586890c76118c88e8dc882133b1c2ae8079054201cc24881090542047c0d681ae82130a842a8800f2a0a166c084411f8ab2118a087c2a1066a01ca086c12d1d5a0672085d05d26d9042615087a10a9630da077cec105de3f0a06acb0b15f2377c57e409d849e25248a6811f0375019e53c8ddf14fd00e601380391a5a089467e40399e4e035201ac035054212344e24035891629ca001c035000633bc01381dd029500d60018cef05ee009c0018cef21c600d46978d3d0146135c01c800319de32fc69d8d2f088234f485987f31032176c10e8007095200240339023013e09b468791551a7634bc69e844121661fcc40c800319de32fc1368d0f013a2e8c99483591a69027e00385db04360944077409d8952001c0a680fc80cf17cc1fd928107b6027469a40399a7634bc220800319de438c110403580064474677400398f208ec69780391a7611040338d23004234f40018d3909a2118438287f904ce215468788dd1a360bc405182ef10f60b0c2d5866d0cde112c33186610b3a4ce2001c20f000612ea002c68725a5000e2ae823b1a5e34ec22080671a46008469e85d500720e541078c790172097422b8d330c2e33a40548ccf049a08d442f8d010fe61ff43fd87cf210220643be87a504be028c1778035021a346c0018005076604dc0f6809f02a2127469a8125292e01b42a1816c800b0014087841120b634d2001cd2f072a175469e820f19d202a469182351a02110401c885f0fe6028c17787fd0f4a00d40868d1b0efa42043d38759017207fc63c8d3707da4cf46988109044e169c33586710cda19bc69a8125227a13ec0b7827d00060ecc09b81ed013f042c0be809f0285042e30b8411081e0604235814280070014001810b082208bc29e87d9062d089e220885f0ff221543fe877d0fe6420430b8395108e0ac434f86b70bce1c0437e8849109e20e44198227000a042c087853d0821089e1d98227026d04363e7810d128a19cc114930684bf008469e824d0baa0e5411982f1058e346c96688d1055e34d212ec23b1a5e34ec22080671a46008469e80bf049b135c126406784be168411d8d2f05ca234495c84cb09a212fc26b89b51a6e34e469a8067014508ee69d8cfb041e011c69d8ce9004e34f408e826b276e11647bc8d3904ba08ea135d2971a76009c08e8d3d08b23de40678d39120608ee26a80a2846b12ec11d8ce881630a2411a8347071a0e3c14985f901610976677825d237a34dc2ce8d3884bf009c69e425d839233ea12dc02701a5096601080d380aa431c14e8259000e034c6cc4259854226a42124091917602444664055853a015429980550337438caac8ac300dd015602a800f10fa36640cd8021040b174c03c419b801e21f40128d9880ab199c02a858b05424b043a890e9126201540de858b0542009c4d492970a6612c41e04157801a00545b781570335080653883450ca906b67638852826b31944b4409b854201cc2418442812f42f40a44055804e1c7a014cedd00523b640208cef07e6009c02a80291db2010467785d901360eecab980971a4e028c0b5813513a1026e02a80291db23b7c76d871f098d01561ef83f700aa3b6c0e480978bb201046778d871a4e025c22985c8812f3b4c76a8fb70e6e197c8b98e9080ab00a42ce8ed8805300a478f8d8680534a6c0128edf237a100405c804119de3b7401484531a4e3b6c0e38cb70e3e)) (q (ReplayFast.packedGroup 6 0x77e00781de806300540184285802a51fa141c00f09a509fe0078c1084f700541e040f7802a03da13bc00f12f509be00a8bfa84d700547644267802a17b212fc01513e9097600a8be884a30054509424f802a138a126c0151c99090e00a8a188483003c72f423d801e39ca11dc00f1cdd08d600a8a1a845f00544ea4229802a143a113c01516dd089600a8b56840700541014221801e326210fc0151315084e00a8450841300543d14201801e156a0ffc0150a9d07f600a88fa83f3005498641f3802a4c9a0eec01514a106ee00a90f4836b005451a41af802a28720d6c01513d5064e00a903a831f00545a1418b802a30e20bfc0151b8d05f60078f3682f7003c1b24179802a4bca0b6c01528bd05a600a8bdc82b300548a24153802a26aa0a8c01512f9052e00a9084828f005449a4011801e00420a1c00f032504de00a92c0826700549f2412b802a47f208fc0151225036e00780da8237003c3bf40d7802a035a08ac0150545043e00a89d6821b00544ee4109802a287a082c0151451040e00a8a1481ff005451040f9802a272a075c015140503a600a89f681cf00544f140dd802a27e206ac015139d033e00a89fe819b00544f040cb802a2802063c01514b1031600a88f0816f005451f409d802a289204dc015138d025e00a8a42811700544ec407d802a2732033c01513bd015e00a8a0a80a300545314049802a271201fc01514bd00be00a8a2c805b00545114023802a281200bc9db002b363c0168429002e008c76382a1002a47d4ac393af09ba04cc625907d022a148c2978968802b0a6c0078023071e0054297803e802b00bc00a403f805a10a400b80ff00fa008c06c803305360a846328973007e2f7c7b0882e807f008c00b838f01b2003c2de808b105d00b66c7801703f2008c763802d1136033c84f94a523ea03a401f88af20fa012408a931b0a5e319477b8420807f00fc00b402d802e07e40118ec7156a0a6c01680eb220e3d8406c800f080600be00b81f91d8e0564883402d9d8e0a6c00b81f90046003c01694a523ea04141968433071e2e24024834f26364312016c2a1001e0a6c55a802301b20e3c00a852f195201ba00ac017018a032c0fc82a107c61dfc02b8015123a0f542fe818b064230c200bc0230042025c01680d9019a005c6c7829b03fa0cc41508ca9005e115c22c806704464f448fd83e7210637b455180e71b4a0d1c18d95250a1a0e3c4308c29010e01440fa881720c61cb435c8839177652cc5f54067812e0a6c1508ca918b6008c06c8d8f00ce0d2404d852f0971026e66f83fb1b59019e0118097004200bc14d82a11952316ca8680971e3a03fc0fe80230f0a045a017c09705360a846548c5b0046036400b8f7c805b003c016801700460a6c04b82a101b23df4654817a805b16540118753005a0084451402d8b1e019a00bc0231b1e167404d809d01d60a6c04b8f61005e122c06c855d105e385400b812308b6104c1a9401781360274075809705363d8400b930906a5005e2ba857b0136027407580970046363c06c829b1ec216744178e15005e122c60d829b06ee1f1c01180971d8e03ac06c829b1ec207f44d38d8f005a003c14383df1d46084432080171bd900be011809701b203ac23283df1d8e03e44d3882f1c2a06d402c802f087e19e424b409d854202740c782a1013a07cc5a4409d812e0274063855d0536120c05b8b0f167218dc2b18b330836411c3468b20816f120c2bd857518ad027615084490af615e461d409b8aba019e01180210e3d00b603390130542019c0d780eb02e600b403980970046036414d80b71ec20e3c7be848b172e0074091829f16ba05e4560802302f20d1c72383292abe55d455d85f680cf025c01181fd0536363c04d83df071e02740758f610046036406384291d8e03e44d38f7d08b213b4033409d81362c1404b807d28ba3ebc38f402d8df62c14016409b81ba008a016c097004600b4054829b156251e419480dc805b363c76383df0df60a840398097004603e406c848b01ba00b44d38f7d0b26115c22c8ded00cf06d402c93cb086900b601180b705361bec1508073012e02e4984806701aa243c150807309163b1c001802d00460cc49f5816b0d2a05fc5bd409780463b1c01082a103fa03f40828ca923e2360a049cd67047e3592045c02305360a840bd89c102dd01f6010802280af0314763843d07c500fe763814680473b1c03c8025023604dc01f8ec700f200946c785591a1a0fec1ef82a101f2015c0d7842908ba0a6c5588963190e4f0c0114057828600fe02b807d1f563b1c03c8025061e00fc02b8ec700f20094ae382df00a30a848e68aa4807f022c104805700fa033476380ff213e10a403c80251b1e156468683df054203e403993610536024c8fd908300a200fc04b918d05c6151c9dd8e0e807f0a6c01f94fb0226026a045c05700fa3b1c07f909f08520a84045807326c2024c7d58ec700f2363c1fd855907be009415080f91afe02748c682e30a8e0b9c7078e95290102767638079004a0c3a049cec7021e01e401282a1025204ac187918c8117015c03e84291d8e01e46c783fb0ab20f7c01f8025054232ac01c8d0908ae3f3c045810919520a6c62d81911d8e03e41a281691a06339c68983dd047a18dc30e8cf480fb00fc76382a1035e01f414d946d29f6) (ReplayFast.packedGroup 6 0x2540108009006237c404b82b902e60f6404680bf00b613bc7124097812a008403d81f904ce005402d402b812a0084571802b008201ec0694095801200c404a80970ab237c204bc09500f607e404b81fd068a007204bc0f7012a01ec14e81ff03f207f4080818b029e088c00e80770e9a02dc04b91c90f9a5522080c09500f607f407b8407042e0b7415740f780ba025600481111bda0bfa02acceb0005002602a895100aa025471b8001223a108c2dc85b1043a2dd4004829d21dd025603d817100ab00c41ad8d8280731334031403180722b8c01c8031133e174a018c03921c6015403d86690cce0084871803909d200ec14e838d0ba600c407b82cb031201866cb811680ab0084020840707fe01ec1a4819f1806018412e8c6512e500e60808039002a008487180550066058c04a8609048e059204ac163053a00e4333805503f600cc08080150eaa18043018021023a072409d81c3012a0aa20b1c10100f60644144852900aa040403d8039002a099c068829d03f600cc01090e312e620bc0b1825d02de3dec1af82b708fe192c1054055820200e400a807b21c601540f98c6505c20a844174055820201ec14e8039004200543018601027611fc1ea829502ea074c1a3875521c60154333838d1b2e371411382870a020e4c16f413b869243fc09d8287123105d61168038820314cc080415782ae0a62080c29d033503be1d790ac808f1a5c1698dbe8073267c08080d7044e07cc8718055053a47ec0bb8047054203bc20b855902ea082401c8d090e0a3a1a080c0d7044e07cc14e91fb02ee011c20b8559008e486c15982090682047414940ef88b2035a060c00b205500d600e8035088a03047004063837e06a40a78333004e370c042803b02020674031899f01de06ac18781ae837f4e8c0a741a98082053e6958003029e09d48718cbc80ff14cc03f4091812209942688c8683431d1435c8513104a07aa0c5c63f02ed04863a6812082e32b8c2f2416780f6059a0b0c68b05b505363a990e8828f07b40e741238022146a071c5c1054503862d9829680c3038c030825e81a7099c03081f881872bd41bc8abc81771d2c332402980523b4205ac1510389023e8ee815880bf15cc065405d80ba1004203817707f6180c30081711e421b24047405d8c0601ec2ac807909520ffc4cf86690cce009c60182970562017418282bf061d017603c84a900ba085c02f818a813f0684087407b81c212a403d8c8f136206ac091407b81861d541c6829d0ca2038425482590042180c300807b016a027c05d40b587a202d42ca92e90b1a06fc00890cd026e10241e68c6519163f2c97340b5878a02d44638bc518ca4334ab340c38c06038403d865107a2034c12d8755201a01e42ac90cd078a0bbc06140d38ab219441e880e10c0601e41ff89b1004e19a4866899f032601ec0a38c65191632c425880d3230602d20a3d589052e2222070c015029901ee334807a8187118c05a407b8ca24a2c10f86030c020f4403d807901c2030c64789b10c62048e0d48d828187194410f83d100f601e41168409079a4a2c09a40bb8ca2001c06180150175030e30182b105561054647845c81771a0448f8d9710c2565c3ba409f8ca2180c8718055002a027c0f081e7224a077c1e685c1122231942b8409f8ca2005487186030c020f448668409079a319404f8163105e0a1c1b581e31ec1027e328955f0596438c00a83d1219a10241e68c65071a180c30084ab0d020ac40ef822114ce078c10085910bc2027c30f8162813f0d24186816280db0a2c49d899102c1005601286030c02087c00a806d0a5e13c40e99497011f004448c406d853a1d541a48015004a0fec3018601043e199c047838d0176078c3cc82b1013e048c155829f191601b40618dac8247034c11581470245027e7f98025053a027c33380150802023c0f1838d07f6087c214814701ae17246f841478eaa034c0e183ad0a5d00561fd80152a260d2200ac667043e009417381d300aa00041fd86691b2e0ac41a3829d071a0be40a381c10c460b7c09b841500290b7e3d988c1242a039678e80e4828f009410f83fb05ce19a40008d97068e0a741c682f90346074c16384010c0618041ef8ff306620fbc00a87b309920da435a84f90726051c0f98213057a10a42ae82df1c4a064440b828885bf0b7c0aa8a61257209c480c42f98562074c30186011b563bf482484c907de0a7c08b42f79dea11042178f3485cf199c00080250802087c06987551b2e14dc1588c8d0b2a24fc5e280b4843f3fcc8de8755053a087c0bb91fb26da0c9210fc22d004a46f483e8ff305ce12ec14e80d3030a3f1410f801d017e01dcaa742e79be210a4334866705ee4bbc84a913303560b9c86c42f7a516360a177cbc5085254bc28e859485cf13d4aca415798b231ca00ac01502ad0b9600a8d5483af00540eb42e3802a2d820bac01502e90b7e00a8b8c832f00540cb42d5802a0d8a093c015024d037e00a80de83430054529400f801e0682026c0150099022600a8088859f00546e542cb802a18aa161c01507ad0afe00a8556857300542f442b5802a1852159c01514750ac60078612855f005431c42ab801e15a2151c00f0ba10a8600a862e853f0054a0e429b802a0dea14bc00f09410a5600a8e98852700542364289802a3152143c00f0611))) (q (q (ReplayFast.packedGroup 6 0x12415380d5027605fc24582bd12720f3400e84572b0902be0fb8495042a0052025c07d092a01ea002c2c70d2e02bc356851f01e6027406680050a5e18dc8294005815e03cc06682c70d2e1ab46bf81450a3e001403e8133054e1aec04c93c701aa21bc0e687d7062e0a941a4810a800b0274163815d0d9248ec0a2813b02fe122c9ef83cd293a0074474889901a2012c22e92d3000a038a079c6970a3e03cc0fb887f107a21c4043849500f6208426d849901fe040e8568517186103fe24a81f701e61a5c03f812101f30d0403940f3815e15cc0668495002902be04680af0abe02e4061c06f092a012205cc14d002e125402e40af8d2e0b1c28f874d01260c5401383a51afe051455b8b1326260072049c17f03ee080c04e80af0123122c00e408d8d2e0b1c0cc8131028a009c6bf4087866e0262007c0110246003c039809302b247749ef83c3011a021c5de8090816b15cc032402d8072053a007c087092a05640a5874b0212147c05a802d0abe02e41d283b7076a030c0829423001e03fc35c849b09b2208c43a86d0801f048c0ac814b079a003c9cc827f093203e426c82811d01030e08181230212058c1958839106203cc20580c282070564057814a8173056424a80b90286040c0058104820705ec24a8109016a00b42af851f02460564a1180f903423a0423480ff107a040c1e6882127d230c20bdc143081602e424a80b5005a04240a5817b16261ab408294230c6e1b842af90270e16130444287ef0a7105ee0a180b9092a042405a802d0abe05640a5845700161ab408286371379050e06181228173125408480b5005a157c0a5874b02c60cac0c081f1107220ec418878b01e6102c22e80b902a2069a079c1810abe048c0ac915d0a7603fc24c83cd186203e4182944f020502d624a81090a3e048c0a5841301e6117422d85870b0a041414d921320e602d2079c1590246052c20980f30cae147c1d283b7076a050c141817b047612940b1855d093204141959423107a208426c40af8f92162cad686e7001648bc22d40ab8cc231d2031c691030900e601c801107fe477408a401b803605ca01ed183022900e60388063080e085c01c84cb098a02ac01e8fd4815701c420382e50071006e01e8462801707ec3a9814d004e56b4799945d234a09848ca83d10016006c05580af111e08f446983cd0b7a24ba0cbd1dd0021031e0328495018d064622e812682cb0594069418f819a18dc04e40f981f21254048418b80e6125407340c388ee0042004c0090185023e004808e82ff00240eb41778012065a07ec00901f905d600482d4809b0024026408980120222032c00900c905ce00481ee80e70024039417180120b3a0b7c0090585059e0048fe682cb00241374163801209320acc0090485052e004823482770024117413580120772095c0090375049e00481b4824700240d7411f801206b208ec0092a190456004818e822300240bf410d80120562080c009029503ee0048ca881ef00249e440e1801231c2069c009025502fe0048606816f0024306409d8012043204bc009157902560048af28127002404e409180122a92046c00917f101fe0048aea80f70024559406f801229ca01fc009007d00be004802e80bb0024577403780122d22018c009168d00560048af48023002408a400d85a236fa004c02700de002412d829d006e017400a8001034600441db804100fe00c44b484bb030a2324046809f099e028c06f800d00de01ec348838305c5023601880fb00ee024c267819080ff0034037807b071a093a008c00900de017400a8027006e0a7412d87550c02180c006807b006211742318ab10b22199c00881230a921eec340838d03a6047c19282e080bb0024037829d0062156402e845d156214bc632852c806f0024037829d0c0600c410d80370ab2017422e8ab1006214bc805403780de180c10d829d0c0200c400a813b02690036037807f0ab20024018806f011a068c03f83b707ee01040fd8a6f0b0e1d543338347053a096c2008021006e003425d81851b06232463289af01c20bcc11882b11f0e095c048819100ee027a048c4b50122037c15a869106f209447954091806212ec07d8dd11bee09c46c6408d80de0a7403f83f708020d246018c65001901fe4cf800700de01ec004803108ba118c2c393291b0501be03f829d158614cc0064035847e366a015cdb504da3d32006c03112d214b400090ba80130024018800d00564a946f8821f012a41f412d829d00de00f401a406faab207940374035801a00ac952821f0cd2199c04a80210012180c30084091c7216346c8801125c900ae00692a5001200d417f9577057200ac006821f012a41f43348667004200c413d839f123e13ec118891923ca1bcc8338090806b00ac006821f0cd2199c04a8021001201ec133839f123e0ac411886f3123247e427d9563081100ae006821f0cd2199c04a80210012059c13383a1073d003604a8007006a0034046809707ee10043348667012a00840188c0301c20d2429b8e38801b02348b1800d012e01ec1338601080217643348667012a008413b82a90056322a01ac08d012e1004632803112d100ae04a8097011a10041fb8c030692199c33480e100f607e40158021001200c429b8969222e0614093803502d601dc12480de812f0ee4046c02b0cce) (ReplayFast.packedGroup 6 0xcc08581bd0a5e004408c931b28e203b4054811b1229000e00190e1008a08642d78113001207cc0b6817902a608e41b680a50e760a6400840098006086494881d3056e036408990e10b6616c4022801f057a4db4398801116ca1e1c4c8815b0a5d000e001852f003d000e0268003057a0624023805d001e0d24356886100960aec00885150011017600f8065009a000c15e81fb1e3e004400493df01a2032408d891500da063407640098022011c00f8137042600242c6404d80ba007a012ca6102aa09c41749019001e4ae471280b104c500261c6838f0011000e008804700ca07cc00f84070a1a00941fd91dd011e047c09a8383009a000c06987450226074c853813b054a478c03b909b0c6e00ba032c533003d01760128014803f007c0ca818900ce549c05393a500f207640f0822502f2019400f81950312019ca9380a7274a01e40ec81e1044a01740074067808e007c0c480a7274a01e40ec81e1044a05e40f18067002201bc39d829900f611e48368113001e00841de407b803e078c0c481d903c208940f9804700de1cec0088299214e044c026406f803e065405380670022078c0c481f3274a01e40ab865b271a035c142859108b5019e00f8189014e4e941c78078803f007c03c806703f620a2033c205003f019c023806f003e0bd4356401f80ce018c00f80d9008e4c24072406f8ad60a2c1b3406781b2007c03385a3269a0d9a033c0210096003c13c8347003e07cc1138011071a07a40af806726120db439c873b053241b4a054067803e089c0f9804b001e0d1c1c681e902be0e3c00881d30ba6011c150824b06c2333c05082550a0213fc23c8ce50962227c2c8835300ce3ba40634067813e23240d28b1700ee09c467c404b858e21841a4831d1f2d007e0258219001e007c01981fb0692018c781806580422182031c28b0021012e00f8011051604bc4c88001003e02a40198ccf0096034422b845902361eac01090370229012e00f81fb025e2644019804b00bb00840e9404b826e0d1c109815f199e0e3c414836105ea140423f80b6803f0364417801f068e0044984818d242a1cec39c85bb00960a648368a7c809703d407680d1024d007e90a873101b2004439d95b9006604bc0fd82c101ea009c086812708b2016c08a4015930a0c3c0074009a6121bdc0ca8ccf05161d0c76189b903d1001600f8015000a01bc0328049003a04ec0bf801123d24f7c02e918100fd001600f8015002e07dc02580650092007404a8005001e018c004811300f64f1c19d807280c7019404a8691002e07dc89586e10dc6017404b85872b260af40d98ffa8097007c05a8014803f019400f85750abe01bc0a6805c803f012400e801703ee019404a80f710fe001441e883b001e21c43c5801f010201ba00fc01703ee02f48e980970226431c03d868b003e01ca024c48d002d007e19d8098802f007c0248063002e159404e874f03e20604043818f0cc2043c04688e7107220ec418878b230a0544033804b01aa431c089868b262a01f2025c01f0092018c00b8565070e1b9439284c30095021e00f804903e205fc04380cd0276043c046809106ee011c06a40919fea022c297408d82fe04ec04e822901174f7c0084087803e012403180170aca02743a781810dc20e0c4a79031110e12dc0874063813a0244031858506ad018e00f8049021e15d404e848b027605fc00e841323d205bc0ca86f706da56441e681aa803f007c0078067000a043a025c09d0e96147c99d86bb0d7204ec0bf807d01160d1c1e68f20803f004400f8081031e07ec025936d0e62019c087851f027605fc9ef91ed01ea022c2978927193e005a025c01f010203340338001009600cc1808063021d012e033801f0102063c0668027010e03541bc804b1ff9021e00f812f1272115c23b813a810307ecad6858b0f92241c3a986a7060207549169425038e550406d8011024a03240788fbe80971a44087401f81220272002c697000a007c0258081093212ac04680870126125403f40938d2e007c025808109320014255808d010e07dc35c812114ee12542af80b90029021e043808a811b0b1c166848f036d021e35c851f0daa21d4420882b112e13ac05c81cd14ee0332040c04b0a3e1d34040808703ee02bc24a859f20de157c02e4087803e022c04e8081009614bc00281290a3e1d3434b82c7010e495c43a882b112e005c05c86ad019a414c15486350b0e0072043c34101350206025801f0a5e147c34b82c7107a20e44388081092a022c35c9369091e1ab40669053195a02aa040c01f0d2e01fc07c9368803f0234061801f010204ec0bf83cd00165612040c01f009602040ea909923a9020600f804b09320b1c0a6808103ee125402e80970abe1c9491e887e8103035400b81830abe1b9429e88311072024c43f404b811a030a023c027218d007e046801f008e125403740478276007c0bf83cd008e0204246801c808f1a5c28f801f015e20f4438808700963c8419886d6803f038c16386ad000a04a4066801f1076219c023813b02fe023402480810e220072023c09d292e005c023820c803f03342b9808d009202740718499058e1ab400281290a3e007c0e5813b02fe122c00e8081292e005c02391c523de0832071c0050252023428f86970206012c19b809910ea2104057809d019a)) (q (ReplayFast.packedGroup 6 0x2dc00080030015002600490c701be25a2005c0010046002c05b800500260024006896880270004011800b016e001407d8571001b14a4682400b816e001407d800b00a2005c863802b0ae1002e05b800500160024863801312d1002e05b8005008a047407d8571001a004c79988a3001656b453e80371569004e57b852118dd00360148b3e800700140018013001a14a400b4013800a000c006804101890036001849501ed000e009800d0e0e000a012c0b7000a01e401280388057148404f40078c6e0dfc003401180220b1c0194021858e00b200fc2c701dd006e25e8010802b0b1c135400380063c22009c0031e0d003e0018ede801b000c76c40079dba000e009806d0046000c009820f008a00840038003001e074c00f8013041e00d425d4007800e015411f82d8800f000c175800c8007001c001800f0422008a001c0270022004c107802300360bcc0298015008a02dc1ef8347071a0e3c015811d05160a3412280a1022e07a481e800300fd00ae009820f00b210d403d8083134d006e05b80650027008c00380130056006a009c02700863fcc009802b041e0c3c0e98015068e360c12286490a9a00f40b9402d95c63fcc007802707fe21844b988ab18c900ae015807115c600b427484070076083c0088085071a00240c980ed0086009c0258117051a0f4c25c40438422003a015cae3004b01d4044402380e61254015805f0056008c02181f5016e0f7c039804701ce07ec01280450c6e004413e8049001e0064294848318f63d1406787a901ba03d4817804d0226245448283cd00d5012603980670195011e24a8072805700ac039849500ad008e01580230052015a011c043016e044401481f500e618dc1c18011021a4f7c8f480eb00461464848402b80560442019c00f105e25a41458f0300660b5a015c02b0102011c01580430316059c1a3833100e61254095944f01d1011e05b8043003214a40028079040a4e8c4b4402b808607d401581d5218e016c00c80470aba16143458529024211340378349009214cc8568b868093006402185292496002400289688057010c024858b2b5a1f2410386e90dce0064294922f063200aa024c0b3028a2d64051404380c201ca014c0b7000a00a403c80070092066405b805d0052010c6c18011009e44cc0348190809f02dc00280290092066402e80431b060e341c78409004e04740088063009e0bc40c280452b2605948c1879e809f0a3402783bd0096003c08981d3046e028452b82b70415010e0028045001203ec008937300d2010a03fc04f02f901d61ff81968053017405b801100522b9c09a4029816e121424680bd03320e0c9d183df008a174c01483a91b0e42ac1ff8dce80bb009c0cc90c700ba4e8ca2e8075003e360c009864880eb4e8c02580630ba6360a02ec027218e1d4c05b80050332228c799945d009201e41c6807d00ea01746c180d7044e3de400f893119c901761c6875328ba3ccc863805c80eb00143a987190dd2431c2b8945d1e6605ac03a8d8300bb192420c80c100b901d600f812500e901f625d8125134d01ee41789a702d601d2037c053042d00ae015882e80db014c03c4065800a01e202ec04b077a431c86c81d1001d001e02e8007016e10041fb801123ba03ec0bb8571001225a202ec559016d016e1ef80b680a7001405b40018002003a00ac05b002900de2148173191e04e477c823f05ed00be24a8036800b14bc01280050116047a002c00503e20094286801100a60104032874d025a15d443f883d107e1e0c438885d05fa00bc24a816906ea051c36c82750e5a02ea017c073028200ba020c0410021014e0229569055a003a020d3df01a5009602480251b06018c05b8027004a360c008828d00a614bc0fd8407004a00ac0208517008a04fc53781b91b060044146838f00da13e4120874304a602b409385872236446405f40418056101c0fd804526da005402087310a5e241409f93f1079e004408e878680a70134025402b804a00ac6c18011051607ec029805d0a5d014e012802b1b06004414581fb008a1a8c1828f590a5d00ae012800f03f6492c10d91990b6216cc0268b89209e482c0158052804b004405b90e3004a0024034806d001e101c022802702e2043409a837f0c35009605b840707be438c004801f1e3e0664163802701f604740e980151a1a4dcc1a3805900ea0b1494c8107026e30fc214802480db004405b800b08ee049c005858b08b63c7c22f4069808a54e2033c63706fe127a032d3df022900160028061892a005a02ec0451eb20d22020c3070592003a014d3a3008200a46e682731fc101360048938808b040402e804d008a076a02ec0451bda049a026c02721c6004400f800905220a3c025c015071e0e3402e402b82c200ac176826904ea35aa015c02b1f2901160228049804e03f2022c011051e0a4402280090092252c0258351071e0e34026405d877a0184007404d804e17d41de818703a6003a025c3310092009c00a40499296007c6c14047801e571c1a140459296360a00ec0490039007e00f8233001e438c0a48907008a046435682c8808b007c9a44043821a047c09d8135070620bc4d391e300ee18dc0ba401f96ce00cc9b6813d0e6a00440d8803303f6010c076808503d201e4297811b02ba01a42a24009803e000c5b3804303f6) (q (ReplayFast.packedGroup 3 0x24012800111ea000c05b800501f623bc0228571003e0312001c003001e003401280b7000a03ec013800111de011447a800b218e15c400f80e0801f009c00088ef06fe1a4c007400d800200944778007000602dc00280fb004e011447a800b218e15c400f94a88017009400088f50052000c05b800511de0e34017800d0021000e0018025016e001400088ef071a00a401888f501ee0042001c029000223bc003802700062bdc00e95ad14e9000e012800111ea00a447780070032009c1c78077090e000c79990c70e3e01f400a80208007009405b8005000223bc1c6838f16963184008801b18990006012838f004e) (ReplayFast.packedGroup 0 0x5000600044778007001e00fa002c003016e0014013800111de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31823 : (runProg 6 (evenMask 217) (s31823,get4 s31823 0) p31823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 24] [30] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h48 h76 h84 h86 h88 h94 h96 h104 h106 h116 h118 h124
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s31823 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,Z7735,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4777 u84 84) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u116 Z1858 116),(R Z5584 u124 124),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2679 116),(R Z7032 u118 118),(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨Z164,Z3875,Z164,Z164⟩,⟨(R Z1151 u24 24),(R (R Z4927 u76 76) u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u48 (R u40 Z2035 40) 48),Z6064,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u113 Z2953 113),Z7162,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u88 Z391 88),Z4156,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1330,(R Z5064 u84 84),Z1330,Z1330⟩,⟨Z2235,(R Z6768 u94 94),Z2235,Z2235⟩,⟨Z3188,(R Z7281 u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z622 15),Z4496,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1519,(R Z5268 u84 84),Z1519,Z1519⟩,⟨Z2367,Z6901,Z2367,Z2367⟩,⟨Z3433,(R Z7488 u118 118),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,Z7762,(R u65 Z31 65)⟩,⟨(R Z915 u86 86),Z4820,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1919,Z5758,Z1919,Z1919⟩,⟨(R u113 Z2739 113),(R Z7057 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3990,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z4973 u76 76),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2121,(R Z6564 u118 118),Z2121,Z2121⟩,⟨Z2990,Z7190,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z449 65),(R Z4220 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1375,Z5130,Z1375,Z1375⟩,⟨(R u48 Z2255 48),Z6817,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3229 u94 94) u118 118),Z7338,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨Z690,Z4632,Z690,Z690⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5291 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2509 49),Z6931,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3489,(R Z7603 u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R Z7813 u118 118),(R u65 Z65 65)⟩,⟨Z978,(R Z4869 u106 106),Z978,Z978⟩,⟨(R u40 Z1936 40),(R Z5799 u106 106),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u63 Z2808 63),Z7108,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u22 Z267 22),Z4046,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1285,(R (R Z5014 u76 76) u106 106),Z1285,Z1285⟩,⟨Z2145,Z6721,Z2145,Z2145⟩,⟨(R u127 Z3056 127),Z7228,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4344 u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1409,(R Z5177 u106 106),Z1409,Z1409⟩,⟨Z2326,Z6840,Z2326,Z2326⟩,⟨(R u127 Z3260 127),Z7387,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z719,Z4728,Z719,Z719⟩,⟨(R Z1763 u106 106),(R Z5447 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2534 113),(R Z6971 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3534,(R Z7650 u118 118),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3831,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1075,Z4902,Z1075,Z1075⟩,⟨(R Z1975 u118 118),(R Z5837 u124 124),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u40 Z2862 40),Z7131,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4094 u76 76) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1301,(R (R Z5036 u76 76) u106 106),Z1301,Z1301⟩,⟨Z2191,Z6744,Z2191,Z2191⟩,⟨(R u63 Z3127 63),Z7248,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z567,Z4420,Z567,Z567⟩,⟨Z1491,(R (R Z5228 u84 84) u106 106),Z1491,Z1491⟩,⟨(R u48 Z2350 48),Z6880,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3325,(R Z7432 u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z747 79),(R Z4750 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z1819 40),(R Z5552 u106 106),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2577 113),Z6996,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3579,(R (R Z7695 u94 94) u118 118),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,Z7740,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4782 u84 84) u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1866 u104 104),(R Z5623 u124 124),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u116 (R Z2696 u84 84) 116),Z7040,(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3880,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1156 88),(R (R Z4931 u76 76) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z6161 u118 118),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨Z2961,(R Z7168 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z408 1),Z4172,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1337 u94 94),(R (R Z5071 u84 84) u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2240,(R Z6777 u118 118),Z2240,Z2240⟩,⟨Z3196,Z7286,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z647 79),Z4510,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5274 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2384,Z6907,Z2384,Z2384⟩,⟨Z3451,(R Z7578 u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,Z7770,(R u1 Z36 1)⟩,⟨Z926,Z4825,Z926,Z926⟩,⟨Z1924,Z5767,Z1924,Z1924⟩,⟨(R Z2750 u118 118),(R Z7066 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z226 65),Z4000,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1247,(R Z4978 u76 76),Z1247,Z1247⟩,⟨(R Z2131 u106 106),Z6660,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3012 u106 106) u124 124),Z7197,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨Z459,(R (R Z4246 u84 84) u124 124),Z459,Z459⟩,⟨(R Z1389 u95 95),(R Z5158 u106 106),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u48 Z2261 48),Z6825,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u63 Z3237 63),(R Z7343 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z694,Z4648,Z694,Z694⟩,⟨Z1730,(R (R Z5297 u84 84) u106 106),Z1730,Z1730⟩,⟨(R u49 Z2517 49),Z6936,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3505,(R Z7628 u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3771,(R Z7835 u118 118),(R u65 Z69 65)⟩,⟨(R (R Z996 u24 24) u52 52),Z4875,(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨(R u40 Z1940 40),Z5810,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u63 Z2823 63),Z7114,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z282,(R (R Z4054 u76 76) u84 84),Z282,Z282⟩,⟨Z1289,(R Z5021 u76 76),Z1289,Z1289⟩,⟨Z2149,(R Z6729 u118 118),Z2149,Z2149⟩,⟨(R u127 Z3063 127),Z7233,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4360,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z5191,(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2330,(R Z6846 u118 118),Z2330,Z2330⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7394,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4736 u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1789,(R Z5481 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2540 113),Z6978,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3540,Z7662,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3848,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1084 22),(R Z4911 u76 76),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u40 Z1980 40),(R Z5846 u106 106),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u116 (R u88 Z2903 88) 116),Z7136,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4104 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1305,(R (R Z5041 u76 76) u106 106),Z1305,Z1305⟩,⟨(R Z2210 u47 47),Z6749,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u127 Z3152 127),Z7253,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z579,Z4440,Z579,Z579⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5237 u84 84),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2354,Z6886,Z2354,Z2354⟩,⟨Z3352,(R (R Z7442 u94 94) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4759,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u40 Z1825 40),(R Z5559 u106 106),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2608 49),(R Z7007 u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3594,(R Z7704 u94 94),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R Z7746 u118 118),(R u65 Z23 65)⟩,⟨(R u22 Z875 22),(R Z4806 u106 106),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1896,(R Z5652 u124 124),Z1896,Z1896⟩,⟨Z2700,Z7044,Z2700,Z2700⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3884,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1162 88),(R Z4957 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z6405 u94 94),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨Z2977,(R Z7177 u94 94),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z423 1),(R Z4194 u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1341,(R Z5095 u106 106),Z1341,Z1341⟩,⟨Z2245,Z6783,Z2245,Z2245⟩,⟨Z3203,(R Z7296 u94 94),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z658 79),(R Z4596 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R (R Z5278 u84 84) u106 106),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6913,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3456,(R Z7583 u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,Z7793,(R u1 Z40 1)⟩,⟨Z962,(R Z4847 u124 124),Z962,Z962⟩,⟨(R u40 Z1928 40),(R Z5777 u124 124),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u22 Z2762 22),Z7077,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u65 Z237 65),Z4018,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1260,(R (R Z4984 u76 76) u106 106),Z1260,Z1260⟩,⟨Z2137,Z6700,Z2137,Z2137⟩,⟨(R Z3016 u106 106),Z7215,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z478,Z4316,Z478,Z478⟩,⟨Z1394,Z5164,Z1394,Z1394⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z6830 u94 94),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3248 127),(R (R Z7351 u94 94) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z702,(R (R Z4668 u106 106) u124 124),Z702,Z702⟩,⟨Z1736,(R (R Z5305 u84 84) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2526 113),(R Z6944 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3510,(R Z7638 u94 94),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z88,Z3810,Z7845,Z88⟩,⟨(R u22 Z1032 22),Z4882,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1944,(R Z5818 u106 106),Z1944,Z1944⟩,⟨(R u127 Z2840 127),(R Z7119 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z291,(R Z4066 u76 76),Z291,Z291⟩,⟨Z1293,(R Z5026 u76 76),Z1293,Z1293⟩,⟨Z2153,Z6733,Z2153,Z2153⟩,⟨(R Z3092 u52 52),(R Z7238 u94 94),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u15 Z519 15),Z4372,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1456,(R (R Z5215 u84 84) u106 106),Z1456,Z1456⟩,⟨Z2341,(R Z6861 u118 118),Z2341,Z2341⟩,⟨(R u127 Z3292 127),Z7417,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4741 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1798,(R Z5491 u106 106),Z1798,Z1798⟩,⟨(R u49 Z2549 49),(R Z6986 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3559,Z7681,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,⟨(R u22 Z1094 22),(R Z4916 u76 76),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2019,(R Z5860 u124 124),Z2019,Z2019⟩,⟨(R u49 Z2920 49),Z7146,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4122 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1316,(R Z5050 u76 76),Z1316,Z1316⟩,⟨Z2218,Z6754,Z2218,Z2218⟩,⟨(R u127 Z3163 127),(R Z7263 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z586,Z4468,Z586,Z586⟩,⟨(R u22 Z1505 22),(R Z5244 u84 84),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u48 Z2359 48),Z6891,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3394,Z7452,Z3394,Z3394⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4766 u124 124),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1833,(R Z5567 u106 106),Z1833,Z1833⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z7014 u118 118),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3620,(R Z7722 u94 94),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3697,(R Z7757 u118 118),(R u65 Z27 65)⟩,⟨(R (R Z911 u84 84) u86 86),Z4816,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1905,(R Z5690 u106 106),Z1905,Z1905⟩,⟨(R u49 Z2707 49),Z7049,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3978,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1181 u95 95),(R Z4969 u76 76),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2083,(R Z6520 u94 94),Z2083,Z2083⟩,⟨Z2984,Z7184,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z440 65),(R Z4204 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1366,Z5117,Z1366,Z1366⟩,⟨(R u48 Z2249 48),Z6792,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3225 u94 94) u118 118),Z7306,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨Z671,(R Z4615 u124 124),Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5285 u84 84) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6920,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3463,Z7588,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,Z7807,(R u1 Z45 1)⟩,⟨(R Z967 u84 84),Z4865,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1932,(R Z5794 u124 124),Z1932,Z1932⟩,⟨(R u22 Z2769 22),Z7102,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨Z247,Z4032,Z247,Z247⟩,⟨Z1268,(R Z4993 u76 76),Z1268,Z1268⟩,⟨Z2141,Z6716,Z2141,Z2141⟩,⟨(R u63 Z3024 63),Z7223,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z484,Z4336,Z484,Z484⟩,⟨Z1402,Z5171,Z1402,Z1402⟩,⟨(R Z2316 u47 47),(R Z6835 u94 94),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3253 127),Z7357,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z710,Z4692,Z710,Z710⟩,⟨(R Z1759 u106 106),(R Z5424 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2530 113),Z6962,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3527,Z7644,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3827,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1070 u86 86),(R Z4888 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1968,(R Z5826 u124 124),Z1968,Z1968⟩,⟨(R u127 Z2850 127),(R Z7124 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4076 u76 76),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1297,(R Z5030 u76 76),Z1297,Z1297⟩,⟨Z2157,Z6739,Z2157,Z2157⟩,⟨(R Z3096 u52 52),(R Z7243 u94 94),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u79 Z555 79),Z4402,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1470,(R Z5223 u84 84),Z1470,Z1470⟩,⟨Z2345,Z6873,Z2345,Z2345⟩,⟨Z3318,Z7424,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z742 79),(R Z4745 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1814,Z5543,Z1814,Z1814⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6991 u94 94),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3574,(R Z7689 u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z159,Z3866,Z159,Z159⟩,⟨(R (R u22 Z1098 22) u24 24),(R (R Z4922 u76 76) u84 84),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨(R Z2028 u104 104),(R Z5985 u94 94),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2943 113),Z7151,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z353,Z4138,Z353,Z353⟩,⟨Z1323,(R Z5058 u84 84),Z1323,Z1323⟩,⟨Z2225,Z6760,Z2225,Z2225⟩,⟨Z3175,(R Z7270 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z591,(R Z4486 u106 106),Z591,Z591⟩,⟨(R u22 Z1509 22),(R Z5250 u84 84),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u48 Z2363 48),Z6896,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3417,Z7479,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z786 79),(R Z4772 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1848,Z5574,Z1848,Z1848⟩,⟨(R u113 Z2633 113),Z7026,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3637,(R (R Z7728 u94 94) u118 118),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3645,Z7736,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4778 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1859,(R Z5586 u124 124),Z1859,Z1859⟩,⟨(R u116 Z2685 116),(R Z7036 u118 118),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨Z165,Z3877,Z165,Z165⟩,⟨(R Z1153 u24 24),(R (R Z4928 u76 76) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u48 (R u40 Z2038 40) 48),Z6088,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u113 Z2955 113),Z7163,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u88 Z393 88),Z4160,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1334,(R Z5065 u84 84),Z1334,Z1334⟩,⟨Z2236,Z6769,Z2236,Z2236⟩,⟨Z3190,Z7282,Z3190,Z3190⟩⟩,⟨⟨(R u15 Z634 15),Z4502,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u22 Z1520 22),(R Z5269 u84 84),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2368,Z6902,Z2368,Z2368⟩,⟨Z3434,(R Z7567 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,(R Z7764 u118 118),(R u65 Z32 65)⟩,⟨Z917,Z4821,Z917,Z917⟩,⟨Z1920,(R Z5759 u124 124),Z1920,Z1920⟩,⟨(R u113 Z2743 113),Z7058,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3992,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4974 u76 76),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2125,Z6588,Z2125,Z2125⟩,⟨Z2991,(R Z7191 u94 94),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4226 u84 84) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1376,Z5148,Z1376,Z1376⟩,⟨Z2258,(R Z6818 u94 94),Z2258,Z2258⟩,⟨(R u63 Z3232 63),Z7339,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z691,Z4638,Z691,Z691⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5292 u84 84) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2511 49),Z6933,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3495,(R Z7621 u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,Z7814,(R u65 Z66 65)⟩,⟨Z984,Z4870,Z984,Z984⟩,⟨(R u40 Z1937 40),(R (R Z5800 u106 106) u124 124),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u63 Z2811 63),Z7109,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z269,Z4048,Z269,Z269⟩,⟨Z1286,(R Z5015 u76 76),Z1286,Z1286⟩,⟨Z2146,Z6723,Z2146,Z2146⟩,⟨(R u127 Z3057 127),Z7229,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4348,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1410,(R Z5185 u124 124),Z1410,Z1410⟩,⟨Z2327,Z6842,Z2327,Z2327⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7388,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4732 u124 124),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1765,(R Z5466 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2535 113),Z6972,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3536,Z7651,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3832,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1081 22),(R Z4903 u124 124),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5840 u106 106),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u40 Z2873 40),Z7132,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4096 u76 76) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1302,(R (R Z5037 u76 76) u106 106),Z1302,Z1302⟩,⟨Z2193,(R Z6746 u118 118),Z2193,Z2193⟩,⟨(R u63 Z3128 63),Z7249,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z569,Z4422,Z569,Z569⟩,⟨Z1492,(R Z5232 u84 84),Z1492,Z1492⟩,⟨(R u48 Z2351 48),(R Z6883 u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3327,(R Z7434 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z748 79),(R Z4751 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1820,Z5556,Z1820,Z1820⟩,⟨Z2594,Z6997,Z2594,Z2594⟩,⟨Z3589,(R Z7696 u94 94),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,Z7742,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4783 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,(R Z5630 u124 124),Z1871,Z1871⟩,⟨(R (R u116 (R Z2697 u84 84) 116) u124 124),Z7041,(R (R u116 (R Z2697 u84 84) 116) u124 124),(R (R u116 (R Z2697 u84 84) 116) u124 124)⟩⟩,⟨⟨(R Z189 u76 76),Z3881,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 Z1158 88),(R (R Z4934 u76 76) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u48 (R u40 Z2044 40) 48),Z6216,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨Z2965,Z7169,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z411 1),Z4180,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1338,(R Z5072 u84 84),Z1338,Z1338⟩,⟨Z2241,Z6778,Z2241,Z2241⟩,⟨Z3198,(R Z7288 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z648 79),Z4512,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5275 u84 84) u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2394,Z6908,Z2394,Z2394⟩,⟨Z3452,(R Z7579 u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,Z7786,(R u1 Z37 1)⟩,⟨Z937,Z4828,Z937,Z937⟩,⟨(R u40 Z1925 40),(R Z5771 u106 106),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2756,Z7067,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z227 65),Z4002,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1248,(R Z4981 u76 76),Z1248,Z1248⟩,⟨(R Z2133 u106 106),(R Z6684 u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3013 u124 124),Z7198,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨Z471,(R Z4250 u84 84),Z471,Z471⟩,⟨(R Z1390 u95 95),Z5159,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2262,(R Z6827 u118 118),Z2262,Z2262⟩,⟨(R u63 Z3238 63),(R Z7347 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z695,(R Z4652 u106 106),Z695,Z695⟩,⟨Z1733,(R Z5300 u84 84),Z1733,Z1733⟩,⟨(R u49 Z2518 49),Z6937,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3506,Z7629,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,Z7836,(R u65 Z70 65)⟩,⟨Z1023,(R Z4876 u106 106),Z1023,Z1023⟩,⟨Z1941,(R Z5814 u124 124),Z1941,Z1941⟩,⟨(R u63 Z2826 63),(R Z7116 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z284,(R (R Z4056 u76 76) u84 84),Z284,Z284⟩,⟨Z1290,(R (R Z5022 u76 76) u106 106),Z1290,Z1290⟩,⟨Z2150,Z6730,Z2150,Z2150⟩,⟨(R Z3068 u124 124),Z7234,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4362 u124 124),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1447,(R Z5192 u124 124),Z1447,Z1447⟩,⟨Z2338,Z6847,Z2338,Z2338⟩,⟨(R u63 Z3269 63),(R Z7397 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4737 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1791,(R Z5486 u124 124),Z1791,Z1791⟩,⟨(R u49 Z2546 49),(R Z6980 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3542,(R Z7665 u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3849,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 Z1085 22),(R Z4912 u76 76),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u40 Z1981 40),(R (R Z5850 u106 106) u124 124),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨Z2912,Z7139,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4116 u76 76) u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1306,(R Z5044 u76 76),Z1306,Z1306⟩,⟨(R Z2212 u47 47),Z6751,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3153 127),(R Z7255 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z580,(R Z4444 u106 106),Z580,Z580⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5238 u84 84),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2355,Z6888,Z2355,Z2355⟩,⟨Z3380,(R Z7443 u94 94),Z3380,Z3380⟩⟩,⟨⟨Z758,Z4760,Z758,Z758⟩,⟨Z1827,Z5560,Z1827,Z1827⟩,⟨(R u49 Z2610 49),Z7008,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3595,(R Z7708 u94 94),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3689,Z7747,(R u65 Z24 65)⟩,⟨(R u22 Z876 22),(R Z4811 u124 124),(R u22 Z876 22),(R u22 Z876 22)⟩,⟨Z1899,(R Z5673 u106 106),Z1899,Z1899⟩,⟨(R u49 Z2701 49),Z7045,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3885,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1167,(R Z4958 u76 76),Z1167,Z1167⟩,⟨(R u48 (R u40 Z2048 40) 48),Z6436,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨Z2978,Z7178,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z426 1),(R Z4198 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1362,Z5107,Z1362,Z1362⟩,⟨Z2246,Z6784,Z2246,Z2246⟩,⟨Z3209,Z7302,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z659 79),Z4600,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1659,(R Z5282 u84 84),Z1659,Z1659⟩,⟨(R Z2398 u112 112),(R Z6915 u118 118),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3458,(R Z7584 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R Z7796 u118 118),(R u1 Z42 1)⟩,⟨(R Z964 u84 84),Z4859,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1929,(R Z5789 u106 106),Z1929,Z1929⟩,⟨(R u22 Z2763 22),(R Z7080 u118 118),(R u22 Z2763 22),(R u22 Z2763 22)⟩⟩,⟨⟨(R u65 Z238 65),Z4020,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1262,(R Z4988 u76 76),Z1262,Z1262⟩,⟨Z2138,Z6713,Z2138,Z2138⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z7216 u94 94),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨Z480,Z4318,Z480,Z480⟩,⟨Z1396,Z5167,Z1396,Z1396⟩,⟨(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),(R Z6831 u94 94),(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124)⟩,⟨(R u127 Z3249 127),(R Z7352 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z704,(R Z4672 u106 106),Z704,Z704⟩,⟨Z1737,(R (R Z5310 u84 84) u124 124),Z1737,Z1737⟩,⟨(R u113 Z2527 113),Z6945,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3512,(R Z7639 u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3813,(R Z7848 u118 118),(R u1 Z89 1)⟩,⟨Z1063,(R Z4884 u106 106),Z1063,Z1063⟩,⟨Z1955,(R Z5820 u106 106),Z1955,Z1955⟩,⟨(R u127 Z2846 127),(R Z7120 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4070 u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1294,(R (R Z5027 u76 76) u124 124),Z1294,Z1294⟩,⟨Z2154,Z6736,Z2154,Z2154⟩,⟨(R Z3093 u52 52),(R Z7239 u94 94),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u15 Z531 15),Z4374,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1464,(R Z5219 u84 84),Z1464,Z1464⟩,⟨Z2342,Z6862,Z2342,Z2342⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7421 u118 118),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4742 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1799,(R (R Z5492 u106 106) u124 124),Z1799,Z1799⟩,⟨(R u49 Z2550 49),(R Z6987 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3560,(R Z7683 u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z146,Z3861,Z146,Z146⟩,⟨(R u22 Z1095 22),(R Z4918 u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z2024 u104 104),(R Z5862 u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2921 49),Z7147,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z344 79),Z4130,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1317,(R (R Z5054 u76 76) u124 124),Z1317,Z1317⟩,⟨Z2219,Z6755,Z2219,Z2219⟩,⟨(R u127 Z3164 127),Z7264,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z588,Z4478,Z588,Z588⟩,⟨Z1506,(R (R Z5245 u84 84) u124 124),Z1506,Z1506⟩,⟨(R u48 Z2360 48),Z6892,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3395,(R Z7459 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z763 15),Z4767,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 Z1836 40),(R Z5569 u106 106),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z7015,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3632,(R Z7723 u94 94),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3703,Z7758,(R u65 Z28 65)⟩,⟨(R (R Z912 u84 84) u86 86),Z4817,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1906,(R Z5692 u106 106),Z1906,Z1906⟩,⟨(R u49 Z2717 49),(R Z7051 u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3980,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z4970 u76 76),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2084,(R (R Z6525 u94 94) u118 118),Z2084,Z2084⟩,⟨Z2987,(R Z7186 u118 118),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z441 65),(R Z4206 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,Z5118,Z1369,Z1369⟩,⟨Z2252,(R Z6807 u94 94),Z2252,Z2252⟩,⟨(R Z3226 u94 94),(R Z7321 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z676,Z4620,Z676,Z676⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5287 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6921 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3465,Z7592,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,Z7808,(R u65 Z62 65)⟩,⟨Z969,(R Z4866 u124 124),Z969,Z969⟩,⟨Z1933,Z5795,Z1933,Z1933⟩,⟨(R u22 Z2773 22),(R Z7105 u118 118),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u22 Z255 22),Z4038,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1273,(R (R Z4995 u76 76) u106 106),Z1273,Z1273⟩,⟨Z2142,Z6718,Z2142,Z2142⟩,⟨(R u63 Z3025 63),(R Z7225 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z485,Z4338,Z485,Z485⟩,⟨Z1403,(R Z5173 u106 106),Z1403,Z1403⟩,⟨(R Z2317 u47 47),(R (R Z6837 u94 94) u118 118),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3254 127),(R Z7360 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z712,Z4700,Z712,Z712⟩,⟨(R Z1760 u106 106),Z5425,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2531 113),Z6965,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3528,Z7646,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3828,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1071 u86 86),(R Z4892 u124 124),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5831,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z2852 127),(R (R Z7126 u94 94) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4086 u76 76),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1298,(R Z5033 u76 76),Z1298,Z1298⟩,⟨Z2159,Z6740,Z2159,Z2159⟩,⟨(R Z3097 u52 52),(R Z7244 u94 94),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4414 u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1471,(R Z5225 u84 84),Z1471,Z1471⟩,⟨Z2347,(R Z6876 u118 118),Z2347,Z2347⟩,⟨Z3320,Z7425,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z743 79),(R Z4746 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1815,Z5548,Z1815,Z1815⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6992,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3575,(R Z7691 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z160,Z3868,Z160,Z160⟩,⟨(R (R u22 Z1100 22) u24 24),(R (R Z4923 u76 76) u84 84),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2029,Z6016,Z2029,Z2029⟩,⟨(R u113 Z2946 113),Z7158,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u40 Z366 40),Z4140,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1324,(R Z5059 u84 84),Z1324,Z1324⟩,⟨Z2229,(R Z6762 u118 118),Z2229,Z2229⟩,⟨Z3177,Z7271,Z3177,Z3177⟩⟩,⟨⟨Z618,(R Z4488 u106 106),Z618,Z618⟩,⟨Z1510,(R (R Z5251 u84 84) u106 106),Z1510,Z1510⟩,⟨(R u48 Z2364 48),Z6897,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3418,(R Z7481 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z4774 u84 84),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u116 Z1852 116),(R Z5575 u124 124),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2634 113),Z7027,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3639,(R Z7729 u94 94),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3647,Z7737,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4779 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u116 Z1860 116),(R Z5596 u124 124),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R u116 Z2694 116) u124 124),Z7037,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨Z174,Z3878,Z174,Z174⟩,⟨(R Z1154 u24 24),(R (R Z4929 u76 76) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z6096 u118 118),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u113 Z2956 113),(R Z7165 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4164 u106 106),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1335 u94 94),(R (R Z5066 u84 84) u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2237,Z6774,Z2237,Z2237⟩,⟨Z3194,Z7283,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z645 79),Z4504,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1523 u32 32),(R (R Z5270 u84 84) u106 106),(R Z1523 u32 32),(R Z1523 u32 32)⟩,⟨Z2382,Z6905,Z2382,Z2382⟩,⟨Z3436,Z7573,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,Z7765,(R u65 Z34 65)⟩,⟨Z922,Z4823,Z922,Z922⟩,⟨Z1922,Z5765,Z1922,Z1922⟩,⟨(R u113 Z2744 113),Z7062,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3994,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1235,(R Z4976 u76 76),Z1235,Z1235⟩,⟨Z2128,Z6616,Z2128,Z2128⟩,⟨Z2998,Z7192,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4228 u84 84) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1381,(R Z5155 u124 124),Z1381,Z1381⟩,⟨(R u48 Z2259 48),Z6819,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u63 Z3233 63),(R Z7341 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z692,Z4640,Z692,Z692⟩,⟨Z1712,(R (R Z5295 u84 84) u106 106),Z1712,Z1712⟩,⟨(R u49 Z2514 49),Z6934,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3496,(R Z7625 u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3764,(R Z7817 u118 118),(R u65 Z67 65)⟩,⟨(R (R Z992 u24 24) u52 52),Z4873,(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨(R u40 Z1938 40),(R Z5801 u106 106),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u63 Z2814 63),Z7110,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z275,(R Z4050 u76 76),Z275,Z275⟩,⟨Z1287,(R Z5018 u76 76),Z1287,Z1287⟩,⟨Z2147,Z6726,Z2147,Z2147⟩,⟨(R u127 Z3061 127),Z7230,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4350,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1414,Z5186,Z1414,Z1414⟩,⟨Z2328,Z6843,Z2328,Z2328⟩,⟨(R u63 Z3265 63),(R Z7390 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4733 u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1787,Z5473,Z1787,Z1787⟩,⟨(R u113 Z2537 113),Z6974,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3538,Z7655,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3842,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1082 22),(R (R Z4904 u76 76) u84 84),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1977,(R (R Z5841 u106 106) u124 124),Z1977,Z1977⟩,⟨(R (R Z2881 u24 24) u52 52),Z7133,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4098 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1303,(R (R Z5039 u76 76) u106 106),Z1303,Z1303⟩,⟨Z2197,Z6747,Z2197,Z2197⟩,⟨(R u63 Z3140 63),Z7251,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z574,Z4424,Z574,Z574⟩,⟨Z1493,(R (R Z5233 u84 84) u124 124),Z1493,Z1493⟩,⟨(R u48 Z2352 48),Z6884,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3328,(R Z7439 u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z750 79),Z4754,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1822,(R Z5557 u124 124),Z1822,Z1822⟩,⟨(R u49 Z2606 49),(R Z6999 u118 118),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3591,(R Z7700 u94 94),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,Z7743,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4804,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1892,(R Z5635 u106 106),Z1892,Z1892⟩,⟨(R (R u116 (R Z2698 u84 84) 116) u124 124),(R Z7042 u94 94),(R (R u116 (R Z2698 u84 84) 116) u124 124),(R (R u116 (R Z2698 u84 84) 116) u124 124)⟩⟩,⟨⟨(R Z190 u84 84),Z3882,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1159 88),(R (R (R Z4935 u76 76) u84 84) u124 124),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u48 (R u40 Z2045 40) 48),Z6220,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨Z2966,(R Z7172 u118 118),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z414 1),Z4186,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1339 u94 94),Z5093,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2242,Z6781,Z2242,Z2242⟩,⟨Z3200,Z7289,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z656 79),Z4592,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5276 u84 84),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6911,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3454,(R Z7580 u94 94),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3724,Z7787,(R u1 Z38 1)⟩,⟨Z940,Z4835,Z940,Z940⟩,⟨(R u40 Z1926 40),(R (R Z5772 u106 106) u124 124),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u22 Z2757 22),Z7070,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u65 Z232 65),Z4004,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1257,(R Z4982 u76 76),Z1257,Z1257⟩,⟨(R Z2134 u106 106),Z6685,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3014 u106 106) u124 124),(R Z7200 u118 118),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨Z472,(R Z4252 u84 84),Z472,Z472⟩,⟨(R Z1392 u95 95),Z5162,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2266,Z6828,Z2266,Z2266⟩,⟨(R u63 Z3241 63),(R Z7348 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z696,(R Z4656 u106 106),Z696,Z696⟩,⟨Z1734,(R (R Z5301 u84 84) u124 124),Z1734,Z1734⟩,⟨(R u49 Z2524 49),Z6941,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3508,(R Z7632 u118 118),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3774,Z7839,(R u65 Z71 65)⟩,⟨(R u22 Z1025 22),Z4880,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1942,Z5815,Z1942,Z1942⟩,⟨(R u127 Z2834 127),Z7117,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z286,(R Z4062 u76 76),Z286,Z286⟩,⟨Z1291,(R Z5023 u76 76),Z1291,Z1291⟩,⟨Z2151,Z6731,Z2151,Z2151⟩,⟨Z3074,(R Z7236 u118 118),Z3074,Z3074⟩⟩,⟨⟨Z512,Z4366,Z512,Z512⟩,⟨Z1452,(R Z5213 u84 84),Z1452,Z1452⟩,⟨Z2339,Z6851,Z2339,Z2339⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7412 u94 94),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4738 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1796,(R Z5488 u106 106),Z1796,Z1796⟩,⟨(R u49 Z2547 49),(R Z6982 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3543,Z7677,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1086 22),(R Z4913 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u40 Z1983 40),(R Z5851 u106 106),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u49 Z2914 49),(R Z7143 u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4118 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1307,(R (R Z5045 u76 76) u124 124),Z1307,Z1307⟩,⟨(R Z2214 u47 47),Z6752,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3154 127),Z7256,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z581,Z4460,Z581,Z581⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5239 u84 84),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2356,Z6889,Z2356,Z2356⟩,⟨Z3392,Z7444,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z759 15),(R Z4761 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z1829 40),Z5563,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2619 u52 52),Z7010,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3604,(R Z7711 u94 94),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,Z7754,(R u65 Z25 65)⟩,⟨(R u22 Z877 22),Z4813,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1900,Z5677,Z1900,Z1900⟩,⟨(R u49 Z2705 49),Z7047,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z194,Z3886,Z194,Z194⟩,⟨Z1171,(R (R Z4959 u76 76) u106 106),Z1171,Z1171⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z6441 u118 118),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨Z2979,Z7179,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z434 65),(R Z4200 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1363,Z5112,Z1363,Z1363⟩,⟨(R u48 Z2247 48),Z6788,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3215,Z7303,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z660 79),Z4604,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5283 u84 84) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6916,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3460,(R (R Z7586 u94 94) u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,Z7803,(R u1 Z43 1)⟩,⟨(R Z965 u84 84),Z4860,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1930,Z5790,Z1930,Z1930⟩,⟨Z2767,(R Z7096 u94 94),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z239 65),(R Z4024 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1265,(R (R Z4989 u76 76) u124 124),Z1265,Z1265⟩,⟨Z2139,Z6714,Z2139,Z2139⟩,⟨Z3018,Z7217,Z3018,Z3018⟩⟩,⟨⟨Z482,Z4320,Z482,Z482⟩,⟨Z1397,Z5169,Z1397,Z1397⟩,⟨Z2295,(R Z6833 u94 94),Z2295,Z2295⟩,⟨(R u127 Z3250 127),Z7354,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z706,Z4676,Z706,Z706⟩,⟨Z1750,(R Z5311 u84 84),Z1750,Z1750⟩,⟨(R u113 Z2528 113),(R Z6960 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3514,(R (R Z7641 u94 94) u118 118),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R Z7851 u118 118),(R u1 Z91 1)⟩,⟨Z1064,(R Z4886 u106 106),Z1064,Z1064⟩,⟨Z1957,(R (R Z5821 u106 106) u124 124),Z1957,Z1957⟩,⟨(R u127 Z2847 127),(R Z7122 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4072 u76 76),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1295,(R Z5028 u76 76),Z1295,Z1295⟩,⟨Z2155,(R Z6737 u94 94),Z2155,Z2155⟩,⟨Z3094,(R Z7240 u94 94),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z550 79),(R Z4396 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1465,(R (R Z5220 u84 84) u124 124),Z1465,Z1465⟩,⟨Z2343,Z6870,Z2343,Z2343⟩,⟨(R u127 (R u96 Z3299 96) 127),Z7422,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4743 u76 76),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1800,(R Z5493 u106 106),Z1800,Z1800⟩,⟨(R u49 Z2551 49),(R Z6988 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3561,Z7684,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z150,Z3863,Z150,Z150⟩,⟨(R u22 Z1096 22),(R (R Z4919 u76 76) u124 124),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2025 u104 104),(R Z5868 u124 124),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2932 49),Z7148,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z346 79),Z4132,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1318,(R Z5055 u76 76),Z1318,Z1318⟩,⟨Z2223,Z6756,Z2223,Z2223⟩,⟨(R u127 Z3165 127),Z7267,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z589,Z4480,Z589,Z589⟩,⟨Z1507,(R Z5246 u84 84),Z1507,Z1507⟩,⟨(R u48 Z2361 48),Z6893,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3397,(R Z7466 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z4770 u84 84),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1846,(R (R Z5570 u106 106) u124 124),Z1846,Z1846⟩,⟨(R u116 (R u113 Z2624 113) 116),Z7022,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3633,(R (R Z7725 u94 94) u118 118),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3704,Z7759,(R u65 Z29 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z4818,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1911,Z5753,Z1911,Z1911⟩,⟨(R u49 Z2719 49),Z7052,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z3982 u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z4971 u76 76),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2107,Z6537,Z2107,Z2107⟩,⟨Z2988,Z7187,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z446 65),(R Z4208 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,(R Z5120 u106 106),Z1370,Z1370⟩,⟨(R u48 Z2253 48),Z6812,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7332 u94 94),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨Z688,(R Z4624 u106 106),Z688,Z688⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5289 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6922,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3467,(R Z7595 u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R Z7810 u118 118),(R u65 Z63 65)⟩,⟨Z972,Z4867,Z972,Z972⟩,⟨Z1934,(R Z5796 u106 106),Z1934,Z1934⟩,⟨Z2774,Z7106,Z2774,Z2774⟩⟩,⟨⟨(R u22 Z261 22),Z4040,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1282,(R Z4999 u76 76),Z1282,Z1282⟩,⟨Z2143,Z6719,Z2143,Z2143⟩,⟨(R u63 Z3036 63),Z7226,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z491,Z4340,Z491,Z491⟩,⟨Z1404,(R Z5175 u106 106),Z1404,Z1404⟩,⟨(R Z2318 u47 47),(R Z6838 u94 94),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3255 127),Z7361,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z715,Z4708,Z715,Z715⟩,⟨Z1761,(R Z5429 u124 124),Z1761,Z1761⟩,⟨(R u113 Z2532 113),(R Z6969 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3530,Z7647,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1072 u86 86),Z4897,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5835 u124 124),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2855,(R Z7127 u94 94),Z2855,Z2855⟩⟩,⟨⟨Z300,(R Z4088 u76 76),Z300,Z300⟩,⟨Z1299,(R (R Z5034 u76 76) u124 124),Z1299,Z1299⟩,⟨Z2162,Z6742,Z2162,Z2162⟩,⟨Z3124,(R (R Z7246 u94 94) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z557 79),(R Z4416 u124 124),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1473,(R Z5226 u84 84),Z1473,Z1473⟩,⟨Z2348,Z6877,Z2348,Z2348⟩,⟨Z3321,Z7429,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z744 79),(R Z4748 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1817,(R Z5549 u124 124),Z1817,Z1817⟩,⟨(R u113 Z2575 113),Z6993,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3577,(R Z7692 u94 94),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z161,Z3873,Z161,Z161⟩,⟨Z1129,(R (R Z4924 u76 76) u84 84),Z1129,Z1129⟩,⟨(R u48 (R u40 Z2032 40) 48),Z6049,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u113 Z2947 113),Z7159,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z374 u24 24),Z4142,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1328,(R Z5061 u84 84),Z1328,Z1328⟩,⟨Z2230,Z6763,Z2230,Z2230⟩,⟨Z3182,Z7278,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z620 15),Z4490,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u22 Z1517 22),(R Z5255 u84 84),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2365,(R Z6899 u118 118),Z2365,Z2365⟩,⟨Z3420,(R Z7484 u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4775 u84 84),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1853,(R Z5579 u124 124),Z1853,Z1853⟩,⟨(R u113 Z2635 113),(R Z7029 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3641,(R (R Z7732 u94 94) u118 118),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R Z7739 u118 118),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4781 u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u116 Z1864 116),(R Z5618 u106 106),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R u116 (R Z2695 u84 84) 116) u124 124),Z7038,(R (R u116 (R Z2695 u84 84) 116) u124 124),(R (R u116 (R Z2695 u84 84) 116) u124 124)⟩⟩,⟨⟨Z180,Z3879,Z180,Z180⟩,⟨Z1155,(R (R (R Z4930 u76 76) u84 84) u106 106),Z1155,Z1155⟩,⟨(R u40 Z2040 40),Z6156,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2958 113),Z7166,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z406,Z4168,Z406,Z406⟩,⟨(R Z1336 u94 94),(R Z5070 u84 84),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2238,Z6775,Z2238,Z2238⟩,⟨Z3195,(R Z7285 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z646 79),(R Z4506 u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5271 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2383,(R Z6906 u94 94),Z2383,Z2383⟩,⟨Z3437,Z7577,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z35,Z3718,(R Z7768 u118 118),Z35⟩,⟨Z925,(R Z4824 u124 124),Z925,Z925⟩,⟨Z1923,(R Z5766 u124 124),Z1923,Z1923⟩,⟨(R u113 Z2745 113),Z7063,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3998,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1236,(R (R Z4977 u76 76) u124 124),Z1236,Z1236⟩,⟨(R Z2130 u106 106),(R Z6624 u118 118),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3009,Z7193,Z3009,Z3009⟩⟩,⟨⟨Z455,(R Z4234 u84 84),Z455,Z455⟩,⟨(R Z1388 u95 95),Z5157,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u48 Z2260 48),Z6824,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u63 Z3234 63),Z7342,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z693,(R Z4644 u124 124),Z693,Z693⟩,⟨Z1729,(R (R (R Z5296 u84 84) u106 106) u124 124),Z1729,Z1729⟩,⟨(R u49 Z2515 49),(R Z6935 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3498,Z7626,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,Z7833,(R u65 Z68 65)⟩,⟨(R (R Z995 u24 24) u52 52),(R Z4874 u124 124),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R u40 Z1939 40),(R Z5805 u124 124),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u63 Z2815 63),Z7112,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z277,(R Z4052 u76 76),Z277,Z277⟩,⟨Z1288,(R (R Z5019 u76 76) u124 124),Z1288,Z1288⟩,⟨Z2148,Z6727,Z2148,Z2148⟩,⟨(R u127 Z3062 127),Z7232,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4352,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u96 Z1421 96),(R Z5190 u124 124),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2329,Z6844,Z2329,Z2329⟩,⟨(R u63 Z3266 63),Z7391,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4734 u76 76) u84 84),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1788,(R Z5474 u106 106),Z1788,Z1788⟩,⟨(R u113 Z2538 113),Z6977,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3539,(R Z7658 u118 118),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1083 22),(R Z4907 u76 76),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u40 Z1978 40),(R Z5844 u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z7135 u118 118),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4100 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1304,(R (R (R Z5040 u76 76) u106 106) u124 124),Z1304,Z1304⟩,⟨Z2203,Z6748,Z2203,Z2203⟩,⟨(R u127 Z3151 127),Z7252,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z576,Z4436,Z576,Z576⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5234 u84 84),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2353,Z6885,Z2353,Z2353⟩,⟨Z3351,(R Z7440 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z751 79),Z4758,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1823 40),Z5558,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2607 49),Z7000,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3593,(R (R Z7703 u94 94) u118 118),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,Z7744,(R u65 Z22 65)⟩,⟨Z864,Z4805,Z864,Z864⟩,⟨Z1894,(R (R Z5636 u106 106) u124 124),Z1894,Z1894⟩,⟨(R (R u116 (R Z2699 u84 84) 116) u124 124),Z7043,(R (R u116 (R Z2699 u84 84) 116) u124 124),(R (R u116 (R Z2699 u84 84) 116) u124 124)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3883,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1161 88),(R (R Z4936 u76 76) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 Z2046 40),Z6280,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2976,Z7173,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z415 1),Z4188,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1340 u94 94),Z5094,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u48 Z2243 48),(R Z6782 u94 94),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3201,(R Z7292 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z657 79),(R Z4594 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5277 u84 84),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6912,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3455,(R Z7582 u94 94),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3729,(R Z7789 u118 118),(R u1 Z39 1)⟩,⟨Z943,(R Z4836 u124 124),Z943,Z943⟩,⟨(R u40 Z1927 40),(R Z5773 u106 106),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2761,(R Z7071 u94 94),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z233 65),Z4016,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1259,(R Z4983 u76 76),Z1259,Z1259⟩,⟨Z2135,(R Z6696 u118 118),Z2135,Z2135⟩,⟨(R (R Z3015 u106 106) u124 124),Z7201,(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨Z475,Z4314,Z475,Z475⟩,⟨(R Z1393 u95 95),(R Z5163 u124 124),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),(R Z6829 u94 94),(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7349 u94 94),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z697,(R Z4664 u106 106),Z697,Z697⟩,⟨Z1735,(R Z5304 u84 84),Z1735,Z1735⟩,⟨(R u113 Z2525 113),Z6942,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3509,(R Z7633 u94 94),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z87,Z3789,(R Z7844 u118 118),Z87⟩,⟨(R u22 Z1031 22),(R Z4881 u124 124),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z1943,(R Z5816 u124 124),Z1943,Z1943⟩,⟨(R u127 Z2837 127),(R Z7118 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z288,(R Z4064 u76 76),Z288,Z288⟩,⟨Z1292,(R Z5024 u76 76),Z1292,Z1292⟩,⟨Z2152,Z6732,Z2152,Z2152⟩,⟨Z3083,Z7237,Z3083,Z3083⟩⟩,⟨⟨(R u15 Z518 15),Z4368,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1454,(R Z5214 u84 84),Z1454,Z1454⟩,⟨Z2340,Z6855,Z2340,Z2340⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7413,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4739 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1797,(R Z5489 u106 106),Z1797,Z1797⟩,⟨(R u49 Z2548 49),(R Z6983 u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3553,(R Z7680 u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z139,Z3858,Z139,Z139⟩,⟨(R u22 Z1093 22),(R (R Z4914 u76 76) u106 106),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u40 Z1987 40),(R (R Z5852 u106 106) u124 124),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R u49 Z2917 49),Z7144,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4120 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1308,(R Z5048 u76 76),Z1308,Z1308⟩,⟨Z2217,(R Z6753 u94 94),Z2217,Z2217⟩,⟨(R u127 Z3162 127),Z7260,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z585,Z4466,Z585,Z585⟩,⟨(R Z1499 u95 95),(R (R Z5240 u84 84) u106 106),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2358,(R Z6890 u94 94),Z2358,Z2358⟩,⟨Z3393,(R Z7451 u118 118),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z760 15),Z4765,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z1831 40),(R Z5564 u124 124),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z7012,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3613,(R (R Z7721 u94 94) u118 118),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3691,Z7755,(R u65 Z26 65)⟩,⟨Z888,Z4814,Z888,Z888⟩,⟨Z1901,(R Z5685 u124 124),Z1901,Z1901⟩,⟨(R u49 Z2706 49),Z7048,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3915,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1174,(R Z4966 u76 76),Z1174,Z1174⟩,⟨(R u40 Z2053 40),(R Z6516 u94 94),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2981,Z7183,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z437 65),(R Z4202 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1364,(R Z5113 u124 124),Z1364,Z1364⟩,⟨(R u48 Z2248 48),(R Z6791 u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3224 u118 118),(R Z7305 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z669,Z4612,Z669,Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5284 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6917,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3462,(R Z7587 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,Z7804,(R u1 Z44 1)⟩,⟨(R Z966 u84 84),(R Z4861 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1931,Z5793,Z1931,Z1931⟩,⟨(R u22 Z2768 22),Z7097,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨Z244,Z4028,Z244,Z244⟩,⟨Z1267,(R Z4990 u76 76),Z1267,Z1267⟩,⟨Z2140,Z6715,Z2140,Z2140⟩,⟨(R u63 Z3023 63),Z7222,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z483,Z4322,Z483,Z483⟩,⟨Z1398,(R Z5170 u124 124),Z1398,Z1398⟩,⟨Z2300,(R Z6834 u94 94),Z2300,Z2300⟩,⟨(R u127 Z3251 127),Z7356,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z708,Z4684,Z708,Z708⟩,⟨Z1751,(R (R Z5312 u84 84) u124 124),Z1751,Z1751⟩,⟨(R u113 Z2529 113),Z6961,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3515,(R Z7642 u94 94),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3826,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1069,(R (R Z4887 u106 106) u124 124),Z1069,Z1069⟩,⟨Z1959,(R Z5822 u106 106),Z1959,Z1959⟩,⟨(R u127 Z2849 127),(R Z7123 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4074 u76 76),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1296,(R (R Z5029 u76 76) u106 106),Z1296,Z1296⟩,⟨Z2156,Z6738,Z2156,Z2156⟩,⟨(R Z3095 u52 52),(R Z7242 u94 94),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u79 Z551 79),Z4398,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1468,(R Z5222 u84 84),Z1468,Z1468⟩,⟨Z2344,(R Z6872 u118 118),Z2344,Z2344⟩,⟨Z3317,(R Z7423 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z4744 u76 76) u106 106),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1812,(R Z5530 u124 124),Z1812,Z1812⟩,⟨(R u116 (R u113 Z2569 113) 116),(R (R Z6990 u94 94) u118 118),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3572,(R Z7688 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z158,Z3864,Z158,Z158⟩,⟨(R (R u22 Z1097 22) u24 24),(R Z4920 u76 76),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨(R Z2027 u104 104),(R Z5872 u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2940 113),(R Z7150 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z349,Z4134,Z349,Z349⟩,⟨Z1322,(R (R Z5056 u76 76) u124 124),Z1322,Z1322⟩,⟨Z2224,Z6759,Z2224,Z2224⟩,⟨(R u127 Z3166 127),Z7268,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z590,Z4484,Z590,Z590⟩,⟨(R u22 Z1508 22),(R Z5249 u84 84),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u48 Z2362 48),Z6895,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3412,(R Z7477 u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4771 u84 84),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u116 Z1847 116),(R Z5571 u106 106),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2632 113),(R Z7025 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3635,(R Z7726 u94 94),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3708,(R Z7761 u118 118),(R u65 Z30 65)⟩,⟨(R Z914 u84 84),(R Z4819 u106 106),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1918,(R Z5754 u106 106),Z1918,Z1918⟩,⟨(R u113 Z2738 113),Z7056,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z207 1),(R Z3984 u84 84),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1218 88),(R (R Z4972 u76 76) u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2108,Z6556,Z2108,Z2108⟩,⟨Z2989,Z7189,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z447 65),(R Z4218 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1371,(R Z5125 u124 124),Z1371,Z1371⟩,⟨(R u48 Z2254 48),(R Z6816 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3228 u94 94) u118 118),Z7333,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨Z689,Z4628,Z689,Z689⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5290 u84 84) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6930 u118 118),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3488,Z7596,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3761,Z7811,(R u65 Z64 65)⟩,⟨Z973,Z4868,Z973,Z973⟩,⟨(R u40 Z1935 40),(R Z5797 u106 106),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2806,(R Z7107 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u22 Z263 22),(R Z4044 u124 124),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1283,(R Z5012 u76 76),Z1283,Z1283⟩,⟨Z2144,(R Z6720 u94 94),Z2144,Z2144⟩,⟨(R u63 Z3037 63),(R Z7227 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z502,(R Z4342 u106 106),Z502,Z502⟩,⟨Z1408,(R (R Z5176 u106 106) u124 124),Z1408,Z1408⟩,⟨(R Z2319 u47 47),Z6839,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3257 127),(R Z7375 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4724 u124 124),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1762 u106 106),(R Z5436 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2533 113),Z6970,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3531,Z7648,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1074 u86 86),(R Z4901 u124 124),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5836,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2859,Z7128,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z308 15),(R Z4092 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1300,(R Z5035 u76 76),Z1300,Z1300⟩,⟨Z2189,Z6743,Z2189,Z2189⟩,⟨(R u63 Z3126 63),(R Z7247 u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4418,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1490,(R Z5227 u84 84),Z1490,Z1490⟩,⟨(R u48 Z2349 48),(R Z6879 u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3324,Z7430,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4749 u76 76) u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1818,Z5551,Z1818,Z1818⟩,⟨(R u113 Z2576 113),Z6995,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3578,(R Z7693 u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z163,Z3874,Z163,Z163⟩,⟨(R Z1150 u24 24),(R (R Z4925 u76 76) u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u40 Z2033 40),Z6061,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u113 Z2952 113),(R Z7161 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u88 Z382 88),Z4144,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1329,(R Z5063 u84 84),Z1329,Z1329⟩,⟨Z2231,Z6764,Z2231,Z2231⟩,⟨Z3184,Z7279,Z3184,Z3184⟩⟩,⟨⟨(R u15 Z621 15),Z4492,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u22 Z1518 22),(R (R Z5256 u84 84) u124 124),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2366,Z6900,Z2366,Z2366⟩,⟨Z3432,Z7485,Z3432,Z3432⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4776 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u116 Z1854 116),Z5580,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2636 113),Z7030,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3642,Z7733,Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31823 ok31823)

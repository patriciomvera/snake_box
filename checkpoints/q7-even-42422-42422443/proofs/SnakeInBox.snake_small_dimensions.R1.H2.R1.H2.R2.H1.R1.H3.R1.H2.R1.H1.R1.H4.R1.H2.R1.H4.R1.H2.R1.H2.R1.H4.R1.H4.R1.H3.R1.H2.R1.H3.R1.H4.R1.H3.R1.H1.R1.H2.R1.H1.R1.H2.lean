import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s39031 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260743) (lf 7453313349478921994260) (lf 57349)) (node (lf 4362346513) (lf 100059853537296) (lf 9003074066341757288518) (lf 4362346513)) (node (lf 59929625468941) (lf 136347495825472) (lf 59929625468941) (lf 59929625468941)) (node (lf 7718199347) (lf 1098986074036666436) (lf 7718199347) (lf 7718199347))) (node (node (lf 9597722763) (lf 3342701) (lf 9002857875967457067046) (lf 9597722763)) (node (lf 1089971177395601554) (lf 837753098675372056) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133398278219) (lf 138552827412566) (lf 51133398278219) (lf 51133398278219)) (node (lf 1121531563521933496) (lf 945837291111350280) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 702645114753925252) (lf 1008913529116033048) (lf 9002893911361545863218) (lf 702645114753925252)) (node (lf 67623924883483) (lf 900805692481929244) (lf 67623924883483) (lf 67623924883483)) (node (lf 942181) (lf 891817738975625228) (lf 942181) (lf 942181)) (node (lf 2105595) (lf 1062960569982205960) (lf 2105595) (lf 2105595))) (node (node (lf 51129237069837) (lf 1008916278633300040) (lf 8560172059089269456956) (lf 51129237069837)) (node (lf 1630279) (lf 100060658925622) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004680) (lf 105014769680426) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3244315) (lf 7305793435686459179020) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597575) (lf 3162451) (lf 7453367392674450538516) (lf 1597575)) (node (lf 12282290311) (lf 622608) (lf 1062977062656868440) (lf 12282290311)) (node (lf 1687752) (lf 119860189937736) (lf 1687752) (lf 1687752)) (node (lf 13724936103172250681444) (lf 990902975072010314) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9887797105876965343236) (lf 3539321) (lf 1062940778773020710) (lf 9887797105876965343236)) (node (lf 7852204053) (lf 8265042148516679974936) (lf 7852204053) (lf 7852204053)) (node (lf 9224371956933029675162) (lf 9298276023513268551766) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315707) (lf 93464394285064) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282175639) (lf 89620667564060) (lf 1062947375842787378) (lf 12282175639)) (node (lf 4362575931) (lf 8043708243428550230044) (lf 4362575931) (lf 4362575931)) (node (lf 1925315) (lf 1098955282677751820) (lf 1925315) (lf 1925315)) (node (lf 8658067569) (lf 6272559594774731063308) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506572230797) (lf 1117005970372755534) (lf 990895278289256508) (lf 121506572230797)) (node (lf 8486430125394151096454) (lf 123157516910646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7181262891) (lf 105015306551346) (lf 7181262891) (lf 7181262891)) (node (lf 3260709) (lf 8117477196528920117260) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630683653) (lf 3359067) (lf 8560199058696801173524) (lf 4630683653)) (node (lf 1053944578863022218) (lf 16912449552) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1089988771729391762) (lf 1008919572671742028) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130803) (lf 129749620613208) (lf 16712130803) (lf 16712130803))) (node (node (lf 9346855575561) (lf 10939293712) (lf 7748515309948968140842) (lf 9346855575561)) (node (lf 135802102669491) (lf 8265105198911463276568) (lf 135802102669491) (lf 135802102669491)) (node (lf 12839492374438441861148) (lf 101161445556232) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139105067245805) (lf 909828284765110280) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 84628054144109948558278664) (lf 981884785264377910) (lf 882806687940509752) (lf 84628054144109948558278664)) (node (lf 532543) (lf 100060658843694) (lf 532543) (lf 532543)) (node (lf 15906709733) (lf 909808494965243924) (lf 15906709733) (lf 15906709733)) (node (lf 3219847) (lf 7231871351402665394188) (lf 3219847) (lf 3219847))) (node (node (lf 8117414157133615890572) (lf 1008926174237950042) (lf 7748542345840383574084) (lf 8117414157133615890572)) (node (lf 128106595147973) (lf 1008908577555447866) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930637) (lf 105015709204536) (lf 68727060930637) (lf 68727060930637)) (node (lf 3522863) (lf 6272640663966070390804) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13356032135) (lf 3162467) (lf 9002776811174164250662) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 10200924184) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1108007568553853078) (lf 1135030259721961548) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955258445950943320) (lf 891789696731021320) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10134659219) (lf 1335312) (lf 8707691962986127622194) (lf 10134659219)) (node (lf 66524816023607) (lf 819740899189112860) (lf 66524816023607) (lf 66524816023607)) (node (lf 778327) (lf 127550328922120) (lf 778327) (lf 778327)) (node (lf 9445872513900345131196) (lf 945863679390810120) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6107144219) (lf 5100822592) (lf 9002956965054864048184) (lf 6107144219)) (node (lf 1614019) (lf 138546787221550) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 882796792805621798) (lf 16040927463) (lf 16040927463)) (node (lf 3178765) (lf 7305739392490930634764) (lf 3178765) (lf 3178765))) (node (node (lf 1269911) (lf 900803493189845008) (lf 9003056050843736145988) (lf 1269911)) (node (lf 120410416439435) (lf 119852807848000) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911055) (lf 1044940129527726140) (lf 16040911055) (lf 16040911055)) (node (lf 3375425) (lf 8117333085738890510356) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155655) (lf 3162443) (lf 8560117993903508357140) (lf 155655)) (node (lf 15100813469) (lf 109955995140112) (lf 1062960569982320714) (lf 15100813469)) (node (lf 12322920488879339913230) (lf 963880277192048712) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16443662515) (lf 945864779774967878) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476787339) (lf 3441009) (lf 8117450189224807006246) (lf 11476787339)) (node (lf 466995) (lf 10201071640) (lf 466995) (lf 466995)) (node (lf 67626072694811) (lf 138553095848026) (lf 67626072694811) (lf 67626072694811)) (node (lf 8389615731) (lf 1062930883167813640) (lf 8389615731) (lf 8389615731))) (node (node (lf 85771907383428) (lf 1116999920173121560) (lf 8560181060790966075442) (lf 85771907383428)) (node (lf 94905178124558541550600218) (lf 8043681221830785957916) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843843) (lf 909804096918732812) (lf 843843) (lf 843843)) (node (lf 2105535) (lf 1098993765584617480) (lf 2105535) (lf 2105535))) (node (node (lf 51131384569877) (lf 1335372) (lf 891816086218522684) (lf 51131384569877)) (node (lf 98531217785703672605851654) (lf 100063074844726) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016103) (lf 860288695843356722) (lf 16712016103) (lf 16712016103)) (node (lf 3473693) (lf 8117450174931155845132) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335443) (lf 3293523) (lf 8560172037099036901396) (lf 1335443)) (node (lf 1908903) (lf 136347495530512) (lf 9003056064037875679324) (lf 1908903)) (node (lf 1728595) (lf 138551887888456) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863588) (lf 1098989372571549770) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10537246859) (lf 3391869) (lf 6789203553321033809962) (lf 10537246859)) (node (lf 958485) (lf 10201169944) (lf 958485) (lf 958485)) (node (lf 53332555817037) (lf 9298276029010826690656) (lf 53332555817037) (lf 53332555817037)) (node (lf 9298289549712696230074) (lf 882803388063301640) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159239) (lf 13086851118) (lf 8707908135768241799218) (lf 12282159239)) (node (lf 8389107771) (lf 117658213859356) (lf 8389107771) (lf 8389107771)) (node (lf 8929278100447367282850) (lf 765693306889125908) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034785) (lf 7231790286609372577804) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506840682645) (lf 15033172035) (lf 8560280145480326545468) (lf 121506840682645)) (node (lf 48933166964805) (lf 9150593966940080570422) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726059) (lf 1062954527366152242) (lf 15906726059) (lf 15906726059)) (node (lf 3211559) (lf 945832893468000268) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221666949) (lf 3244381) (lf 8560235087493820203028) (lf 13221666949)) (node (lf 12684976269) (lf 1135026961187029008) (lf 12684976269) (lf 12684976269)) (node (lf 65426915254343) (lf 15033172044) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880279) (lf 1062970465587028060) (lf 16577880279) (lf 16577880279))) (node (node (lf 1224988445433233416) (lf 119857706909763) (lf 9002902914162754109482) (lf 1224988445433233416)) (node (lf 135801968418983) (lf 1008889886931681304) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218715) (lf 107758515421192) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067180221) (lf 1044936275599491080) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 84628054252200188107194376) (lf 1116999922186387510) (lf 9002893914660080746552) (lf 84628054252200188107194376)) (node (lf 1564859) (lf 102259682132014) (lf 1564859) (lf 1564859)) (node (lf 15906676933) (lf 81370236518420) (lf 15906676933) (lf 15906676933)) (node (lf 3285391) (lf 6789203536828359393292) (lf 3285391) (lf 3285391))) (node (node (lf 778273) (lf 1135026963804553306) (lf 8707773037675025088580) (lf 778273)) (node (lf 1663051) (lf 136351925076026) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314358860) (lf 1044936275599810616) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3408183) (lf 7231871355800711905300) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13745036271621) (lf 3309923) (lf 801731999043043366) (lf 13745036271621)) (node (lf 3691405331) (lf 1116976278525034520) (lf 3691405331) (lf 3691405331)) (node (lf 53332287348761) (lf 119860592590926) (lf 53332287348761) (lf 53332287348761)) (node (lf 113643749955258445145505848) (lf 990868890009567240) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12013723795) (lf 123156241842192) (lf 7453331380370105925682) (lf 12013723795)) (node (lf 8120639513) (lf 7379535384781250838556) (lf 8120639513) (lf 8120639513)) (node (lf 1827031) (lf 134148203995144) (lf 1827031) (lf 1827031)) (node (lf 9445872510601273245884) (lf 1062957271447273480) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10537361555) (lf 548928) (lf 1098979471933505592) (lf 10537361555)) (node (lf 1613893) (lf 15033172014) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 990896932522786854) (lf 16040911015) (lf 16040911015)) (node (lf 3326221) (lf 8560117989505461846028) (lf 3326221) (lf 3326221))) (node (node (lf 1237135) (lf 83570400100368) (lf 8707773038774536716358) (lf 1237135)) (node (lf 1053955576127045770) (lf 138546787221568) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13577380161132323242088) (lf 891820491177246788) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3506497) (lf 7231925398996240449556) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 7305757411287486660628) (lf 1106053)) (node (lf 1466531) (lf 7516717072) (lf 8707908148962381332554) (lf 1466531)) (node (lf 16040714439) (lf 1117002666804346952) (lf 16040714439) (lf 16040714439)) (node (lf 16846315699) (lf 1044943972181205062) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624500363) (lf 3539313) (lf 7453376409769309945894) (lf 13624500363)) (node (lf 4094058517) (lf 83570400428056) (lf 4094058517) (lf 4094058517)) (node (lf 138003542139091) (lf 16643981424) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255332411) (lf 846767993437601800) (lf 8255332411) (lf 8255332411))) (node (node (lf 1677910023) (lf 89620667170844) (lf 8560199075189475590194) (lf 1677910023)) (node (lf 138001260109995) (lf 10469605404) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925349) (lf 76972190007308) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 134148203937800) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736280084) (lf 119859854393420) (lf 7748542341442337062972) (lf 85837127663781805736280084)) (node (lf 127007486189767) (lf 109963377180726) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638241481) (lf 882810542271004722) (lf 15638241481) (lf 15638241481)) (node (lf 3408159) (lf 7453376395475658784780) (lf 3408159) (lf 3408159)))) (node (node (node (lf 872488965) (lf 3473751) (lf 891794095985967124) (lf 872488965)) (node (lf 1400875) (lf 981897974504865808) (lf 1400875) (lf 1400875)) (node (lf 12470404365078690807826) (lf 9298122893429356281928) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 138555110105316) (lf 1044950569250971730) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1140973579) (lf 3539325) (lf 8560090984400371990570) (lf 1140973579)) (node (lf 30239992635415) (lf 1116976278525280280) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398229021) (lf 81370235961352) (lf 51133398229021) (lf 51133398229021)) (node (lf 68727329366109) (lf 97862440861704) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1253401) (lf 136352529055790) (lf 7453331383668640809016) (lf 1253401)) (node (lf 68723839311901) (lf 136349911810076) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258181) (lf 860288693830090772) (lf 7047258181) (lf 7047258181)) (node (lf 8657838145) (lf 666609716570521612) (lf 8657838145) (lf 8657838145))) (node (node (lf 121506572181645) (lf 1597552) (lf 9003056046445689634876) (lf 121506572181645)) (node (lf 48933166964745) (lf 1008908577555349562) (lf 48933166964745) (lf 48933166964745)) (node (lf 16846250155) (lf 1098976173398679602) (lf 16846250155) (lf 16846250155)) (node (lf 3162411) (lf 1062926485121859596) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1543577607) (lf 3318163) (lf 1062930883168370708) (lf 1543577607)) (node (lf 1941693) (lf 6715317487938654404632) (lf 1941693) (lf 1941693)) (node (lf 103367511432038939215052822) (lf 981902372551442508) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577650871) (lf 1099005860212703327) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 89620666875920) (lf 9003056036550084984874) (lf 1204243)) (node (lf 9076653869361651925142) (lf 1134990677303492632) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138553499295962) (lf 111057050353672) (lf 138553499295962) (lf 138553499295962)) (node (lf 141304224719037) (lf 891816085010481160) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 87971199107220) (lf 927843788759089210) (lf 8707755016679445807160) (lf 87971199107220)) (node (lf 11806492703664705601592) (lf 524334) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449944167) (lf 1062954525352886292) (lf 7449944167) (lf 7449944167)) (node (lf 3350935) (lf 7748434228663000907788) (lf 3350935) (lf 3350935))) (node (node (lf 188431) (lf 136350381572208) (lf 9002956971651933814852) (lf 188431)) (node (lf 58829979639883) (lf 13422362688) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 882810542942093372) (lf 1957999) (lf 1957999)) (node (lf 3277113) (lf 8117315071340380995604) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9740205143286557491204) (lf 3260777) (lf 7231952430489609371686) (lf 9740205143286557491204)) (node (lf 7717937171) (lf 7379517368183718068248) (lf 7717937171) (lf 7717937171)) (node (lf 66526963769417) (lf 138552290541646) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775456441) (lf 747678904554258440) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161436819) (lf 138549404860432) (lf 9002857882564526833714) (lf 14161436819)) (node (lf 16711622839) (lf 9297996768450533867548) (lf 16711622839) (lf 16711622839)) (node (lf 106390194929471084095537184) (lf 765688908842614796) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056863) (lf 108857557303304) (lf 1056863) (lf 1056863))) (node (node (lf 12550627475) (lf 10939662400) (lf 8707908139066776682552) (lf 12550627475)) (node (lf 11953940559313576148996) (lf 1008923970718318638) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266164902) (lf 1098969576328912934) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490065) (lf 7305757406889440149516) (lf 3490065) (lf 3490065))) (node (node (lf 1318945) (lf 85766202163216) (lf 990900775847395398) (lf 1318945)) (node (lf 59928551710789) (lf 15033172032) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657395039200723048) (lf 107764958036036) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3195205) (lf 801722103438393364) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3408207) (lf 8117414150532183326740) (lf 1597573)) (node (lf 56628540203047) (lf 13422362640) (lf 8707908153360427843666) (lf 56628540203047)) (node (lf 8781650092016033906830) (lf 8043708267617806041160) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389566579) (lf 945866978798223434) (lf 8389566579) (lf 8389566579))) (node (node (lf 42332338626571) (lf 3375481) (lf 9002902911963730853926) (lf 42332338626571)) (node (lf 7852154901) (lf 7600959361861928157208) (lf 7852154901) (lf 7852154901)) (node (lf 138003407855819) (lf 1008923971792142422) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599019) (lf 1098969576328445960) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838659603) (lf 10469531676) (lf 8560235103986494619698) (lf 5838659603)) (node (lf 9224227824150620029082) (lf 1116978477548535836) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925351) (lf 1044912086343999500) (lf 1925351) (lf 1925351)) (node (lf 1958079) (lf 1062977062656868360) (lf 1958079) (lf 1958079))) (node (node (lf 86322065875085) (lf 138549404860492) (lf 8707773033276978577468) (lf 86322065875085)) (node (lf 127008023109831) (lf 1008906378532192310) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255283307) (lf 891810589130145842) (lf 8255283307) (lf 8255283307)) (node (lf 3522847) (lf 8707754992490189996044) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3227993) (lf 9002902902068126203924) (lf 1409392645)) (node (lf 1342130966965346314) (lf 14630469648) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 120410953375891) (lf 9298167929425630068808) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147447) (lf 120952655151192) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301985295) (lf 3441023) (lf 9002839863767970807850) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 123155503644696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057693) (lf 93464864047112) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419804) (lf 1098976173398310920) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 48932092846101) (lf 100066497495094) (lf 8707709980683172020280) (lf 48932092846101)) (node (lf 16980091067) (lf 1008892085954936860) (lf 16980091067) (lf 16980091067)) (node (lf 893029) (lf 882786897200971796) (lf 893029) (lf 893029)) (node (lf 141304157634784) (lf 9002677717688710758412) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 8117288054694580748428) (lf 16913031292) (lf 8117459212916736180292) (lf 8117288054694580748428)) (node (lf 57729259970569) (lf 7896107285733515526202) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930667) (lf 882806688410271800) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359023) (lf 9003001976861882023948) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208351879) (lf 3473761) (lf 8707908119275567382548) (lf 11208351879)) (node (lf 25841409253391) (lf 9150287705672744402968) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804116066455) (lf 1008926169741606988) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077785) (lf 801717702841434120) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5570224147) (lf 10939269136) (lf 7305739413381651562546) (lf 5570224147)) (node (lf 4362543159) (lf 927827290380156956) (lf 4362543159) (lf 4362543159)) (node (lf 138553297944732) (lf 6376062984) (lf 138553297944732) (lf 138553297944732)) (node (lf 139104664527037) (lf 1062952873400696840) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 101165808427156) (lf 1116994973108994106) (lf 8560199078488010473528) (lf 101165808427156)) (node (lf 565315) (lf 13422362670) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 860285396503117862) (lf 7449927751) (lf 7449927751)) (node (lf 3211529) (lf 8707664920497642422284) (lf 3211529) (lf 3211529))) (node (node (lf 1319067) (lf 702645106632753168) (lf 1098986069003272260) (lf 1319067)) (node (lf 99740291179273090748661770) (lf 1117002666804314176) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584210991) (lf 909830485197799484) (lf 7584210991) (lf 7584210991)) (node (lf 3506491) (lf 6567806583544469602324) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2885787659) (lf 3195245) (lf 7231970444888118886438) (lf 2885787659)) (node (lf 133603213631667) (lf 8264961083723387158552) (lf 133603213631667) (lf 133603213631667)) (node (lf 12691900407449987498056) (lf 119861129461846) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 141303956185273) (lf 846758097832804360) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1946361877) (lf 89620398833688) (lf 882803389405626418) (lf 1946361877)) (node (lf 1531963) (lf 1008892084880932892) (lf 1531963) (lf 1531963)) (node (lf 15101304993) (lf 860290892316508172) (lf 15101304993) (lf 15101304993)) (node (lf 974959) (lf 1098987168514752520) (lf 974959) (lf 974959))) (node (node (lf 14698373275) (lf 109962102145096) (lf 7453367414664683094076) (lf 14698373275)) (node (lf 109964384813188) (lf 837769591349788726) (lf 109964384813188) (lf 109964384813188)) (node (lf 66528037642341) (lf 891817740988891178) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293461) (lf 8117414146134136815628) (lf 3293461) (lf 3293461))) (node (node (lf 6509830173) (lf 1008892084880637968) (lf 8560280150977884684358) (lf 6509830173)) (node (lf 59928551710733) (lf 1008923970718318656) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679251) (lf 1044942878508122180) (lf 7852679251) (lf 7852679251)) (node (lf 3342661) (lf 9002812830075578630164) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 7748461254658811691028) (lf 90117)) (node (lf 6509830161) (lf 12214255632) (lf 8707809069770579001418) (lf 6509830161)) (node (lf 12249124504285601153092) (lf 1135043453861691456) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16577896691) (lf 1098986069003329604) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403029131) (lf 3285391) (lf 7305793449980110340134) (lf 10403029131)) (node (lf 1089973376418857106) (lf 102264782405656) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 67626206978131) (lf 123159932829786) (lf 67626206978131) (lf 67626206978131)) (node (lf 1153058410315186360) (lf 81369766199304) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 702645114753925252) (lf 89620399128600) (lf 7453376416366379712562) (lf 702645114753925252)) (node (lf 94902964506261946789871642) (lf 7600959364060951412764) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 827459) (lf 891789698409218060) (lf 827459) (lf 827459)) (node (lf 2105591) (lf 1098989367538040840) (lf 2105591) (lf 2105591))) (node (node (lf 51131384569883) (lf 109962102440008) (lf 8707746011679214305340) (lf 51131384569883)) (node (lf 47834058006599) (lf 12214337590) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196226605860044872) (lf 990885382885965866) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3375389) (lf 7453367388276404027404) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204363) (lf 3195219) (lf 7748515297854340235284) (lf 1204363)) (node (lf 15503646887) (lf 117653516156944) (lf 1099005860212703320) (lf 15503646887)) (node (lf 1835214) (lf 123158724870216) (lf 1835214) (lf 1835214)) (node (lf 139104933028083) (lf 1044946171204460618) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9887797112474236461066) (lf 3187075) (lf 1098969576328855590) (lf 9887797112474236461066)) (node (lf 499733) (lf 9150485864056349065240) (lf 499733) (lf 499733)) (node (lf 9224371956933029609626) (lf 9298167939321234718810) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 1098971775351734280) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429659287) (lf 1116982328255512604) (lf 1098976173398622258) (lf 14429659287)) (node (lf 35738222026781) (lf 8265069172313467502620) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925283) (lf 860278798225293332) (lf 1925283) (lf 1925283)) (node (lf 8658067553) (lf 6567707499954620760076) (lf 8658067553) (lf 8658067553))) (node (node (lf 121508719730843) (lf 1135020366734786638) (lf 1044938474623008828) (lf 121508719730843)) (node (lf 8486466154191170060422) (lf 12214730806) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 97862910935090) (lf 16040960235) (lf 16040960235)) (node (lf 3309861) (lf 8560199054298754662412) (lf 3309861) (lf 3309861)))) (node (node (node (lf 565253) (lf 3391835) (lf 8707773011286746021908) (lf 565253)) (node (lf 1548459) (lf 981902372551442448) (lf 1548459) (lf 1548459)) (node (lf 1089990970752647314) (lf 1117005965339246668) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130791) (lf 134153237332056) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143082815497) (lf 10939293760) (lf 882798991359115306) (lf 18143082815497)) (node (lf 135802102669479) (lf 963853890657894424) (lf 135802102669479) (lf 135802102669479)) (node (lf 105181121531399715726917660) (lf 105015977410568) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 139105067245789) (lf 945857082320945160) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 84628054252200188107210772) (lf 100066497790006) (lf 8117450199120411656248) (lf 84628054252200188107210772)) (node (lf 516155) (lf 12214255662) (lf 516155) (lf 516155)) (node (lf 16443580645) (lf 945860935041040404) (lf 16443580645) (lf 16443580645)) (node (lf 3227907) (lf 7305658327697637818380) (lf 3227907) (lf 3227907))) (node (node (lf 270363) (lf 119857707090010) (lf 909834882774548548) (lf 270363)) (node (lf 15638012103) (lf 119859250413626) (lf 15638012103) (lf 15638012103)) (node (lf 13429734148749317144652) (lf 101161445818424) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3375413) (lf 6567788569145960087572) (lf 3375413) (lf 3375413)))) (node (node (node (lf 891803995751956615) (lf 3195235) (lf 6936777503711955402790) (lf 891803995751956615)) (node (lf 11142328850567594819598) (lf 963853888912736280) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798001593970114710) (lf 136347495825484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943288) (lf 909804095508938760) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10403094675) (lf 1597456) (lf 9002839868166017318962) (lf 10403094675)) (node (lf 66524279136281) (lf 100066027552796) (lf 66524279136281) (lf 66524279136281)) (node (lf 778319) (lf 129755190755336) (lf 778319) (lf 778319)) (node (lf 9445872513900345000124) (lf 107758045659144) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3959644179) (lf 13086851136) (lf 990893079266000952) (lf 3959644179)) (node (lf 1630403) (lf 13825065006) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 891817740720455718) (lf 16577798375) (lf 16577798375)) (node (lf 3195149) (lf 7453313345080875483148) (lf 3195149) (lf 3195149))) (node (node (lf 1269903) (lf 83567984181264) (lf 9003074065242245660740) (lf 1269903)) (node (lf 129206509461643) (lf 123151745384512) (lf 129206509461643) (lf 129206509461643)) (node (lf 131407344877774) (lf 1044938474623066172) (lf 131407344877774) (lf 131407344877774)) (node (lf 3408193) (lf 8560054943508725055508) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548871) (lf 3195211) (lf 8707691946493453205524) (lf 548871)) (node (lf 15100813465) (lf 5100797968) (lf 1098989367538155594) (lf 15100813465)) (node (lf 13893198023) (lf 981894675969966152) (lf 13893198023) (lf 13893198023)) (node (lf 16577880275) (lf 108858027212870) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624270987) (lf 3457393) (lf 8560172046994641551398) (lf 13624270987)) (node (lf 3825623061) (lf 963853888912883736) (lf 3825623061) (lf 3825623061)) (node (lf 104576584825608357357961242) (lf 15033303136) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615707) (lf 1098959680723648520) (lf 8389615707) (lf 8389615707))) (node (node (lf 85772108734596) (lf 1134996726496591896) (lf 8707755013380910923826) (lf 85772108734596)) (node (lf 103916399648939) (lf 8265042150715703230492) (lf 103916399648939) (lf 103916399648939)) (node (lf 942187) (lf 945860934504169484) (lf 942187) (lf 942187)) (node (lf 2056439) (lf 120952453791752) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569869) (lf 622659) (lf 8117459208518689669180) (lf 51131384569869)) (node (lf 98531217821732469624815622) (lf 1116992771199598646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257865) (lf 860290894866645042) (lf 15638257865) (lf 15638257865)) (node (lf 3490077) (lf 8560172032700990390284) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3342675) (lf 8707745989688981749780) (lf 1597587)) (node (lf 15637880999) (lf 138546787221520) (lf 9003074078436385194076) (lf 15637880999)) (node (lf 63227757748243) (lf 8043744296414825070664) (lf 63227757748243) (lf 63227757748243)) (node (lf 138555110105330) (lf 1098989367538212938) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 10537246853) (lf 3416479) (lf 6936777505910978658346) (lf 10537246853)) (node (lf 11363716799950966112276) (lf 963853888912982040) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 68725987057755) (lf 105012755791880) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 891810587452260360) (lf 2072701) (lf 2072701))) (node (node (lf 14429642887) (lf 1335342) (lf 9003056040948131495986) (lf 14429642887)) (node (lf 68723570860061) (lf 119857237147676) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 801722101760671764) (lf 1876069) (lf 1876069)) (node (lf 8658034753) (lf 7305577262904345001996) (lf 8658034753) (lf 8658034753))) (node (node (lf 121506840682637) (lf 15033983072) (lf 8707854098070271393852) (lf 121506840682637)) (node (lf 57729259987013) (lf 1116992771199991862) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 1062947375842844722) (lf 16040943819) (lf 16040943819)) (node (lf 3227943) (lf 8707809035685718540300) (lf 3227943) (lf 3227943)))) (node (node (node (lf 107762072780933) (lf 3277149) (lf 8707809040083765051412) (lf 107762072780933)) (node (lf 15906349227) (lf 123152819290128) (lf 15906349227) (lf 15906349227)) (node (lf 48934106488855) (lf 917580) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880247) (lf 1062977068226936936) (lf 16577880247) (lf 16577880247))) (node (node (lf 1224996691971784716) (lf 10939662403) (lf 1044928579018358826) (lf 1224996691971784716)) (node (lf 135801968320663) (lf 9150593950447406153752) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709890977949) (lf 108864469516296) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067049149) (lf 1062950674377408520) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 101715094462613) (lf 1135007172595253302) (lf 891813887195267128) (lf 101715094462613)) (node (lf 1564855) (lf 12482723886) (lf 1564855) (lf 1564855)) (node (lf 16443547845) (lf 990873288258060308) (lf 16443547845) (lf 16443547845)) (node (lf 3293443) (lf 6936777489418304241676) (lf 3293443) (lf 3293443))) (node (node (lf 221207) (lf 123156241973344) (lf 9002920942854914785348) (lf 221207)) (node (lf 50033081294923) (lf 138550948364346) (lf 50033081294923) (lf 50033081294923)) (node (lf 16980484331) (lf 1062954527768805432) (lf 16980484331) (lf 16980484331)) (node (lf 3424567) (lf 7305658332095684329492) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40133315338245) (lf 3342691) (lf 8560090982201348735014) (lf 40133315338245)) (node (lf 7717969971) (lf 1134990677302951960) (lf 7717969971) (lf 7717969971)) (node (lf 66526426882121) (lf 123159127523406) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955257345633878072) (lf 1044912086343319560) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14161207443) (lf 10939662352) (lf 846774592386596914) (lf 14161207443)) (node (lf 66524816023577) (lf 102265050841116) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827023) (lf 860268902083624972) (lf 1827023) (lf 1827023)) (node (lf 1056891) (lf 1098986069003108360) (lf 1056891) (lf 1056891))) (node (node (lf 10537361547) (lf 1597504) (lf 8560280143281303289912) (lf 10537361547)) (node (lf 11953940561512800755778) (lf 917550) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16577781959) (lf 1044940128051331110) (lf 16577781959) (lf 16577781959)) (node (lf 3375377) (lf 8707691942095406694412) (lf 3375377) (lf 3375377))) (node (node (lf 1564823) (lf 1116976278524854288) (lf 9002920943954426413126) (lf 1564823)) (node (lf 1053962173196812426) (lf 13825065024) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577380161132323242088) (lf 891820484734795844) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3522881) (lf 7305712375291212873748) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 7453331363877431509012) (lf 1138821)) (node (lf 19596607492) (lf 136347495432208) (lf 9003056054142271029322) (lf 19596607492)) (node (lf 13893165199) (lf 1135017065582264392) (lf 13893165199) (lf 13893165199)) (node (lf 16309182643) (lf 1062958370959122502) (lf 16309182643) (lf 16309182643))) (node (node (lf 7453250302387237781643) (lf 3178869) (lf 891803991590617126) (lf 7453250302387237781643)) (node (lf 7852236851) (lf 1116976278525181976) (lf 7852236851) (lf 7852236851)) (node (lf 121510733439131) (lf 16912449648) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255266875) (lf 882796790993436680) (lf 8255266875) (lf 8255266875))) (node (node (lf 3691192343) (lf 89620667269148) (lf 9002920932959310135346) (lf 3691192343)) (node (lf 138001260109979) (lf 963856087936237596) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990885) (lf 990896930777956364) (lf 1990885) (lf 1990885)) (node (lf 2023647) (lf 1044956066809085960) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736280076) (lf 123156241842252) (lf 909830484728037436) (lf 85837127663781805736280076)) (node (lf 113812943986823) (lf 8265042165009354391606) (lf 113812943986823) (lf 113812943986823)) (node (lf 16712016073) (lf 882803389875388466) (lf 16712016073) (lf 16712016073)) (node (lf 3440927) (lf 7748524300655548481548) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 8117459186528457113620) (lf 1409359877)) (node (lf 32438747488267) (lf 113257214492688) (lf 32438747488267) (lf 32438747488267)) (node (lf 12470512451469747699730) (lf 8265123239698251857992) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2023543) (lf 1062964968028889170) (lf 2023543) (lf 2023543))) (node (node (lf 1140973575) (lf 3359103) (lf 9002812842170206535722) (lf 1140973575)) (node (lf 65424633258023) (lf 113259898847256) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605853) (lf 105014500835336) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366077) (lf 990889780730806280) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 48929945346057) (lf 837769597188259894) (lf 846777890921480248) (lf 48929945346057)) (node (lf 8389107741) (lf 138548935098396) (lf 8389107741) (lf 8389107741)) (node (lf 860261) (lf 828743701672427540) (lf 860261) (lf 860261)) (node (lf 17249050873) (lf 8117234002149041668108) (lf 17249050873) (lf 17249050873))) (node (node (lf 121508719730837) (lf 16644333688) (lf 9003074060844199149628) (lf 121508719730837)) (node (lf 57729259986953) (lf 102262098100282) (lf 57729259986953) (lf 57729259986953)) (node (lf 15772246187) (lf 860290895269298232) (lf 15772246187) (lf 15772246187)) (node (lf 3244331) (lf 1098955282677694476) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617319431) (lf 3375457) (lf 1098959680724205588) (lf 2617319431)) (node (lf 1941645) (lf 702645109048705048) (lf 1941645) (lf 1941645)) (node (lf 103367511432038389123694614) (lf 1008923970718318668) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9150697582724241866934) (lf 1099008064269221996) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1543675923) (lf 13086605328) (lf 9003074050948594499626) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 9298275989428408090648) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123160135155868) (lf 115461539381256) (lf 123160135155868) (lf 123160135155868)) (node (lf 141304224653533) (lf 103359999082504) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 828750302635278484) (lf 12483584058) (lf 9002902921859335503928) (lf 828750302635278484)) (node (lf 96718788228421268288241696) (lf 136347495432238) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7986815079) (lf 1062930883168428052) (lf 7986815079) (lf 7986815079)) (node (lf 3482023) (lf 801717705391882252) (lf 3482023) (lf 3482023))) (node (node (lf 778263) (lf 136352529055856) (lf 990899676335767620) (lf 778263)) (node (lf 50033081278475) (lf 963880277192015936) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211051) (lf 882808887433527356) (lf 7584211051) (lf 7584211051)) (node (lf 3359035) (lf 8560036929110215540756) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740205143287027277828) (lf 3309929) (lf 828753596807315494) (lf 9740205143287027277828)) (node (lf 63225878470707) (lf 819738700165857304) (lf 63225878470707) (lf 63225878470707)) (node (lf 53332287234073) (lf 8043744299713359953998) (lf 53332287234073) (lf 53332287234073)) (node (lf 141303956283625) (lf 765693303332175880) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7748434236364146507923) (lf 878301993096364056) (lf 7305793456577180106802) (lf 7748434236364146507923)) (node (lf 136901614297241) (lf 900805692213428252) (lf 136901614297241) (lf 136901614297241)) (node (lf 12987084341976450695200) (lf 860285394758287372) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007735) (lf 990900775847247880) (lf 1007735) (lf 1007735))) (node (node (lf 14698111123) (lf 136350381572160) (lf 9003056044246666379320) (lf 14698111123)) (node (lf 11953940561512599404548) (lf 1117010363385823278) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1908841) (lf 860285396771553322) (lf 1908841) (lf 1908841)) (node (lf 3522833) (lf 7453331359479384997900) (lf 3522833) (lf 3522833))) (node (node (lf 2214830105) (lf 900805692213133328) (lf 1044943972181147718) (lf 2214830105)) (node (lf 42336231399437) (lf 917568) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657395039200706664) (lf 107758515585092) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3227973) (lf 8117369114535909539860) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 8560136008302017871892) (lf 1138823)) (node (lf 56628003266567) (lf 963880277192015888) (lf 1044956066809086040) (lf 56628003266567)) (node (lf 15101190345) (lf 8265069196502723313736) (lf 15101190345) (lf 15101190345)) (node (lf 8389599349) (lf 111063492919370) (lf 8389599349) (lf 8389599349))) (node (node (lf 15944059559941) (lf 3424633) (lf 8560199068592405823526) (lf 15944059559941)) (node (lf 499769) (lf 109961363914776) (lf 499769) (lf 499769)) (node (lf 120410684874907) (lf 9150593984532266614870) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 828755793682972680) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838921751) (lf 13087506460) (lf 9002956961756329164850) (lf 5838921751)) (node (lf 9224227824150619963546) (lf 1134992876326453276) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990887) (lf 1062954524816015372) (lf 1990887) (lf 1990887)) (node (lf 9445859000902036996286) (lf 1099005860212703240) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 103914386186389) (lf 13826023502) (lf 9002920938456868274236) (lf 103914386186389)) (node (lf 118211393151111) (lf 1116992771199696950) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742795) (lf 909832140035276850) (lf 7315742795) (lf 7315742795)) (node (lf 3178789) (lf 9002902897670079692812) (lf 3178789) (lf 3178789)))) (node (node (node (lf 106501) (lf 3277145) (lf 7748542319452104507412) (lf 106501)) (node (lf 12550758539) (lf 15033171984) (lf 12550758539) (lf 12550758539)) (node (lf 133605361344659) (lf 13825065036) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986896983) (lf 127556167467096) (lf 7986896983) (lf 7986896983))) (node (node (lf 13892706443) (lf 3473791) (lf 8560136020396645777450) (lf 13892706443)) (node (lf 93696104730989123407757334) (lf 10201464856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718491165) (lf 105015306240008) (lf 68725718491165) (lf 68725718491165)) (node (lf 114852675792889672658419772) (lf 846777889042399240) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 48930482233353) (lf 107214598144054) (lf 9002857885863061717048) (lf 48930482233353)) (node (lf 139100906021021) (lf 9150593952646429409308) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852564549) (lf 891817739512496148) (lf 7852564549) (lf 7852564549)) (node (lf 3162371) (lf 6567788564747913576460) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615939732) (lf 981902377450422358) (lf 8560181070686570725444) (lf 8117414157133615939732)) (node (lf 57730333745161) (lf 8265042167208377647162) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129722712141) (lf 909832140437930040) (lf 62129722712141) (lf 62129722712141)) (node (lf 3440943) (lf 8707908114877520871436) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13355835527) (lf 3490145) (lf 9003056024455457079316) (lf 13355835527)) (node (lf 61026049810471) (lf 819738698689396760) (lf 61026049810471) (lf 61026049810471)) (node (lf 1108007568553951430) (lf 1135026961187029068) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528306077753) (lf 828739301008310280) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570256915) (lf 10939367440) (lf 828760193877082162) (lf 5570256915)) (node (lf 3825655833) (lf 10469359644) (lf 3825655833) (lf 3825655833)) (node (lf 138553499295900) (lf 120959097602056) (lf 138553499295900) (lf 138553499295900)) (node (lf 139104664395965) (lf 1098981670956531720) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1269787) (lf 1135009371618508858) (lf 8707773031077955321912) (lf 1269787)) (node (lf 581699) (lf 622638) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 860288695038050342) (lf 7986798663) (lf 7986798663)) (node (lf 3227913) (lf 9002812825677532119052) (lf 3227913) (lf 3227913))) (node (node (lf 1319063) (lf 83565970915344) (lf 8560280149878373056580) (lf 1319063)) (node (lf 99740291233316286277107722) (lf 1135017065582231616) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449927727) (lf 105015977639996) (lf 7449927727) (lf 7449927727)) (node (lf 3522875) (lf 7231889370199221420052) (lf 3522875) (lf 3522875)))) (node (node (node (lf 5033271307) (lf 3244397) (lf 846767995316830246) (lf 5033271307)) (node (lf 133603213598867) (lf 819738702581776408) (lf 133603213598867) (lf 133603213598867)) (node (lf 12691792317210438467608) (lf 123159664394326) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1153058410315284712) (lf 882786895388639240) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10182728842672787832836) (lf 107212584878104) (lf 8117450195821876772914) (lf 10182728842672787832836)) (node (lf 33539064487979) (lf 85769423683612) (lf 33539064487979) (lf 33539064487979)) (node (lf 1153045214564941984) (lf 846753702135431180) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 974943) (lf 111056580591624) (lf 974943) (lf 974943))) (node (node (lf 8043618171440365453450) (lf 927851479636181059) (lf 7748515319844572790844) (lf 8043618171440365453450)) (node (lf 1026930679425286276) (lf 102266795671606) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642313) (lf 891806191083634730) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326229) (lf 8560136003903971360780) (lf 3326229) (lf 3326229))) (node (node (lf 2214797329) (lf 85769423388688) (lf 9003002008747719229510) (lf 2214797329)) (node (lf 59929625468997) (lf 1117012562409111616) (lf 59929625468997) (lf 59929625468997)) (node (lf 7986896979) (lf 1044942872669577284) (lf 7986896979) (lf 7986896979)) (node (lf 3162439) (lf 6936804515414115024916) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 828743701202665492) (lf 155653)) (node (lf 6510092321) (lf 1116992771199516688) (lf 990902974870650954) (lf 6510092321)) (node (lf 1695823) (lf 927851479636213832) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 909835982755938374) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476770955) (lf 3375473) (lf 7453367402570055188518) (lf 11476770955)) (node (lf 8929061901273685835922) (lf 900803493190172696) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626206978123) (lf 14630649946) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153058410180968632) (lf 990873288056143880) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 85772108734610) (lf 107212585173016) (lf 891810588660383794) (lf 85772108734610)) (node (lf 94905178124558541550665770) (lf 109961632350236) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 876647) (lf 909804095509356556) (lf 876647) (lf 876647)) (node (lf 2105583) (lf 115454627168264) (lf 2105583) (lf 2105583))) (node (node (lf 33537050976269) (lf 1117002669690388552) (lf 9002893916859104002108) (lf 33537050976269)) (node (lf 98531217821735768226848834) (lf 963870381587300406) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282196226605860028488) (lf 1062942977796333610) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3391773) (lf 7748515293456293724172) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335435) (lf 3227987) (lf 882786896731209748) (lf 1335435)) (node (lf 1035927981061849222) (lf 119852807847952) (lf 1099008059235991640) (lf 1035927981061849222)) (node (lf 15034073288) (lf 13422690376) (lf 15034073288) (lf 15034073288)) (node (lf 139104933028069) (lf 1062960575552520266) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9887797112474035109892) (lf 3219847) (lf 9003056034351061729318) (lf 9887797112474035109892)) (node (lf 958525) (lf 9298059816646293913624) (lf 958525) (lf 958525)) (node (lf 9224371956382669815962) (lf 9298276025712291807322) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 828760191729549320) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159251) (lf 1134996726765027356) (lf 8560280139982768406578) (lf 12282159251)) (node (lf 68723839311931) (lf 927827292662120476) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990851) (lf 747678908379611156) (lf 1990851) (lf 1990851)) (node (lf 8658067521) (lf 6789068428839538032652) (lf 8658067521) (lf 8658067521))) (node (node (lf 88521223348365) (lf 14362894422) (lf 1062952873400926268) (lf 88521223348365)) (node (lf 8486466157489704943750) (lf 136351656640566) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846266603) (lf 1044932977064665138) (lf 16846266603) (lf 16846266603)) (node (lf 3326245) (lf 8707773006888699510796) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000375941) (lf 3490139) (lf 9002920916466635718676) (lf 10000375941)) (node (lf 1400973) (lf 1008923970718318608) (lf 1400973) (lf 1400973)) (node (lf 1761367) (lf 14362001484) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 1044956066809110620) (lf 16712130775) (lf 16712130775))) (node (node (lf 10035172900632860393480) (lf 10939367491) (lf 8560172049193664806954) (lf 10035172900632860393480)) (node (lf 135802102669463) (lf 9150548914451132366872) (lf 135802102669463) (lf 135802102669463)) (node (lf 12839492372788972978204) (lf 103360468844552) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 139105067245757) (lf 101160975794184) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 84628054252196339615170568) (lf 107214598438966) (lf 8560172056890246201400) (lf 84628054252196339615170568)) (node (lf 516151) (lf 1116992771199516718) (lf 516151) (lf 516151)) (node (lf 15638241477) (lf 945837291984273428) (lf 15638241477) (lf 15638241477)) (node (lf 3252619) (lf 747674509863337996) (lf 3252619) (lf 3252619))) (node (node (lf 270359) (lf 1117012565295038554) (lf 8117477227315245695044) (lf 270359)) (node (lf 15638012101) (lf 123157785346106) (lf 15638012101) (lf 15638012101)) (node (lf 13429788193594314408012) (lf 990896933730746424) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3424565) (lf 6789149498030877360148) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13745036271623) (lf 3228003) (lf 7231925408891845099558) (lf 13745036271623)) (node (lf 1466419) (lf 1008889885857529880) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 1135043453861691468) (lf 53332287348809) (lf 53332287348809)) (node (lf 113643749955258445950812216) (lf 945832893064773640) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12013707411) (lf 117658683621392) (lf 7231970451485188653106) (lf 12013707411)) (node (lf 4362543129) (lf 9150404801462079504412) (lf 4362543129) (lf 4362543129)) (node (lf 1843423) (lf 129749620613128) (lf 1843423) (lf 1843423)) (node (lf 9445872513899808129212) (lf 990899676335603720) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6107389979) (lf 113260637044800) (lf 1044936275599753272) (lf 6107389979)) (node (lf 1663171) (lf 14362001454) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 909832139229970470) (lf 15638257863) (lf 15638257863)) (node (lf 3244301) (lf 828739303156154380) (lf 3244301) (lf 3244301))) (node (node (lf 1564827) (lf 10200743952) (lf 909835982286176326) (lf 1564827)) (node (lf 1053962173398212802) (lf 7516815424) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129856946281) (lf 1062952873400983612) (lf 62129856946281) (lf 62129856946281)) (node (lf 3440961) (lf 6789203541226405904404) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155659) (lf 3244363) (lf 9002839851673342902292) (lf 155659)) (node (lf 1368227) (lf 524304) (lf 8560280153176907939914) (lf 1368227)) (node (lf 16040714443) (lf 1008916274136842312) (lf 16040714443) (lf 16040714443)) (node (lf 16577880243) (lf 990900776048754758) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476885643) (lf 3482023) (lf 8707745999584586399782) (lf 11476885643)) (node (lf 7852204083) (lf 981868287690801176) (lf 7852204083) (lf 7852204083)) (node (lf 104576584825608357357895706) (lf 136354475212896) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615675) (lf 801731996492808200) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237015) (lf 819744752848519196) (lf 9002902918560800620594) (lf 1237015)) (node (lf 103916399648923) (lf 9150485866255372320796) (lf 103916399648923) (lf 103916399648923)) (node (lf 13060808272824844976194) (lf 945832893937762316) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2056431) (lf 127550328864776) (lf 2056431) (lf 2056431))) (node (node (lf 85835946946058649289785356) (lf 1597516) (lf 8560181066288524214332) (lf 85835946946058649289785356)) (node (lf 98531217821735768159698950) (lf 1135007169977516086) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835899593) (lf 846774592856358962) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522845) (lf 8707745985290935238668) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 9002893894868871446548) (lf 7158066364012550996100)) (node (lf 1908921) (lf 13825064976) (lf 9003074085033454960744) (lf 1908921)) (node (lf 63228026183699) (lf 8265105225299742343240) (lf 63228026183699) (lf 63228026183699)) (node (lf 136355885498596) (lf 115455096979538) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 85771370446980) (lf 3473789) (lf 7231925411090868355114) (lf 85771370446980)) (node (lf 1499191) (lf 1008889885857775640) (lf 1499191) (lf 1499191)) (node (lf 53332555816989) (lf 76972189384712) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732019293) (lf 909824986230177800) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14429905047) (lf 548910) (lf 9003074055346641010738) (lf 14429905047)) (node (lf 4362575901) (lf 123155772080156) (lf 4362575901) (lf 4362575901)) (node (lf 7315726437) (lf 860285395295158292) (lf 7315726437) (lf 7315726437)) (node (lf 8657969249) (lf 7453151215494289850380) (lf 8657969249) (lf 8657969249))) (node (node (lf 121508719763613) (lf 1335408) (lf 9003002003250161090620) (lf 121508719763613)) (node (lf 40136939708425) (lf 900822184887844922) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 1098976173398417458) (lf 16040943787) (lf 16040943787)) (node (lf 3309863) (lf 990868890010189836) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3293533) (lf 990873288056700948) (lf 1105927)) (node (lf 15906201741) (lf 1117015860944044048) (lf 15906201741) (lf 15906201741)) (node (lf 65426781003847) (lf 16643981388) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781975) (lf 1062977062656868447) (lf 16577781975) (lf 16577781975))) (node (node (lf 1224996691971784712) (lf 136350381572163) (lf 1098971775352111146) (lf 1224996691971784712)) (node (lf 7010591510958326464662) (lf 9298167903037351002136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103053766813) (lf 108858027065352) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719085) (lf 1098979471933243400) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 101715631349909) (lf 102265520652346) (lf 8117459206319666413624) (lf 101715631349909)) (node (lf 70922862567481) (lf 109955995140142) (lf 70922862567481) (lf 70922862567481)) (node (lf 1099008067021611204) (lf 1044940126843371540) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3318163) (lf 7231925394598193938444) (lf 3318163) (lf 3318163))) (node (node (lf 221199) (lf 123158389456992) (lf 8560235113882099269700) (lf 221199)) (node (lf 58829174317131) (lf 109956263641152) (lf 58829174317131) (lf 58829174317131)) (node (lf 16980484325) (lf 1062950674377728056) (lf 16980484325) (lf 16980484325)) (node (lf 3506487) (lf 7748380189865518874644) (lf 3506487) (lf 3506487)))) (node (node (node (lf 40133852274697) (lf 3178857) (lf 8707664934791293583398) (lf 40133852274697)) (node (lf 3959840787) (lf 6863008534118911098904) (lf 3959840787) (lf 3959840787)) (node (lf 48934106505241) (lf 13825343566) (lf 48934106505241) (lf 48934106505241)) (node (lf 136905775554793) (lf 1062926485121237000) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013756563) (lf 13087146000) (lf 8117414167024857743410) (lf 12013756563)) (node (lf 11511308769138242404376) (lf 8264979100320919928860) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1843297) (lf 666609717040283660) (lf 1843297) (lf 1843297)) (node (lf 1056887) (lf 909835981346619400) (lf 1056887) (lf 1056887))) (node (node (lf 12550643867) (lf 119857706909760) (lf 8707854095871248138296) (lf 12550643867)) (node (lf 11953832472922519257092) (lf 16643981358) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16577781927) (lf 1062954526560845862) (lf 16577781927) (lf 16577781927)) (node (lf 3440913) (lf 9002839847275296391180) (lf 3440913) (lf 3440913))) (node (node (lf 1564815) (lf 1134990677302771728) (lf 945864779305205830) (lf 1564815)) (node (lf 8634058124478159274122) (lf 14362001472) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657386792662171752) (lf 909834883244310596) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3547567) (lf 7453286327881157722132) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 7748479269057321205780) (lf 1204357)) (node (lf 1368103) (lf 109956263641104) (lf 9003074068540780544074) (lf 1368103)) (node (lf 16040714383) (lf 113263120072776) (lf 16040714383) (lf 16040714383)) (node (lf 2007157) (lf 1098987173548294214) (lf 2007157) (lf 2007157))) (node (node (lf 1155085) (lf 3277173) (lf 8560181054193896308774) (lf 1155085)) (node (lf 417813) (lf 1134990677303099416) (lf 417813) (lf 417813)) (node (lf 138003542139083) (lf 138555109113976) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 91265370996744) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838675991) (lf 927831143905607708) (lf 945853784188928050) (lf 5838675991)) (node (lf 7010609527555859234970) (lf 1008892084881031196) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876163) (lf 990868890211549196) (lf 1876163) (lf 1876163)) (node (lf 2023615) (lf 1062970465587003400) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663780156267462668) (lf 136350381572172) (lf 8117477222917199183932) (lf 85837127663780156267462668)) (node (lf 127008023060679) (lf 9150485880549023481910) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117020816129425608) (lf 1004410480989077554) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473695) (lf 891789697939456012) (lf 3473695) (lf 3473695)))) (node (node (node (lf 73733) (lf 3178841) (lf 8560181044298291658772) (lf 73733)) (node (lf 58827831894059) (lf 1135020364117164048) (lf 58827831894059) (lf 58827831894059)) (node (lf 12470512453668770955282) (lf 9150566955237920948296) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121147507) (lf 1098993770618060882) (lf 8121147507) (lf 8121147507))) (node (node (lf 3154255887) (lf 3383707) (lf 7231952432688632627242) (lf 3154255887)) (node (lf 65424633159703) (lf 117657945423896) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725987057741) (lf 91265840758792) (lf 68725987057741) (lf 68725987057741)) (node (lf 68727329235005) (lf 1044932977064558600) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 31337759285257) (lf 100066497396790) (lf 8117414170323392626744) (lf 31337759285257)) (node (lf 11658900736126696767516) (lf 8043744272225569259548) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 7852630117) (lf 860290892853379092) (lf 7852630117) (lf 7852630117)) (node (lf 17249050849) (lf 8559955859918876213260) (lf 17249050849) (lf 17249050849))) (node (node (lf 121508719730829) (lf 16644595832) (lf 7453376426261984362564) (lf 121508719730829)) (node (lf 57730333745221) (lf 900822185156345914) (lf 57730333745221) (lf 57730333745221)) (node (lf 9224444023324234301610) (lf 846777891391242296) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309867) (lf 8560280119092047478796) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764803079) (lf 3408225) (lf 8560280123490093989908) (lf 4764803079)) (node (lf 15906349197) (lf 85772107743256) (lf 15906349197) (lf 15906349197)) (node (lf 135804116164807) (lf 117655261069388) (lf 135804116164807) (lf 135804116164807)) (node (lf 2039929) (lf 1099008059235991647) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 100066497314832) (lf 6936804531906789441586) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 85766202310684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232520860) (lf 115455096930312) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224522429) (lf 990895278289027080) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 101165338640532) (lf 13087752250) (lf 909828285704781880) (lf 101165338640532)) (node (lf 11806492703664705601568) (lf 109956263641134) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274567) (lf 1098983322371915796) (lf 7047274567) (lf 7047274567)) (node (lf 3383707) (lf 8117369110137863028748) (lf 3383707) (lf 3383707))) (node (node (lf 778255) (lf 138549404860528) (lf 1044942872669519940) (lf 778255)) (node (lf 99740291233317385855918146) (lf 981894675969933376) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584211047) (lf 891817742196850748) (lf 7584211047) (lf 7584211047)) (node (lf 3391803) (lf 8707610881700160389140) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1138699) (lf 3342697) (lf 8707691956389057855526) (lf 1138699)) (node (lf 63225878437907) (lf 100065759117336) (lf 63225878437907) (lf 63225878437907)) (node (lf 66526963769369) (lf 981897975981359182) (lf 66526963769369) (lf 66526963769369)) (node (lf 141303956283577) (lf 801722100888010760) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1220629) (lf 89620398735384) (lf 7453367409167124955186) (lf 1220629)) (node (lf 16711622809) (lf 85767007764508) (lf 16711622809) (lf 16711622809)) (node (lf 12987084341976450662432) (lf 801717705861644300) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1007727) (lf 1044943972181000200) (lf 1007727) (lf 1007727))) (node (node (lf 12550627467) (lf 136352529055808) (lf 9003074058645175894072) (lf 12550627467)) (node (lf 125907571875973) (lf 1117015860944044078) (lf 125907571875973) (lf 125907571875973)) (node (lf 66528037642343) (lf 882810541734133802) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391763) (lf 7748479264659274694668) (lf 3391763) (lf 3391763))) (node (node (lf 2214830097) (lf 85767007469584) (lf 1062958370959065158) (lf 2214830097)) (node (lf 59929625469003) (lf 16643981376) (lf 59929625469003) (lf 59929625469003)) (node (lf 1990771) (lf 990899682979577924) (lf 1990771) (lf 1990771)) (node (lf 3260741) (lf 8560090972305744085012) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204359) (lf 3490127) (lf 8707709960891962720276) (lf 1204359)) (node (lf 1324114368627269638) (lf 981894675969933328) (lf 1062970465587003480) (lf 1324114368627269638)) (node (lf 15034073288) (lf 927851481917931592) (lf 15034073288) (lf 15034073288)) (node (lf 8121131109) (lf 111057050468426) (lf 8121131109) (lf 8121131109))) (node (node (lf 42332338626565) (lf 3449251) (lf 9002920926362240368678) (lf 42332338626565)) (node (lf 466965) (lf 7896107267041817853976) (lf 466965) (lf 466965)) (node (lf 9224371956933029675210) (lf 9298167937122211463254) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980598971) (lf 882798990016725000) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893331) (lf 981874339434151964) (lf 990889780731117618) (lf 10268893331)) (node (lf 9224227823600260169882) (lf 113260167282716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 1062926485121916940) (lf 1892547) (lf 1892547)) (node (lf 2105473) (lf 1099008059235991560) (lf 2105473) (lf 2105473))) (node (node (lf 121506572230805) (lf 981897979403911246) (lf 8560235109484052758588) (lf 121506572230805)) (node (lf 8486466157489772093634) (lf 117659958689846) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315742763) (lf 909824987639660594) (lf 7315742763) (lf 7315742763)) (node (lf 3195173) (lf 7748542315054057996300) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3293529) (lf 909808494495481876) (lf 4630618117)) (node (lf 15772115115) (lf 917520) (lf 15772115115) (lf 15772115115)) (node (lf 1089990970954113218) (lf 963883575726948428) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986896951) (lf 127550328922200) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892706439) (lf 3506559) (lf 9002857878166480322602) (lf 13892706439)) (node (lf 101717107957927) (lf 136349643374616) (lf 101717107957927) (lf 101717107957927)) (node (lf 12839492374438441861196) (lf 97862910623752) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 114852675792889672658288700) (lf 882806686598234120) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 48932092846089) (lf 13087719478) (lf 7305793459875714990136) (lf 48932092846089)) (node (lf 16980091037) (lf 9298167905236374257692) (lf 16980091037) (lf 16980091037)) (node (lf 958565) (lf 891794096455729172) (lf 958565) (lf 958565)) (node (lf 3187075) (lf 6789149493632830849036) (lf 3187075) (lf 3187075))) (node (node (lf 8117414157133615939724) (lf 117658683834454) (lf 8707755023276515573828) (lf 8117414157133615939724)) (node (lf 12101532526851584983048) (lf 9298059835337991585850) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 68727060930661) (lf 909828286174543928) (lf 68727060930661) (lf 68727060930661)) (node (lf 3457327) (lf 9003056020057410568204) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 9003074038853966594068) (lf 11208417415)) (node (lf 11142112669538808283150) (lf 83567179055128) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 999917328870719638) (lf 123152819290188) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528305946681) (lf 846753699786227720) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5570453523) (lf 13086851088) (lf 8117396152626348228658) (lf 5570453523)) (node (lf 8120639543) (lf 819740898383806492) (lf 8120639543) (lf 8120639543)) (node (lf 794719) (lf 120952655151112) (lf 794719) (lf 794719)) (node (lf 139104127525053) (lf 891820483057057800) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1946378259) (lf 109962102112320) (lf 9002920936257845018680) (lf 1946378259)) (node (lf 614467) (lf 123151745384494) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 860290894061338662) (lf 7986798631) (lf 7986798631)) (node (lf 3293449) (lf 6936804511016068513804) (lf 3293449) (lf 3293449))) (node (node (lf 1319055) (lf 819738698689216528) (lf 8707854102468317904964) (lf 1319055)) (node (lf 99740291233317385788735498) (lf 622656) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 103360469073980) (lf 7449731119) (lf 7449731119)) (node (lf 3277117) (lf 7453250299084138692628) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2885902347) (lf 3260781) (lf 8560136018197622521894) (lf 2885902347)) (node (lf 837769598262853778) (lf 9150404799263056248856) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12691900407449987383320) (lf 14362214486) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 9445854497302812360888) (lf 891794094777597960) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 86321931657363) (lf 13087473688) (lf 8560172053591711318066) (lf 86321931657363)) (node (lf 32439015923739) (lf 1116978477548437532) (lf 32439015923739) (lf 32439015923739)) (node (lf 843877) (lf 882810539720867852) (lf 843877) (lf 843877)) (node (lf 909407) (lf 990902974870536200) (lf 909407) (lf 909407))) (node (node (lf 1286173) (lf 13423108168) (lf 882808886963765308) (lf 1286173)) (node (lf 1026930679425286276) (lf 8043618185729653817398) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807751488355205487820872) (lf 909820589593149482) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3424537) (lf 8707709956493916209164) (lf 3424537) (lf 3424537))) (node (node (lf 4362346521) (lf 4295344144) (lf 8707908146763358076998) (lf 4362346521)) (node (lf 51132458639373) (lf 123152819290176) (lf 51132458639373) (lf 51132458639373)) (node (lf 7986896947) (lf 1062957277017636932) (lf 7986896947) (lf 7986896947)) (node (lf 3211591) (lf 7231952420594004721684) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90119) (lf 3424585) (lf 8117396136133673811988) (lf 90119)) (node (lf 10805813401) (lf 12482723856) (lf 1044946171204403274) (lf 10805813401)) (node (lf 12322920488879339945998) (lf 13422395464) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443662547) (lf 945864786217418822) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624254603) (lf 3408241) (lf 882796792335859750) (lf 13624254603)) (node (lf 4094107699) (lf 83567984508952) (lf 4094107699) (lf 4094107699)) (node (lf 51133398212635) (lf 136354072559706) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056315) (lf 1044916484389896200) (lf 2056315) (lf 2056315))) (node (node (lf 83572884127876) (lf 1116982327987077144) (lf 8117459203021131530290) (lf 83572884127876)) (node (lf 94905178124558541550665754) (lf 7896107269240841109532) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942183) (lf 909832137485139980) (lf 942183) (lf 942183)) (node (lf 2105567) (lf 1044950569250865160) (lf 2105567) (lf 2105567))) (node (node (lf 51129237020685) (lf 113260637044812) (lf 7453376421863937851452) (lf 51129237020685)) (node (lf 98530627489893313900199942) (lf 1008906378532094006) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835915977) (lf 1098983323848310826) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440925) (lf 882782498684698636) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597579) (lf 3277139) (lf 8117450179329202356244) (lf 1597579)) (node (lf 1515687) (lf 123151745384464) (lf 8707908158857985982556) (lf 1515687)) (node (lf 1835208) (lf 136352864600136) (lf 1835208) (lf 1835208)) (node (lf 1135043461982863588) (lf 1062960569982378058) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9887797112474236461060) (lf 3375485) (lf 9003074048749571244070) (lf 9887797112474236461060)) (node (lf 7852236821) (lf 927825091357147160) (lf 7852236821) (lf 7852236821)) (node (lf 1810525) (lf 1117015860944175200) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 846774590507466760) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642899) (lf 107214597963822) (lf 9003001997752602951730) (lf 14429642899)) (node (lf 4094124061) (lf 9298086840443081441308) (lf 4094124061) (lf 4094124061)) (node (lf 1990819) (lf 860280997248581652) (lf 1990819) (lf 1990819)) (node (lf 8658034801) (lf 6936642381429482881036) (lf 8658034801) (lf 8658034801))) (node (node (lf 103914654638229) (lf 14631329882) (lf 1098981670956761148) (lf 103914654638229)) (node (lf 1646665) (lf 138550679928886) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 1044940128856637490) (lf 15906726091) (lf 15906726091)) (node (lf 3162407) (lf 9002920912068589207564) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3178845) (lf 945837291514511380) (lf 13221601413)) (node (lf 1941675) (lf 1008926169741606928) (lf 1941675) (lf 1941675)) (node (lf 48934106587207) (lf 14630469708) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130743) (lf 1062970471157170268) (lf 16712130743) (lf 16712130743))) (node (node (lf 10035172900632860393480) (lf 113260637044803) (lf 9002893906963499352106) (lf 10035172900632860393480)) (node (lf 100617327796375) (lf 9298122867041077215256) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839492374438441746460) (lf 107764957872136) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 139105067180253) (lf 990893079265738760) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 84628054252200188107210760) (lf 1116992774085738550) (lf 8707746009480191049784) (lf 84628054252200188107210760)) (node (lf 516143) (lf 102258876825646) (lf 516143) (lf 516143)) (node (lf 16443613413) (lf 105013293285396) (lf 16443613413) (lf 16443613413)) (node (lf 3260675) (lf 9002758782482003574796) (lf 3260675) (lf 3260675))) (node (node (lf 270351) (lf 1117012567442522202) (lf 8560199085085080240196) (lf 270351)) (node (lf 127556839325892) (lf 12483166266) (lf 127556839325892) (lf 127556839325892)) (node (lf 13429788191944845590604) (lf 1044940129259290680) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3359031) (lf 6936723450620822208532) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40133315338247) (lf 3260771) (lf 7305712385186817523750) (lf 40133315338247)) (node (lf 3959873587) (lf 83570400280600) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769431) (lf 117661569302606) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643491687329514818043960) (lf 76971719622664) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14161191059) (lf 119857706909712) (lf 7305757427780161077298) (lf 14161191059)) (node (lf 8120705081) (lf 837755296893321244) (lf 8120705081) (lf 8120705081)) (node (lf 1827035) (lf 134153237331976) (lf 1827035) (lf 1827035)) (node (lf 9335178535360133824700) (lf 1044942872669356040) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 85232590957988797898440714) (lf 1335360) (lf 1062950674377670712) (lf 85232590957988797898440714)) (node (lf 1728707) (lf 14630469678) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 105014501244966) (lf 16040911047) (lf 16040911047)) (node (lf 3293453) (lf 8117396131735627300876) (lf 3293453) (lf 3293453))) (node (node (lf 1826971) (lf 1008889885857349648) (lf 8560199086184591867974) (lf 1826971)) (node (lf 981897982089117834) (lf 136347495530560) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 70926084186217) (lf 1098981670956818492) (lf 70926084186217) (lf 70926084186217)) (node (lf 3473729) (lf 6936777493816350752788) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 9518817189505810874372) (lf 3260747) (lf 7231970434992514236436) (lf 9518817189505810874372)) (node (lf 1400995) (lf 123151745286160) (lf 8707854105766852788298) (lf 1400995)) (node (lf 13893197967) (lf 109958679593032) (lf 13893197967) (lf 13893197967)) (node (lf 16846315731) (lf 1044943978019749958) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624369291) (lf 3506545) (lf 9002893904764476096550) (lf 13624369291)) (node (lf 499763) (lf 1008889885857677336) (lf 499763) (lf 499763)) (node (lf 121510733439179) (lf 138553498501216) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255332443) (lf 828753594659684360) (lf 8255332443) (lf 8255332443))) (node (node (lf 1677910035) (lf 878304192388087836) (lf 909824987169898546) (lf 1677910035)) (node (lf 138001394393267) (lf 9298059818845317169180) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892581) (lf 105012756414476) (lf 1892581) (lf 1892581)) (node (lf 2056383) (lf 129749620555784) (lf 2056383) (lf 2056383))) (node (node (lf 85837127537679366701088780) (lf 119857706909772) (lf 9002902924058358759484) (lf 85837127537679366701088780)) (node (lf 118211393167559) (lf 900819986133090358) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712016101) (lf 882803388063408178) (lf 16712016101) (lf 16712016101)) (node (lf 3359007) (lf 9002893890470824935436) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1089541) (lf 3424599) (lf 7453376399873705295892) (lf 1089541)) (node (lf 15570763942) (lf 963883575726948368) (lf 15570763942) (lf 15570763942)) (node (lf 12470512453668972421186) (lf 9150548940839411433544) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 138554908754148) (lf 1044950575089516626) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1171471) (lf 3506557) (lf 801734198066298922) (lf 1171471)) (node (lf 31339772796967) (lf 83570400526360) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605901) (lf 105013292728328) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727732019261) (lf 945853783786012680) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 7896026202252887867526) (lf 1597486) (lf 7231970454783723536440) (lf 7896026202252887867526)) (node (lf 8389140541) (lf 10469900316) (lf 8389140541) (lf 8389140541)) (node (lf 7852597349) (lf 801722103908155412) (lf 7852597349) (lf 7852597349)) (node (lf 8657969217) (lf 7748299120674179547148) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914386137229) (lf 917571) (lf 8707908141265799938108) (lf 103914386137229)) (node (lf 57730333745223) (lf 12482773050) (lf 57730333745223) (lf 57730333745223)) (node (lf 16846250187) (lf 1098983324385181746) (lf 16846250187) (lf 16846250187)) (node (lf 3326247) (lf 1044912086343942156) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1006706695) (lf 3342685) (lf 1044916484390453268) (lf 1006706695)) (node (lf 1548429) (lf 1135030259721961488) (lf 1548429) (lf 1548429)) (node (lf 103367511432038939215151126) (lf 16912449612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 1099005865245966440) (lf 16577781943) (lf 16577781943))) (node (node (lf 1224996691971768328) (lf 89620398407696) (lf 9003001993354556440618) (lf 1224996691971768328)) (node (lf 9076653869361651925158) (lf 1116976278525575192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218653) (lf 111063492804616) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224719069) (lf 882808885621522440) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 828750302635278484) (lf 102265520750650) (lf 8560181064089500958776) (lf 828750302635278484)) (node (lf 11806208975238779568160) (lf 5100797998) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892455) (lf 1044916484390510612) (lf 1892455) (lf 1892455)) (node (lf 3326211) (lf 7305712370893166362636) (lf 3326211) (lf 3326211))) (node (node (lf 778267) (lf 1135030262339436640) (lf 8707809066472044118084) (lf 778267)) (node (lf 58829979623499) (lf 927851479636181056) (lf 58829979623499) (lf 58829979623499)) (node (lf 138554371817700) (lf 1098983324787834936) (lf 138554371817700) (lf 138554371817700)) (node (lf 3522871) (lf 747678907909849108) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740205138888510980100) (lf 3211625) (lf 9002812839971183280166) (lf 9740205138888510980100)) (node (lf 7718002739) (lf 819738699360550936) (lf 7718002739) (lf 7718002739)) (node (lf 66526426882073) (lf 136353267253326) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905775554745) (lf 1098955282677071880) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161240211) (lf 136350381572112) (lf 8560136024794692288562) (lf 14161240211)) (node (lf 12416639129) (lf 837755300114546716) (lf 12416639129) (lf 12416639129)) (node (lf 12987084341976450695256) (lf 860278797688422412) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1056879) (lf 945864778902454280) (lf 1056879) (lf 1056879))) (node (node (lf 14698127515) (lf 123156241842240) (lf 9003002001051137835064) (lf 14698127515)) (node (lf 97926681079912863791333380) (lf 16912449582) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 1098983323579875366) (lf 15503777959) (lf 15503777959)) (node (lf 3457297) (lf 7231970430594467725324) (lf 3457297) (lf 3457297))) (node (node (lf 8191210140627507527822) (lf 837755296490422288) (lf 8560235114981610897478) (lf 8191210140627507527822)) (node (lf 51132458688581) (lf 14630469696) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657395039200723052) (lf 945863680263340100) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3178821) (lf 7748434233061047418900) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 846758099712180244) (lf 1335429)) (node (lf 30239724199943) (lf 927851479636181008) (lf 1044950569250914386) (lf 30239724199943)) (node (lf 131405532717255) (lf 7896134315027861192776) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121131123) (lf 1098987168514957382) (lf 8121131123) (lf 8121131123))) (node (node (lf 15944059559947) (lf 3252619) (lf 8707755006783841157158) (lf 15944059559947)) (node (lf 958515) (lf 900803493458673688) (lf 958515) (lf 958515)) (node (lf 121510733373595) (lf 8265123247394833252438) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599027) (lf 1062940778772611080) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691175955) (lf 10940022812) (lf 8117513246216660074546) (lf 3691175955)) (node (lf 9224227824150620029098) (lf 85769423781916) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876131) (lf 1044940126306500620) (lf 1876131) (lf 1876131)) (node (lf 1958111) (lf 1098999263142838280) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736230924) (lf 136352529055820) (lf 8560199080687033729084) (lf 85837127663781805736230924)) (node (lf 118210990497927) (lf 12214435894) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925227) (lf 891817741525762098) (lf 1925227) (lf 1925227)) (node (lf 3490079) (lf 8560181039900245147660) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3211609) (lf 8707754996888236507156) (lf 4630585349)) (node (lf 1342130966160039946) (lf 14362001424) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 102158438020456222074355730) (lf 9150593976835685220424) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147479) (lf 120959097602136) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301739535) (lf 3408255) (lf 828755795830571050) (lf 5301739535)) (node (lf 93696104730989123407855654) (lf 119856968712216) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332555702301) (lf 105014769303560) (lf 53332555702301) (lf 53332555702301)) (node (lf 68726792364093) (lf 1062947375842476040) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 48929945329673) (lf 107214598045750) (lf 8560136028093227171896) (lf 48929945329673)) (node (lf 12685107357) (lf 8265105201110486532124) (lf 12685107357) (lf 12685107357)) (node (lf 7315693637) (lf 882810540257738772) (lf 7315693637) (lf 7315693637)) (node (lf 17249018081) (lf 8707529812508821061644) (lf 17249018081) (lf 17249018081))) (node (node (lf 6936696433977169445004) (lf 16912769148) (lf 891820484265033796) (lf 6936696433977169445004)) (node (lf 48933166948361) (lf 109963645616186) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941613) (lf 882810542673657912) (lf 1941613) (lf 1941613)) (node (lf 3326251) (lf 8707854071681992327180) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4765048839) (lf 3440993) (lf 8707854076080038838292) (lf 4765048839)) (node (lf 129754989936780) (lf 8264843990133075312664) (lf 129754989936780) (lf 129754989936780)) (node (lf 118211661586583) (lf 1117010363385823308) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440295513) (lf 666609712007053320) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5570207763) (lf 102265520603152) (lf 7231952437086679138354) (lf 5570207763)) (node (lf 1515577) (lf 85767007617052) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520860) (lf 12818513928) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139104664527069) (lf 1044938474622779400) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 101165808427158) (lf 102265521045562) (lf 8117477220718175928376) (lf 101165808427158)) (node (lf 11806492703664705568800) (lf 927851479636181038) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274535) (lf 860280998456541222) (lf 7047274535) (lf 7047274535)) (node (lf 3178761) (lf 8560090967907697573900) (lf 3178761) (lf 3178761))) (node (node (lf 86441664369572614215221262) (lf 1135043456478969976) (lf 1062957271447437380) (lf 86441664369572614215221262)) (node (lf 99739700883462732043010058) (lf 1008916274136809536) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211023) (lf 891816086688284732) (lf 7584211023) (lf 7584211023)) (node (lf 3440955) (lf 9002758786880050085908) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1812045835) (lf 3178861) (lf 9002839861568947552294) (lf 1812045835)) (node (lf 102816619585683) (lf 7896026202248525037592) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526426767385) (lf 9298140911126400680014) (lf 66526426767385) (lf 66526426767385)) (node (lf 136905641238713) (lf 828743699054886920) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1946329107) (lf 107212584779800) (lf 7748515314347014651954) (lf 1946329107)) (node (lf 136351858475160) (lf 10469507100) (lf 136351858475160) (lf 136351858475160)) (node (lf 17248821469) (lf 860288693293219852) (lf 17248821469) (lf 17248821469)) (node (lf 1007711) (lf 1062958370958917640) (lf 1007711) (lf 1007711))) (node (node (lf 14698111115) (lf 138549404860480) (lf 7305793462074738245692) (lf 14698111115)) (node (lf 125357748953282) (lf 1135043453861691438) (lf 125357748953282) (lf 125357748953282)) (node (lf 62129454243913) (lf 882798991828877354) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195157) (lf 846753701665669132) (lf 3195157) (lf 3195157))) (node (node (lf 4362346525) (lf 10469212176) (lf 1098987168514900038) (lf 4362346525)) (node (lf 51132458688525) (lf 16912449600) (lf 51132458688525) (lf 51132458688525)) (node (lf 8255348851) (lf 990899676537126980) (lf 8255348851) (lf 8255348851)) (node (lf 3293509) (lf 8707664924895688933396) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335431) (lf 3539279) (lf 9002857866071852417044) (lf 1335431)) (node (lf 1324114369164140550) (lf 1135017065582231568) (lf 1098999263142838360) (lf 1324114369164140550)) (node (lf 15034073288) (lf 117661166649416) (lf 15034073288) (lf 15034073288)) (node (lf 8389566565) (lf 990902981514461258) (lf 8389566565) (lf 8389566565))) (node (node (lf 42333143965709) (lf 3506553) (lf 990883183661350950) (lf 42333143965709)) (node (lf 958521) (lf 8043681219631762702360) (lf 958521) (lf 958521)) (node (lf 8191345281055680184474) (lf 1117010363386036310) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 909820588183601160) (lf 16846315739) (lf 16846315739))) (node (node (lf 10268893319) (lf 1008895937198424092) (lf 1044932977064869938) (lf 10268893319)) (node (lf 1548349) (lf 7896134290838605381660) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 1098983321835044876) (lf 1990891) (lf 1990891)) (node (lf 8658067577) (lf 6124985642184786214924) (lf 8658067577) (lf 8658067577))) (node (node (lf 103914386186381) (lf 113260637323342) (lf 9002956967253887303740) (lf 103914386186381)) (node (lf 7896134315035445444742) (lf 119858981978166) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255266859) (lf 945860937054306354) (lf 8255266859) (lf 8255266859)) (node (lf 3227941) (lf 909804096448970764) (lf 3227941) (lf 3227941)))) (node (node (node (lf 172037) (lf 3342681) (lf 8117477200926966628372) (lf 172037)) (node (lf 15771984011) (lf 16643981328) (lf 15771984011) (lf 15771984011)) (node (lf 981902380672499858) (lf 981897974504865868) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986667575) (lf 129755190755416) (lf 7986667575) (lf 7986667575))) (node (node (lf 113259295359110) (lf 3539327) (lf 7305793452179133595690) (lf 113259295359110)) (node (lf 101717107957911) (lf 138548666662936) (lf 101717107957911) (lf 101717107957911)) (node (lf 12839366271999406604316) (lf 105015708942344) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 114852675792889672121417788) (lf 891813885987192840) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 84626873552489231146975240) (lf 963870386754863158) (lf 7453367412465659838520) (lf 84626873552489231146975240)) (node (lf 138551150198940) (lf 100059853537326) (lf 138551150198940) (lf 138551150198940)) (node (lf 827461) (lf 909832138022010900) (lf 827461) (lf 827461)) (node (lf 3195139) (lf 6936723446222775697420) (lf 3195139) (lf 3195139))) (node (node (lf 8117414155484147122316) (lf 1117010366271782998) (lf 9002902928456405270596) (lf 8117414155484147122316)) (node (lf 13490512069) (lf 12482871354) (lf 13490512069) (lf 13490512069)) (node (lf 62129722662989) (lf 101160975851576) (lf 62129722662989) (lf 62129722662989)) (node (lf 3506479) (lf 9003074034455920082956) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355901063) (lf 3539297) (lf 7231889380094826070054) (lf 13355901063)) (node (lf 11142328850567594852390) (lf 900803493190025240) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1108007568553951382) (lf 1117015860944044108) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66527500640313) (lf 882782497342062600) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 82814444134824463330082835) (lf 113260637044752) (lf 8560118010396182773810) (lf 82814444134824463330082835)) (node (lf 35737953558553) (lf 7379517370382741323804) (lf 35737953558553) (lf 35737953558553)) (node (lf 778331) (lf 127556167467016) (lf 778331) (lf 778331)) (node (lf 9445872513900345131228) (lf 909834881834975240) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3959660571) (lf 10939367488) (lf 945857082723811384) (lf 3959660571)) (node (lf 680003) (lf 136347495530542) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 882810541465698342) (lf 6912794663) (lf 6912794663)) (node (lf 3326217) (lf 7231952416195958210572) (lf 3326217) (lf 3326217))) (node (node (lf 1564833) (lf 83567178874896) (lf 8707908145663846449220) (lf 1564833)) (node (lf 129207314800843) (lf 117653516156992) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 990895278490615868) (lf 16040943823) (lf 16040943823)) (node (lf 3350935) (lf 765693306419363860) (lf 3350935) (lf 3350935)))) (node (node (node (lf 5033517067) (lf 3309933) (lf 8707709970787567370278) (lf 5033517067)) (node (lf 1089973376620322978) (lf 9297978751853001097240) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1794139) (lf 136353804124246) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284664) (lf 909808493555515400) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 86321931657349) (lf 981874339165716504) (lf 8707746006181656166450) (lf 86321931657349)) (node (lf 67623924949035) (lf 1134992876326354972) (lf 67623924949035) (lf 67623924949035)) (node (lf 876645) (lf 882782499154460684) (lf 876645) (lf 876645)) (node (lf 115457138689183988937637950) (lf 1044946171204288520) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 33537051025421) (lf 13423370312) (lf 8117450201319434911804) (lf 33537051025421)) (node (lf 125357547602052) (lf 900819985864589366) (lf 125357547602052) (lf 125357547602052)) (node (lf 13282160193960349040712) (lf 945860936517435434) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3490073) (lf 9002857861673805905932) (lf 3490073) (lf 3490073))) (node (node (lf 6509830169) (lf 376848) (lf 9003056051943247773766) (lf 6509830169)) (node (lf 59928551661581) (lf 1117015860944044096) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255332403) (lf 1062957271447494724) (lf 8255332403) (lf 8255332403)) (node (lf 3227975) (lf 7305739396888977145876) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p39031 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7840ab477990a21de298ac5470db218a2432c6db0c551dee3ef877a8f670fec1fe8e6c8f57146428d86a88edf080c39684dd0bb20d1c05a82f910a6216445a888d0f1e1ee4459876f11164c4c13180cb019a17bc2f882310aae014c03c80310b3a14b411c87b50f66214444b874b10ca1eac007850d043e045c31e81d70dfe056c343831aa62717641a380b504c14c46390868b0b8212bc35f85ef110f22a44558886a61f1c941a9530d89ba1cb4279405d8152017402c802ca6171ec43cd5309a5da1ccc38d5307827a04dc7fe46798ce219e438d53058a7a14e48f141598a52188c2e7415582aa076c0ac42b9868a0ae2981c74d0fe14c062348aa8a57b0d0495e52ff806e0dba97ec469157d4bee04383e6a5f305bc0b583e6a5ef1f8497ac8b50f714bce26e84f3031e4bc642a878591561e12977c12302ad4bb634c86970a514bae2d585e2a5d3021c1f452e7839a032a972c69b099a1b92971c16109194b862ec85f0a5bf021c1f552dd899a4b6e19e86e6a5a7137410292bd09e64b3e3f4885b90ba216a95ec20506ad4ade34a8165060d4ad627383490d4e1c6a1bdc04906f54ab630980f10501070630185290c8618b20dfc1bf03b20702955c50d259e171a43dc55f00ae0e2a404c2130ff701bc3acc79d0e9b22943ac46b3a5b61acc8b28545228215048b387a30e9a1fdc3fd86b322ca1e8c3a687f70a8a45041ac804325591fee1f89155257a3b1435991650a8a45041ac80430a2a144495583ad256d1d1602281af02111cf61f992d28d673b1401a87fb22aa4ad48b4852b25ba15248b3859b04261e7c3a2887b0d66171c1fc8f65049e0a9489946b39d8a00d429592dd0a92459c109879f0e8a1d943cd873d10121fec8aa92b522d21acc89992df049e3d9296fc6b122c61aac2cd835d00f60fe41ed80a508fe05f426c52dd9d8a45041dc80350ff645541ae852b25b61e8c3a687f706e14b6e762803525654a9e3f783708d0b101421046818d0a1c0c34047fba54e145428887fb06b64ade8a5840b07d11fee9538ec50a56145428883e904261e6c39e87fb256e102c1d9914aa5b34b0c3cf52ab8a560dc2953cec50a56021c7b28031254e45041ac83b906e23b140438f65006214ac96052a79d8a021c7b28031012242dc011801b256a45a429585150a1e15248b3859d04261e6c3cf873d0e8a218443d92d722c64aac8af835f0bf214342aa914b077e4a9a955c5150a264aaa96bc6b10802171a96ad28d0fdd4b4e1298f64a5a31434967c87711462182966c59b0b854b2e1ac8372a59316742e152c7840e054a962c36f0b8e1fcc961c89710f516ee2dd857ea56b152c8a080430a564ad410952c18fee1d3495fc7a304254af61f883ff22aa021c7b252bb83624ae602280aca56f1014205914b0aaa01541c452b58f461d343fb854b2282010c1ac854322ca14ac1b883b91d894ace2958212a563194409682d0a55f1e6c10952ad8a560dca955c48f08854aa640488a30fdd4a9e20583a0a54b2024451879aa54700f429f821286d70d641b552a18c221a9c141529f8ca204b422f529d814a4a6e40488a30ec14a6633686730e354a56023837a8b931dfc42e889e82171a6c25041058216005408245c586ca4a5227fc5c909fe171294bc59b07ea171a94ac5b301220fa2944c6a5062d496607180e103dd1e9e2c092890f4d1ba6011923480bb06640d280a903de038402e46e78dce1c04374405d841a02b40168199034a01723d7c21124b11d463a887ae9007214440152938dfe17c44599291916a2212947c8a310114a3639e87faa5171fec944c8a310d9205644688148f63228c3d85287815a4a16011810886ff15241bf52838ffa202a93cc59d24f1209e09181ee8e931d2441352818aaa0e22437c5810e831d04437527f8b02141c31047fd8e821ff21bcc36106f149f6406889710490df61b0837ca4f70d841bf527990ee171a93bc3d910221ed293ac5c71012228c43b52738e4217c23d4c8a50f5149c62a28361078a0dea937c3610a960dfa936c0e5021120463a68810a4d7228c3d35269912e1eca933c5570b0149960738108a4c72164930c88d0edd497e093812b00594976094812500592e2e08f811d00592a4e34d816f09411d5605a80cc86ab0d041aa47538bb21cb426f80b5040613cc42988590eaa1d4c420876f1116123406583f90bdd29f604482408c630394140462b8c62144c3154a6f94fa2a4c17482dd14dd2a4e53e8b8b05b62a4a53ec2e705b20b9453e525b947e28ec2338a36a4b303943048280a4af076c0f081bca4ab49548a183f322ad49561fb83fd227d315e5588c5f08d2315a929c20724a304840ab524f82d605bc1f5524da49a456c1ff913ea49b0fe41f99146a4970ffc8bc47078e121c1c924c19d035207ba923c1dd03c606f2922d2451efa0ff48d5524587fe0fec7bc524387560ee41da8ef0a483083428d82790449467e8cf924324813d2e7a582971efd490e14f828921e1467e14d924293230d9c1b28361230a466c8cf91ad07de12044c85241a482490e152828f21c5490686a8297227548fe17282e7121148f602c805d80ba07ba91dc7070e0205e4250523985de04840aa5237808e0dfa91ac04502110db61ac836ca46700d401f803b1cad48c69188fb107fa4872918c3ff07f63eb2917c20506a5) (ReplayFast.packedGroup 6 0x3329c1c8170ed54e062ee8262a6ff49843c4537d8e921fd29a7c68b09154ce60f48156a66f1afc992c89510a94c7e9bc926301994c3e3fb8792a5ff1edc3ca52f38e961e4a971c1d710cd4b5e06585ef25a71dcc44852c5871e1182953c0b701994a060788613050549fe0a8927780220074084522f8d7a14d435f476f86921dba02ec04500b9477629d92a69f430d949a748bf86ca3e820acc54702b122f61ac92c4917714bc93f475389521d4a45cc3b3267122de0fc92f2901300d440448b58a6a4b5a459c34125a522ae1fc91dc91530ffc98f48a5806e4c92451c07f24ed22761a39336912f0d04987437386b20dca446c35925fd217626f92e290a30d6c940435786820d5a130c34704c10f761ae83dc8eab08043aa44f389ba13ca1c2c35b07090e2e1ad838a85770d1415d4263868e098a12ec34704b90f661ae83d8856f0d1415b430586860c1212fc34704bd21161a0922e86a70d041a9435186820d421a7c341069d0dbe1ac836e8fdb01041b6443386be10ca1c3c35b070d0e261ad8388871b0d6c1c6442f86be10ba21bc35f086d10c61af8430891b137c246440789c6101a3c0c7ed0f011fae3f687ea8fb71fb43ed47cf8fda1f3a3e0c7ed0f811dce3f6877283af21740eb478b90ba1e2a40ec85d10391f7e42e88448ee321743b8477f90ba1dfa007c7df001d1e963ef87a48ed31f7c3b4475f8fbe1d7a3a5c8510e952136428884c907b214441e476790a21d9a414c8511051222e446888a9037223440d47bd911a1ef23e2c89d0f8920be44e882e900f227440340df9156037a44ac8ab1151210e45588428fab22ac3ea4861916a21823a7c8b50e9d210645a8840905b22d44164817916a205a3e9c8b50fa51f1e45a87c69107220c44a484b9106212a41dc88310751f7644187dc8fa3220c3e84167912e059a424c8971091203644b880c8ecb225c3b24837914a20da3cbc8a30f2d1cee451873a9043228c41046ff91761bfa435c8bf0dfd21a645b86fe90cf22f437f486391721bfa430c8b30dfd1436433850c8f33218c286479790c214323cac86b0a191e4e434850c83af1e5c0eb478f8f2a075a3c0c79903ad1dd63c981d68e9f1e3c0eb41678f02059a06fc77501bd003e3a7800e8e971d2c00747478e8e003a3a1c743001d1cfe39f800e8e771cec007537b809249ea181c34306050c1e1a1830686130d0c184448b89be122a227c4e1089d114e270845288a31384228440989c610221ebc35d07ad0f6e1ae83da87ab0d741ea443586be10d2278c4dd09e113be26e84ee86ff0d841bf417789ce05da9acc34926b1042e273810aa68f13949a3523786c248da990c4e926414d36107934ca67b0d2499e534386ce4d0a9bcc20326194af639892bca633168498c52f986ca4be297dc36525f54b7e1b292dea543084495052b786864ada974c36525d121ee1ad887a86f70d841bd529586c24a52944c34925112a4e2668a92883313ac20c537786ca48da24ec4e709390dde1b0837687db0d941f643e786ca0f9a1f2c36507c918c61088630859f0d2c16742d386960b4a16ac34b05a910f61b3843c863b0d2418e431786920c5a18ac34906290896106822494fb083c53e427d842209f2140c211050110fe1b3843e87470d8c1d1446389d2118a230c4e908c1117e274845e859b0d2c16642d186960b42142c211050909fe108827e850708441414241841e09021d2c36307490e861b183a0873b0d8c1ce439f86c60e7a1f4c36507d10fae1b283ea88870d9c221445b89d2116a22ec4e908b913ee27284fa894b139c25244a189ce128224fc4e7093d128e27384a2a49f0d94927536386c64d8a9b0c2f326c14a7e274929ea55b084495652b186964ac29bac04724e14dce024926ea6e3150c314536f8366041242bc8570efb22743be47918f22075a9b6c04106e14dae28d86289067217441947cb913a1f2a9b4c16d036d4d9e105815682ef05dc085536580c20f1a9b1c0610ade0e921b8c35906e14d861a5864702420b429afc69b099a1b8a220c36708814d760fb832302be06429adc1f910be06443c6c7ed0f194d6634e831689eb137427a535786960484166535590ae226e44e889a9f4f0fc41ff8fa6a6a71c0c38586de8883184c220535182d602a40db444181e211029a7c3c708160e929a6c3650b6614a29a5c4e504161cd427d431986920c629a4c1d903c2053a9a3c20b09f54d162ce80790a1a08dc43587b78fbe1eda9a1c0e7088515b62b685690e354d065988bc906462fd299fc36701ce110299ec69d06314cee1b38440a673155402a858100e24926439875d90a21d72389c7150e264922948c5f10f734a443dc5337816a098a2fec55d0bfa0acc286821f0ea221aa18dc34906354cd61a4869d06354cce0b681bca663133c213532f8e3e186c35e532d80f208e2995c3c708220e92994d32923aa0ecc8db532987720eb48f9532788ee30b27dbc46f08d211b461b4fa59f4a04f409b8f249f4b3d9409a8f309f073e0c7d28f8907e23eda7d2cf831f4a0fbc7c65325877214c41b84fa587ea3e0a7d0c40d07d93e0e7d28fa107f63e0a991c70b0e021a0a990c12308bd49de1ae85a124ee4c628eec3f707e6477298fc03d06e54c760ec81e102a14c6e1a486050c120c5a98cc07f04710dce29b83728fef21443fb531783b2)) (q (ReplayFast.packedGroup 6 0x35b603d80a49ad7005401180ac9ad3004c1204d678a9648da6b2c7710199358e1e283769abf181c3134d5d8a8a0dda6adc349069603c430982849ab3169c2e7425f8bb2097c3e0886a9aaf182413f4d2380f20292677c59d265932cea6d8d59052a0a2414782971a46356c6ae8d6f19660bd433b8d6b0a6604140d78cef0076084c6ab87650f3d355e1a4817d036606bc6b48cef1abe029403a807900f6355c6b285b30481357e1fe93731abd32cea6d8d59052e35bc1478d5d196600d46b187a3042614e4a7b8d6c9ac732cc01a8d670eba1fdc6b18d5f0a7e53d26b1d4db1ab20a5469182891ab60d2c17b8cb3006a04c414b8d6f0092152c6b1837ca9ef1b6431554f5876e0dc2a79c607287953c60d89234a9df1b5c31554ed8c0e1b5c3174d63874e01c402a83bf1ac553ae32a82f6a9d30ecc2aa80550715539e021949aa9cb15941d154e383d6077c0ab54e18c02037421954df81ce041aa6ec7090e2a1a0aa6dc349069609fca2e86091a460aa46b754d982fa0cfaa6bc607268553562ec85eea93f11bca4f54d3865e225aa68c3430d1a2182a67c329065e2eb2a66c325023618fc13382d90572225c3e387e0a9971cbc9e1c201278553263f5886a86d7010c960836aa8131844a0454c78d1a1afaa62c09f03ea064aa61c54b25295306105812309f652fe3818460a97b15cc1e354bb8b52173aa06c0b9281952e61ff9024a7e7048c0a8532589561a2c39181f927e60ccc99254b782f21a9c25054b58e6e19faa59c737294d52c69ce8356a95f057ca56c68d060d52ae19c9334a9531c8c25584f2a94f082427d54a5840650d2a51c20309e9528631f811b0575527e08a8637089d52763e587d690d31f54434549b8a7e0dc2650c47508d23282a48c5d70bdd4c9e44587889f6f0b8c08986390575326e2378c7a9583326c5658aa108d62b0264dcfb7264e326a617d49115792b166178473158952660968462a66f1a2c99b4c2fa93230bc23a8a9ca933119c2348aa2958b11c42328ac4a41f18dc33251c59f0622ac8e283ff241d525e23a8c5681d703bc07581eea92b48247d883f323ad48c691891d2a92711cc613549188e22a6aa47c4b5096e2ccaa46c1fd065e1c941728352a9171c9434584af27dd52261a4816d03dd521e0b6831aa8ab046ca2a5485a8ba467aa41c049020d52063ea87e2a8470ceca11539b840a4e6a9dcc695277151fe0b6933ca8fb0b64502547b8c1218b2a3cc20126261cbc97a87e106ad50ce0fa8721013e50caa12c86128494b9e0fa87710f164b9aa3bc09f03ea4fcc931d263019548ee380923aa84f509c0655469a8d205cc13e54758a8e18a2a39c053043d51c60368146a8d34ab4a34827ea8df03e40f98190a8db07e49f9546b8d161afaa27d44f03212c6658c8b3b0976317a58cc4b9096a2c62a34c6110941519e38592a105a1519640d8858a8c70b343258282a8c3099c95b545f84ce0c1aa2ec0e504f9516e0968460a8b3048c2305325a64a1af299bc723266d515e1b38365093d515631f82b8a857175c3b58771102e223ca155453803a0402a28c781103d513e3c587d8a7e3048c96248118812101c2aa881107b548ee0bc93f1247551360b18306a8971da43fc54498e961ed20aec0f702b9511e023837ea8170d24a0554458ad60e8aa21c12102a551060b784cb037950fe288851f0c5950c611d9430a7074e0c203543d8a8618b2a1dc84310a950e61aa8193286f1e2c3f45435816e032a9eed3dd06e150ce2e093f8a86309dc016542f8f7217baa16c16902d600b2a15c409075e17c2a14c607267d509e930878e9033210c40c5425910a17baa11c16d266950862a5862ca83f05943a9c6950ea55076381870b0dc9506e3b48880a833090412b54178e6a1a7437254158796504e40b8406a823192438d540f879650362ee8406a8171a8418c94098c1a1c6aa03c5dd04c150162c094038e821e72a00c7e910b613d2408c8110f254ffe01e80a4a7fb1a9418d53fb8d36132437253f9816a176496b53f782be0c8c0c953b186624ec29c1d38301954fd605a80caa7e712e439184f2a79b0cc49e653f1a55a0c62413c4e9104d4fbe1aa86bf27db22543f153eb81fe03f401653e980da03323b1c0a50b021d043b153e7840a4e629c5d38b0bdd4f962ec93c0a7c71d0443c53e1808e0de29e0c72f27814f7e0e693c2a7bb1e943fc53dba4c613d29ecc0cb26264f5e97a876aa7ab1a541e5848ca7a7497416953d1817210229e7d2d301954f360fb84b927314f2e35384a482bb05740c853c982420b429cac5d727294f1e05b8409076617c29e2c0b527870d549ce80caa7834e849dfd38d0bdd4e9e2e087210976058434583cb0d7e4e9c24653bd90821e0a9ddc7850f211e363c688b0a6ff064c9bf80caa773059424653b783ba07a40a853b582420b4a99bd33709e54b9e9738192a76715241bb53b18e4a0d529d7c16f09454eb62eb8406a75715bc1d153a982c212cc345848ca74f1f7c45752d9a5b2171a9d2c88f0be14e8e0bc86a7094517ce38884608bdb17cc37785eca74307dc9cfc72f06a94e763b887e8a7371cc41aa53998e620d549cbd2cf09e54e5605b8406a72749840665391911617c2978c19325e213ca9c7c69b09454e363f58890a7174e1c27a477f8efe1fa29c4c4f3270f216c4475385a5a6) (q (ReplayFast.packedGroup 6 0x349e6938e351a62373c7298d1e9b9f38d46938d31055233aa698cd311b9e0aa47298e4ea583010c96092ca9b9f08b41548dceaa67146c28985949b9f0d241a5829d04fe18246e74d319a9a54cc1168d30aa67093c14d8d34aa631fdc96551dd8a821652729c3490696355a71ac34906965172714c5c125ad361e6a188289ab7014c0384d2786920d2ca2e95311b0e349c6754d43842a08ba693c3490696349c6ab8d549a4f356c6a1804306b220a42ab8349069617e413e827f0046147c1208d271c5247743cb859d04a63542714c3b51a8d361ea9880431052155c6ad834906960aa413e827f01a2008c2fa851f0c12090468f8d871c6a084c1ac879b10421e5c21a859d0b4211fc72995071c5154c61328349069654bea2e8cdb055234daa96c59d116954ae1dc836eaa530ecc6d755279b3e2202a92c65f0b01548e29c9521806a084aa8fc5550afd546e052941b252d54663da87671a45545601f8035195d544e303933a99670bec6ba4829996608a4414550b836202b25bcc5a125fe4c62414c82916f237e6299853f1bf11dd63e5877496f332cc4148b78906314642e7481b903620c26dbc5471b6d53ae36b85cea92f0d241a580e5050938be08a920f0b9317240a14dd5a9aa1ee444e4db78c4e147c2e74cbb8a8e1b5c3134b7999762de26d7c05500e1331e28f8628997736bc6638d9119760a3c14a82891c02374469b8db70a8e1b647174cd3826253aa663ccc719a60a3c1288dd49c5f0d2c317862b0a36089417a8de9802200740834dd58086542c6f08dd507560dc47178cc29b4f1b643174cd39b5e542c6698da70086084c1d593dc96f32de4663cdaf052e0a7c1138d8899770a5c6c84b7996f2331ca858cd319b636bc6d48043042635cc65d4daf86920d2c13f827d0a36365e00e822499b70d241a58e011aae3642669c3490696365c6ab8e14998f0d241a58e4f1aae369a5bccb79198d333e084833d0c5d331e11382891b8d32de03c80a096f336bc6638ce316f2333c69f8cd30b3a32da669cb79199e37a42fa86010086542c1a58ccb19a60eac10987a30fee0dbc1fd83ff19b6525c6554de980860d646f4951296f3010c1ac8de907e2166c5bc95139b3e1e526f4d50b0aaa332a5bcc349069609bc1358b789b5f542c6d78de90772544602193dd0425525e247808708860fac00e93838a3208926f8c7f706e135ce01b83b30f461fdc44683ff07e235ca6d7c5550766015401a8daf04261e6c3d1879d251a1d743a0838b00e216042378df09c5f00d49604daf806a0d6c96088a49b3f1e941094d738aaa0ecc02a879b0f461e74946875d0e822144038806f0afe07ec05b85e5270534fe1a48cd78b66024412048299966542c1a4834b1052143c29585110a2615142a58549044a013400d801d04820a1466b8d3f074e35cc70a8e4f1b5e394c6c3835b0aaa00d42ce82130f364a343cb838b0c02111499d8e349ae70e9c1a4834b050a090414b8d971b4e35cc6d4835b0aaa00d42ce82130f364a343cb838b0bf2367a69fccb310520d2c287822500220de266bcce7052e32ea62bc59d0f2d20a665988291a7e335c38a950b03d611841a5927b002200541128ccb0a364cec669844718892aae62b8c53292e2aaa66bcd3f19ad37062d083d89a7f20a4659870906961c54a888377078a544c69f937b1a8e089c3418dc1026a2a1c53982e11561383e5588e07aa2a2e6a69fd37b06ee0f14a8983a72a1600d4a8c8d5b2a3604dc70381370e121c547078d3f0c1219ec70a86591561381e6ad83490696111c7178d571c0d546e6a184471a75546601a950b06ee0f14a8995192a362aa409e82271a61546e1a4834b026e2a1c5408a732a360a546d3551d802a49eaa8dc34b0a6622e417382670caa0bdc6c455199a760a546cb4c57888a315c233846f1559545e28c83e8aa2b0b7c1718be6aa2707ac0ef937b02a1544641487151966542c0f58461188920a64148cb2aa1b1d244004e0780aa01c43ab928d0aaa366c1c584471c691d663ac82129b3714bc32c88b89af3138c05c81d693bb277417089de9a7f0d241a5829504fe365a414d50b03d60d240ef834b0e2a49ec1bb8011002600540178049008e089428c851b0a9e162c1208d3f07d611fc2308151267620a46878ceb1a1634046558137088e2ad2414c71503d6118499d834906960a14414835b1af235346578d271a5a350c299805500f20374a8682129af30d6c1a4834b050a35e403c8d9b1aff0a5465d4d7986b64cec65b8d811afe366c2238099146d20a67078d3b1b2e381c29980d50c02084c21a88290f4534fe1a4834b050a07ac38a95111a7e0d7403d95152a26366c7078d791b2e14cc2d0821308c21e6c99d87970c02381aa89c35d06920d2c14281eb0e2a32dc66f8cbb0b4214cc230821326761e6ca898cd2aa2b0d741a4834b050a07ac38a8d4d1a4e34b429985a108c2084c99d879b1a86544e30087969b370e9c02a834906960a146cd928d0e760e2c06b80d51b3f111499d8d9e9b371e6c10982950a66369a69fcd3f052a366aa88cceb2a1f0a54679550d8e961e8aa85c34b2a1315bc0308224aa0f169c96f5505803602b2a81c13d00e15406205841ca9ff15149bd54fd80f61e8c3b380a4a9f7102c2e254f98aaa0e12a7bc533076a0dc2a6dc48f25bd35be03f85a107b5) (ReplayFast.packedGroup 6 0x1a544349460aadf1cbc1a85391a7221f9aab6c2050e621a2c255832f29a64fb435e40738eb201caab5c0e7087d55a62d383e4a8731cd426794a6a7bf12ec04f81f50e420cc49ef9438aacf2ccc2558b2aaacb1a9c0bc831aaac713f41b853ef8e4a1a2c9f753ab80c24eaaab0c2ef05a554061da85312a49087602b821c8fab1f5418352bf852e0aa473a509d8b9e14642d285a30cf24772819c56507411e4e3b392be8b530dd402483770b523a2c3c983bf1cf91e4e1ba8377009214f484e8e8920663a1c2fc83a700260d7c2aa8e83088e540428687930e92200c2198009071554062cb859b1cfe0fa41f5840508fe0e1497fd50d085d42761288049054a39e22d4c2a90b51170e34d849c8b5340cc78d85c301ae0dd41bb83a7005e005c00a801306c20efc77c8f110aaa111c2d492ff0f364aca2d4cef90aaa14cc06b835f0852165c28f85a91d464acc3cd87b1213a1e5c9968c450c020be498a82851d714bfe7888ef9088e10a4410909d086631142fa845b0c9a14a2959c533042542769468821070a10c420283cb1e0640de2d383e8a0670dd46b145c386ea0ddc1e285c2a05f2aa423a8c488b870aa42e14f238c4217042be4f218b660faa2e1c37506ee3c7478d852d01ae0e9c017801500260efc77c8f110aaa111c2e18385080a43241af85f50a3e10cc1f487491e06166c28645c38a5a035c4008749086617d48644375808e01242a5854906ea151403340a180f60fe4050407786be036c03b873a8b7713440b784da8aef134426d83cf82de12921e6c68507b1019e28985110a56143c0178015002600441af84292a02427497f80671e6e3ce42fc92b30f361ec49468821054a3c9c1e68f2d0b361e5c2aa8f2b07460a5c79183cf1e424c6494f82f905090f3e289801506164a7c14243cd87d60fa423f8405085e557c22283a31e55019e28985110a56143c1af806720ba17e41e790370766301c9578555251a1e5caaf83cd080a0fa482143cf8bf20e8c22282971fee084c1e7879b20862084ab083ea879f17e41af82130f3620842bb842f079e1e5c2ab8fd5053e0a0415e900a8aef301c1dd9050885b0c2c14140678a261444295850f2ac6084c3cd928d0b76019c82283e908161014aaf903880cf084c3cf92c30f461d9c3cd928f06be01ec2cd83f900ce15dc21683da8b77084c3ce87410f3e4b0c3cd835f0bf240cc2bb85bb205d15de2cd83f90f2e170c2bb8c06a05f10a481783a32ab34a7c14050338bf2084c3d1875d0f36208494683eb07d211fc2028435085e002422283a32ab240cc1dd9030a067301c0378401013e40cc58284cb084d558e29592af10421444295835f04261e8c3b395631ff2037469a806708fe0fac82255638a56084c3ce8741251e0d7c2fc82972ac63fac2ddc55507661e5c2dd8c06aac7143c1d09275080a3fb41ecc07b0b360f62ab0c47f085d4bfe1af8e891d16395c2fc85130a560a5c152829f1cea39e473b828105060af417c830b1ce239cc2ab859d25fe33ba84ec2a92139557e2aa83b300aa0e228d9c55728e54276289852b005e005484e8e6f23660a547ad555d8aaa0ecc2c051b3853a3db414082ad057a3d1c2ab8053043e434eaa88212a13b035c289802f002a0d7c84e8f1d053a45d414a912d05460a0414191b3055a0af418590a721a6155c0298079043e1ea439f509d8a2614ac0178015213a432614a82a31d723b6c14182f906164c2c751406780f60fe439d80a100ce301a84ec5130a2214ac28780d7005e0054009801104260a743cd87a3251e20843ae829505464324003805300aa55741d083a3080a111421984310a1611fc1f5909d07b30fe41ec555da2a64434aad9098a13b4574889909d2ab70af414050c9904249ac946802f002a004c008835f0e7601e403d955b05020a0c156955d076643241d18445086610c4283847f043e0fac84e82bd22b94326864830b231d5576603809900dd556e009801122260fac1f4847f080a10c422283a3221a55661d98850aaa7170461255018a26143c00a80112aa65404aabc2a92445554e82d8e872aa611141d19035088e413aaa9d04f2aa60e8c60f9555876240d2985c59d04264c2c996555388524a7c14b82811fe95406214950107464a7c1548295050244aaa80d501055247faa80d55307625402aa9c4470852307c22e8123153604dca80c2a91e3552661ff836ea62b1944a4c52758a22143c20583a11b17006c1f44d0b80f6166c1fc927507b1340601d80351cbd120629f80430e12077c679828f051233e467b8d8b1a26343c27d84811a16181caa387a30fee4b2c1b883fb076a346c68b86772629120629f80432a8e0374300879b0f4620843fb8d3508660dc42408447074e341ca808d00aaa31ea43ce4d8b869206cc6c554eb8b5253aaaa7c6072a1f123c9a14d2d8e6213ca675cd2d049e33ac66d950eaa9b0fc468d554b83ee50e2aa4c7a52a8d34d606e8d34aa8f14fc0218212aa8b0d240da8d8b8db60cfa69ac601086934b666d8d2d1b160a5469a55438dae55062a3862eaa7f0fc42cd85c69a5b336c696553d826e01c2696c2a3051e34b2a76c54729d954ee3f588a0aa7322843f58356aa6f1cac1ab55358816021c24783e6998f14446634e4f86562eba6e7c40b084134c61e185949a4f49ac10e4cdb84ca349c29f853d19b5)))) (q (q (ReplayFast.packedGroup 6 0x24dab5fc0e529e15af60fb832d06a55aeeab284d2a65f146c28f85e28f1b06443c6932e8b93044c31c85c8ad73057c6bc56b78c6e5342b5ac38f08b55ace1068211059d513ea57832b02be513ab58c5610b2957962f095e490af1f14155414190ae05027bed1991efa460ab57c2e502855ab68b3914107fe3d920a1c1fd01f20cb40a156ab808a040ab51c2f52d455aa622f845b02560e82b53c36706c6116ab52c21106ce184c29456a38e0a1c44b50c5930d055a7e027806e814f0b84053569da4be1182a5cc6070c5919ae82894b91e61199e33586ed0ccd5a6e0b781b8ad3302fc0f7569783f227c29cbc205065a4e5ab4ac3cb28a15a4e2008f86acf71184b3d845aad2312940f08462ad1f1f2c15c568d899a4eba2e4c5c90cc921a626f8868ad171ca427a56898046007405f5687825a0b52b42c0f9165d21a61a28868a6b74d6c279568380aa53a4add806ead03589c10e567f852e3ad2b3ec0f9166159ee0938442acf3078416a5677822658223a6c74d0e7d59d6251849d02e64cea9cbc4b7272d59ce3989397a72e2112b38c72d09e913be39684eeacdf132425142bb8f960aea994c1d108113c369948f0cacdb11a463e566b80864b2a039c03500e559a61c785e2accf49347b58f5f07e23d8ab32cf191dfe0fe473545f78bee1e5ab31c55f07190dce1f88372acc305e40b884428ff700d4ae283b300aa1feab2fc12d05a5349e693879a8bff17fc3cb565d9e32477c1d691fcacb70cec372559bab3621ea10ec55f043959669088fbb07e6477ab2bcfcf052a41a2b2ad04f052a447ab18c0ed2c61594e0fb8331112d59469108faf07fe4752421c8430fc5593e07584428f2700ec3c98cb6ac9b3a2414a8eb6ac9759247878ef707523ba2b24d649237a0ec48eb5649875a0edc8fa4e8d852a3a32b23c0f9027d4afe95f8e8b052a3ae20a4c1491d0d4a9695283da832b06540e18196ac8b00fc1094149852a3ad20a2c149038a0512b21c2971eb15906000836e993f329c5678469193d58fe16e8a00940b32445f982e11745277650282e913b9281650282db13d558f6b1e82e905ba29eab1ecbab05b62b3ab1dca9105d23002b1cc46b156958de631846718a958ceb198c90ac6b05e418e5633957611d464552438c36324a786cf0d24863b8a3a1cef91e360eac775416782ce1d0ab18c30d050530bea498c2eac5f1c7c30d8664ac5b1d743da562b87e22232b14c68b10c1589e3d6880310f558961fc8406ac3b0814b0e56238fca1f2ca50562187061142b0fc3b3077246f2b0ec73128022112053c6390cd1028e05380030145586e981888ca6ab4d5427a5619913622227b9cf7307e23dba7bec3f31ef9585e8f1921507e63efab0ac40d25d10176106805c96f30d745bc4e2f88de38ba45fc5ab117d22f629b88bcabeb0804afa448199b61202ad9c0792b65569601e95a49ae714dc6b9533789564cda6eac5d91ba94f1610093c4abff1584aff55e38406578aac5c03d2b15574629895d0aa03155ca805581807a5602a9fc5372a7d35e61a38d78a92711d4a49540f8172503a9eac16527a94fd610093f4a733080c9cc556182425582680c0431a0152be19594aea76307dc9d8544184125102549c20b25dd22a61ac88a8914b0d6445248458e622112273c4e7152556ae29895aaac2701e42ce8236ac2314eca7a560f891e0faab06d2590211516e328945aac1715842b1871aac1318e415c546589e651942045607804600540d580acac0b05bc250451d8a3a14542ca560380be0e7ab00c1e103b606e2affc5a30a8214a2afec567074157ee02d81eeabf3286423989e4abef0a8c1478ff0abeb0d3c97b889cabe757cc14b8295207157ce7f582a9221957c6af8912b05523fd2af8c297052a416a240c48119f957bea04828293b307dc10081fd13b14656af783fb07e24652af7d17f07ea45e2af6caf701f22a22af5cb75016a2932af4c2670555579e2d98091099a0faa9e3c5d7016e1fa43f38771103a222c9e380ccabcb177c29455e3816a498c9bc48b38e6222caaf0c0b70bae1022aefc08f092e0faaaeec7050e1a1b7aaedc7330cf557662eb9572abaf07e40c853f783ee4fdaaeac2e105be2b2aae9c43f2a3b144ca8e55d187564db2ae7cc1f08d2308aae6c6090c51559eab38b2cab97144c00a837cab9300041b855c7aabe200c3d155c5806a4acaae1d5a910e957060d781048eef1d343bb55bf806a014c3acc75900e156f602281069b4f151c6d355bb8ebe2012adcc52d18ad56de140831cab6b0b940a1c1430efe0d4a652c4a9194956ce0c580a48afb16e42be55b180460402ad7c053101156b62a386d92af956ae1dc888cab5314cc6cf55a78c12550aad2c3f3076a0dbaac7d58f06dd568e36d862e961b2c342568c36a8a3514420355a1903a101a9edd3db0199567e27284eb084556769c385eeab3711bc2c055998076084aacbc6092b2b0394141544b9a46512c1b9559380ae157c1c4559198de11bc63347478e921d1a64dc47519354a7694e83daab1f1fe43b480a4ab1b15249bd558b87e64b2aac4c0910b660fb2ac3c6ab067d56163048282ab074fb435d558187fa4b2aabfc0e5020d55f6304862ea80f02e4a03557baae213caabcc47b106f20dc3f855778e5e175c1009575a7220d5aab9c72d26f255c69c385f090d3) (q (ReplayFast.packedGroup 6 0x5c66b8c915288a311ac228579b8e6e13eab80c6992e01053e113814eaf330804bae57978bb22222bcac2ef24a55dfe194832f175d575e1008354977b2f6c1908bbc8f73176413187b911131c9caeb45dd8bba5034bbf826288a3175c393857b0be22224447882f08a15e4ea5880caaf230804333578f845a053a228c81d08a15e36303843caf17146c2ca57898bae5d72bc3c0b729951f560248378838b16bc1f241c3838a070c3ea51c58fca1f843e587d3238a0ae2bc2c22705a95e0e2c7858925d95e06a03940d2eff20743df53bf8e5e4efc1a845e98796175c39085c1095e1a2c2f4888f0fbe207424681cd080d47de91183b323ed5df606b80d521ed5dee20685c4aef315242e7577386c65dcaa7ac03329e9569629895a48ad316b42b4574d83625d324f8c1fb13e15bee39396faacdf1a6cb37567785c659da9e8c5dd27a1584601b9610aeef14e4acc568d8d365a32b2fc6512cbd58562d59614a8ff0ceca3f50c980764322a28c4e328a142762a0909c84bf0d1c12f532bae764caab7ad6f52ce15dd620895fcaee7159c2945771a3a63eb41f99204828307fc0a0573f99365cfc64656c9ad924a7a2b0c5610bc55dbe1c7945aacdb59b4645576d97e22bdc2568bee8eff1dfc1a7576b90921fcabb4c4b1096e320abb3cb4b16a20c8c56d57658e4e38baacec1f72ead13be396959d09dd5d8e1918bc0aebf5d7cba4566dacda2aea9c4c72d271217bababd7572e9115a62b485e2aec3159c20885e2addb5bbcb76575fa71a5d0abaed757273d5d6e73083ab1cd55d661dc83ad23fd5d5e9c6973c9b8301fc6e0575582ee40daba9c05725e54f7629f804327b95d46299922cae9f14cc29c853f23bd5d360229704ae9711ac4d24ae586462b92abdc72d2af54bae20b92eaae3b2e2c0ab509780aa014c84b46138c265c72b6fc03f1cf55756b1c95d494af295cb6f56f58e5a55c29c8c72f27224e82b75c4ad188d2b960af954a8b930b8c2e44a5194a22b92b71c1fd05d65d22b6fd6f52dbd199e395866706ad593e075843e94a30bac52855d78af617c2aeaca9b2dd6309a4bac7110ace5aa4b714909abaa25d41758a788e2f1c6438b964e91e723cc484549382c212b4aeb4c2f985e524c55c57498e5e0d5a539c53f06d523de17082eb14e523ce47982eb11ed2df60b0815f16f94e1e27793870bd95006a0092bcae8f0eb47cb538b8e5a4e2ab62cbf52d8a2a22ba2c2050e6213d4967939aae871cbc2f55741826e3feab9fcc7f08d22af2b65d38d273d326e64d96cb15715cf639785eeae770d8c1b083c694af5bd40fe81f714ad2b9657282df14b15ce69cb8c4c92eb57545d4490992ea2422b34c5672cd14bc63e295e890d707840f4809317151f6e2d5840d07c91f563ea96088f9f0d0c31c82dd04ce21ac3e787db239358248e2c1cb060d3e0e10192f091573e0c8e288ab08020ff48e453d590864f52ad0d5a10fd14bc604f84b725e15cde04f96d8ae6b58e47864667aa76199ab99d53b2c5d051623b8144ae63015c10f572f880e0f24b94414580da05120a1c46f02851f563ea87c8a98f1704a63572d83b613eab95c38f08c52bfe193832915fd27be196832113dd5ca626593aea26344bc89c83f122611dee3bd88748f1b0ccc3c6419781f2065ab93c61b0e3e080417394d32e4b54ec90749f183fa07cc4f857238b46173a86acffb052a4352b90c20509e95c7e2e68528a72f1cc49cb571d81e2110ab8dc4c90dbd5c6676683ad229127ae4f58a1305d2277a4f5c2e505ce27aab1fc2d9168951f6a3e963f142551f6173947cacc7015cb3157178736018aa49c131185e524c23b8c2296e711a45b94b7188ea11bc5b85715802e009405657138726018aa82c0112a095c467ca83b31f5d5a562719694ad231c34388969094a3294c1708a5091e723dc17088f2ae1f452c8b283ab228125d64ba82df12915c361f783fd1f455c2e1938bacae13415414a9124994b45c47b483ff22892c666528b18ae0f1cac1a94b19963232a2652cb1918ca2c64652570581ce040ab81cf7723260fcc8be57018c5a1b7a64fcc9f2e065c04564570388ea11bc64c570188ce2b0ab7fc56707492ece1f9902a95f718241404aef95de2ecc1938afaadfb0bec45156fb8e521cac5fe56f9806200cc79856f780aa014c84956f5840a07e40ff8a52ade7592478756b789c25adab78d1d9052e43e2b77d6ef076a0eec76756efa3020edc76b56eda34645f41dc8ed2add711bc60f5639ac7211b423b8c7eac7358e455e56e98b5a0902b73c4ad18415b962a196b0adc7159c1ce56dd8a1e5b72b70c29121c559f689d8ffb05324352562d67d15792b065628ac0a3e347c490d83b31e155a76b53969c95e30c84196832f15e15b7e54781f315f1050e08a8142972b0b9c5ca56bd97da2fd42358bd0a6574cac2b383c6832f0cb4b5e9437032d5b7628885e2adb712ec2598c58adb307dc19696bd286e0632577c32d06422bbab67c7190e1a1c5c38296ceadaf16ac1f456d5810602040f756d38022004c05f532981da0c3413e44518c6e0e0c9948450ada3099ca2a56cf8ada0892b66c29722415b2e2338ab4a927524c64656c9825a5a9416a56c78772399ab62c47517e15b0e107821112da58d44a6478d8d1612cc0b0878cad8315ec910493781f22b8a47bc8f705c6) (ReplayFast.packedGroup 6 0x38fc6a3c2511a8d61ce06884429b43181c3174d479a8e61dc6d058179a8e0a3c6d04e43b0e6390aac3c2511c7d55162a085ce9a8f0d241a58e531c860aa4a2e8d4684370d241a598731c86086c6ab8da08437086c04a836919d661e46c0804330e6390c29b8349051e376c0d79545067e38dc355821307f6605a10dd8791b02167429b83591052343c1ff803d00f2561c0be8d2304361d82ac3d8791b02343c1478ddb00f200f41ff859d0a6e0d64414958704371ec4677961304de09b43cb821b0e75561e1a488772b0e3de2c3cc24330ef0a3c6ed550b808a021ca8558758a3e110ac39c34906960aa414b8d4728ba3682be2d59f2f89504627494109c531c8471457ab8a26173a181c15f0605071e22c83a4819f51fc18c86a10c5d032606481c7019d19a639387e50fce226c44597ab0cd161c61a281130f0161be0ef81eb02a150ee39281610966552a246c4a9079613cca1d848c8de71bcc18354c78e42531aab8c50f0a3618ba0e1c3290385258e323868289eb11cc27a495f8bb21cb4ab897b091f7258c4af802c91f323ec47c802cb0db0b9c1728ab0b0d75b74b9158698b4e0faab17ca8705b62e02a97c5890b1e14a209fc13f22020a548164e018a6e14c429d922c9bfb2aa4622846f189937d629185170b9d374629085150b9d364628c85110b2935d6173832f0c360aaa67ec64705a132ce6c88cb3051e3742659ccb30486093c1288d7519fa37f469bccef0f621e6cbbb4cb39b220d246598cfd052a0a5c1478d371c02374412182511aea37f429c97770f461e7c3b392c32a5e0cfc35586db1bea3de2a97c2511bfa090c6ba803b02fa06cc6918df5880237d2659c245049e32ca6c8c349069654bc6c84cb399663742a62c1fd0402279aa51c4750e52528aa01d71f0dc13de62ce85c69a4f2c4462784b91891229e03c873a9133111ca7447cf8dae1b647bc47c78a9235623e1c04701591dee87990f7076253121b5c53f076e0daa2a8c5332b8a500caae42b79a4e084a0e1c2dd04ce18e4346871f0c361f1c3e18899114e57a4b1786630d7614b40e187d7295e0c1c0e781630f9e17942a8803f04261e8c3ce87790e8203ec23b857e8387186c346871f04ce0b743e388a70d761af431c88990cc614b43e195e92c5e00fc07a91c50386225c3e582b72cee58242ab810d03a6045c3e785e50ef62fc454891c9841605423bdc4b908e203ec3bd857e83870b7413381c28f8f1f1c3e991c8b0cf4bc43eb52cfaf624b3cba45865816a509ac31c64508b5114e23c847d022a114ac30ce59052e39bac2fc565073961763039320b0b7022c1f458598246615e1038150b0ab610435d5853aed612fac28d8333052128ac27d2b1309b184c94f53ed8d7a4fb4b83584bb06614a41ef84a2b09318143039604b08705e49e584413085611e19f84db296d61160bc98438d4e0c62c20c8b10fd60d520cbc2e5032d60fe2a385ceb07b152c1bb582986ca151cc14583baf8a181c30181eb08bd554e6149553180d60e6a1b835288c707a4231583783c612929e5c179279560d626f84dd19053866ba68e18b0671a7c3518528b06354341c358118a766042c17c0170052040aad8c0132b6160b62e08dfeb057138c26e8c6a87af138c26f83d6b00f601cc0758298b4e14a2c13c03d2ffa4aa41b7582589c6137c03f85a107b9608e1288dd2afe7600cbf9980cb043191433d581fa51a53e4705581d9c665d346a9581b8f4a5ddac0cc2a51ba5605e2ce92d8b02b14142c043d78ffe4a3440687ef07ae000c1b757fd89c6137cbfe5813a6fa0dc2c08c37126fa603e26f84e10bf210bac06c4df09ba1ac425e580ba51a0e1ac04c4e109ba04dc23d97f7300f208441a580590762002c01c4e309be166c1ea5801826e11eaa7cc4e309c253e2bffc83b08f55ff603d83d6aff701041b6937d2fed5fe60c384beafef137c27080d708615fd61eb97f3a51e211abf8d28d29d15fbe02a8386afdb1ec403e823902c61ceabf5c65f07761612bf4c01d044209f221fc493088610fc324945887b7166c1ed57e78f365712bf2c8052fc71e94ae245dd81721772b39c2052ce55f8631186252bc95f7e1a586470e351abe35785ee9e43024479057db80c25f6a91ec6450cf91e1e91e8224827f0aa414b8fe8818f07ec07c809f032a1e1c3c4877d24c204fc0e880c6afbb0a5c7aa57db8ade0e82becc64d08c15f5e95f83b12be55f56a04827ea98b111cb4053bda77a5312be9cc290c36309abe8ceb11d560ea475457cf9372186c4da57cda0ae40ac1f79042af970584a62460b8c1e182c38d57c98c921c6c3078462af8f313c30d8c4caf8b1814301871aae4b0804395972506ad5f0e34e831caf834b7c35285b306354e0605c9380a8031cc4a0054a38fd2216ca515401840a5002bdfc6430c8214a2a38c35703a21f943be9470ae3f172cb8f57b784025edabdec1210416191c9b082f302a6565ca5a57bb85e64ed2bdcc4a711655edea5880ccaf6b09a415c547183f651c2bd7c5872f5d5ece34d86970e16576c312967b072a4bb2bd8c72d29450f861f08418af5f163497657ad8e661b7abd5c6f90be15ea631195daaf4f1914230443b88761292a25c3ff28955e9602397a38a8a0df2bd0c56b0e355c06b058594a99f144428f9700977b533c5de579fa63a06e2bcec54906f9))) (q (ReplayFast.packedGroup 6 0x1e6c946873b2b7210ac1c64d2b912616ccaef81189007019c1ff83f921ea1cfc879821501b23aa4bbb87a3100615541ad852d08020ffc03390fb07f243d401880552abe53a420285dd0b8a0f9c856848f00f24d1487b842b0e9503661ff806721fa03641149064912716bc24a83ea8e7f102cbed40d980ce0ffc1fc90f501b2103c21040d980ce0ffc20090fb07f243d406c90ad0b663c84aef84950233335c121831881b30ffc033840121f603647f48039023243cc210840500f20fe487a889300ae157c1ad873f0ffa0e2475483b121f1224e206977d091e5df40688cb31b2a109c27b86218c16110a2acd7ff1001046603383ff21fa32cc6ca840121f60fe487a840b2066006c02f83e7092e07bc27c841e81b30ffc03390fd07f243d406c90650ab2188408c90f3081640cc00d83e68f23022c20783e68233019c1ff855920ca10041ff806721f632cc6ca90f907f243d427b86210fb6046487b84470842015c2af84050f21188603383ff080243ec87c83f921ea123c26590f70842102c8798447020a04c47548031076221ecadd8dae8ab30ffc033840121f60fe487a90650ab2123c87b841f080a102c879855f00ae18843c8c38d0ef3606c4024621888e43e22acc3ff00ce100487d83f921ea3c8426890ad0b3a156431086cf083a4404202840b0a6a43cc2af80570ef243dca99950e8ef343cc1ad85f90ef118862ac806707fe0fe487a8f21215a167420090fb09a606cc26887db1966365408c90f706be188438d86c3038a4404202840b0a6a17e4879855f00ae1de687c8799088e1ff41c646218b6e1c2c2b186e10a8616522acc40107fe019c87d84d3036613442db87330ab21c2c33686e08ab30ffc03383f921ea100487d8d9519661f6c268873306ca1c6c2d783eb004a5e0a08cc60b2a1d03661ff8067045243f2037c4950389019e03787d500ce01bc06c8d5d1fe9036603783f90802561c1fc806700de545c79187d501b101be791806707f20f140378fed22223ab488793732226037e32c855080df0f14791806700de3fd473a80d99fe203643108fee81b33c8c02a803100ce10047f98d2f1a560d6c214848f1e423f6403c859d0ff65f9cbf2873b01860304bf694e90232037c3c8406f878a0e9c791838107f210049b9804900de449c7599125223a14d42be911701ce49ec289983080df01249b983c5074e3c8c9bd852b0a22144ca8787792206369475a911f225617e4223805500760fe4bbb879b0f464a3441080770eba0e2c1c384331b5e01bc2ac80d902760304a284779878a0e9c791835b07f2155488a889322463ac43bc85f901225f9cadc90ae912715f475c8621afca22622bec4470aaa0d6c32c85f9112600241c58801251a1ff4441886d0f3215f431051159d5e154488d865922293c8e03383f930fa0e9c791852d077e3aac7f5910526e6443432c95c50f421e7444187410b0a170445d587daa2e49d43ea8feaaa2f1f547f65275a4ea102c1be80110026545c1d04f23878a0efc88448938bf2155429a84470cb210cc41188210e82224c7915103a4e2446221ac40b0741019e1fc840100ce0054011927b0a22152c21a82a92226583c8934779b106447a21ac067002a0de4c3e83a724f615141df854b01ea1de4af84067a206019c1d39887086a61f407a83c5077e1de415190ef2be2622636d98858a9618ba3bcc0390ef24454c4491048ef304dc3bc4067b0fa03d42db80951aba0ddcc1e837900ce445488c81373115440ec43843530fa0fe4200933b310a5eec222813722063574888988b87761de2881c3c5077e440c8885887886a61f4200911d3116445c99d84450552621ac45c2a9310e449c223983d077e441ac44d5c506be035c02a87fb0f36026439d5885a21e5eec88e5831a676111488197bb3109440ec189102b10f449cc1e83c5077e4494c42d10730635f94a744435b0fa147c289927b06ee004c21a83f93062620e1df9105221e0fa4c40d7e530ff1014aaf5831878a447a21ac51324f6004c1bb851f0bea61f41fc840130fe0e9c1e283bf224a4444884960f07d20fac02a9119080a11fc06b8447306210d2c3fd87d026e144c1bb83a70ef314b401c95c50f4601cc3bc875d013e01c400480fab0fb03d41fc84012b0e0e9c7598ead078a0efc75a8eab1d62155495f854b24de004c00a98171d5e035c223987d0bea147c21983e9104610143fe8384b0fb100475982a32b463a9ac0bc6072f77123c221558786ee0de42888eb31d5a004c1ba960f1d5d4a4614b82a505523f9a721ce43052a0a8c8784e43a03e0a3c7fc4e3f8416048417781569c77191cbdd477582261dd4b3b4e3783ea027c9fc4e1b8bb24a449894ddb86464e826c0c2df2ead343e0af832b03252bfe288851f0c5d086ec0b8ddb1a1e086c6598aff1a8f15146b14aff9a8e38fc70d8d8100f22bfc01d95870f461d9c05284011c6e1e743a08539302e376c10d8cb310521c2438a8e3b0aae61f44328e42b0fb195433d858130f7152c1d38376ab0f351cbbb8e3e9c37605c1218dda95ff605c6ed9587302e376c57f8d0f849e343a57fc53915fe0d24c0b8ddb02fa0cfc70d8e370d561004c3cc5c71103606c4404e1b869216742cd8d8119ae386a57fc349302e376c0be833f0db6390a573caf115fe2b9ac3bc07b03160fdc052421b8436) (q (ReplayFast.packedGroup 6 0xfc47874905a5aa0dc2476d61b00e116fe38587010cfd0ade4b5836306c20f1c2df88ed056e0b5c9b381210b260b64173894891db0d8c1b083c70b2648fc15bc36306c20f1c114822d11da1cbc1d383651d8a41cc8a0915522965bdc01b855f14e614fc1f983f1056e56bc10093f891db0d8c1b083c70ae60e9c476896b125224142c9822d13a60bacbc891410a765442494c36306c20f1c2df88ed0ae625ac10085931c7e274c4a2872b05c254e405348d386c20d947718efb07e20fcc78782531ccd16fe4b5836306c20f1c2df89cd0e625c8442f87eb257a164c17389d28b7f26ac39685bf2e4225aa2dfc72d06c60d841e3857310b2498444585f10bda17442ec85d706c20d8c1b28423083224a446980af0b7e170410180cb1a160ffc8e157318abe5cc2c18c67d2fff1c2c3704927868a0d1c4935291816a080c06552638406498c27945c38992170a721d2911c855f9e1019388ae77164cb9d57ddafba3ee22e1c36506ce170a40cd3ad10322172687c09f1a1d5e6e32296a69163132c458578386c60d9cb83c12308b9507e105979a916305bca2b448da3b63b941d991b8849b246c24689ab283e5c1c12688b111fa4d2c6e848b183f6238a126c8e3091a26ac126815b02da25541a1816f134e137ca0f81e313621a54bbe87352e0e16dcb04978311624d1c47e578383ae223cb9e896aaefb3744b83448d891a25aa34ac36306ca17442eb84191335123612681e311c6507cb83816f134e05b44aa869502b61232b83c36106ca22ac4c6448d8b6e1cc4101836306ca26344d884a9091a266c20c85d12711507e126816f134e05b44aa97071356238c49789b1283e26329ebd4a527ae501ab83c24d012a05b44aa81d911c625acbcd89b50e560c849e19609816a24ba8e2c47508d247144da8645134922c61b183670226045445854a3816e238a8e2c4692d4e26924c8c3f3131922c649e93151349093612689b911620cbc4b548b18a4a1454126862f28ae22c44d582092f365f3c4c848b18a4a1454126862f1372515c4d3836106ca12ac8d688b1235646544c648b18e4612ac34585b70d7e22c414f87eb108a25aa126c5250a2a471431686e729461a741269486a947145429291c50c5a26d4015836306ce255414194a3040e06ec8cf814b287211744d589a508ce0bbc49e826722460a9487554a38a2a14948e2862d136a00ac00c88fd020e0ba40dd81f1041258244b588e31356528cb8351c5a8ae269c292802b00325df449e828128fe255434a8267238a23f408382db037608244b589ab06422114a4092b6a38b099c1b382071b4a25acbcd89a505b20c844d5863f238a2112bbec7330a4a00acbbe82830d3a521c372824d849a00ac00c9333037e081c083577d805600649b081070376076c1788cfcad93561494080ed02155a6e1799442ad3317049c4568b840e5222b43c2072d355a0e00a8013034605eab09cda525024d82b04c2a51c85580e38d84990c4156ee36986c70e3540de2059036ab0f0cdc9b4552588265b4aa8cc1f9095a4d6a68bce4b07fe345aa8bc4a9096e2caa712c3ff07e6389270fc3fd07e6387a2d1c5a30b4a1c6aa81d6d52d31527629f9510872b0e5432896c8a68b414c14b8ff0a5ff0a7c14d91a6a22f1ccc34150f781e24a7a53dca7b05b643da88ac1271b29443e3038442a2071c443828682a1f7188c3128528a1ef0b645484b4585b62d1253dca7b05ca2e2287ac1b3021142b62b586450749135e24784d69fe72f8c2338bde9fdb181cc144fe9815256c27ecc6d7307d3c8e94092b086eb0de41ba83769b4b048c6cac64508bd221e0fc84ad09e5206e101968a8d7318dc23781150bae02dc203881b089d17ae35c88870bd5363e328968690eb123c3094803aa3233ba2bfc32904ce5184a4e945480cf1cd427d400fb03621d403383ff1d5200c400783a721f25ddc3d1875d0afe43f41e1822d100515fe1ff806721f2003c1fc90f50ae60f1ca7d840b215a15fc16b822f26ca03649b1457faeee1e6c3d8961319de1e8c3ae926b0a72019c1ff8ea90062003c1d38d8f1b26435c11390650aae014ca3995af04b609642bf858100e2044cb0480c30bce195c3ba87cb0602218a695c5572a49200e87990d7027a36ba3bdc0532a0510ae02a835f251a1cec21594e8883b4bfca7440d98ade089c9588224801f0ffc033840121f6003c27c8426801f019c1ff83f921ea200c045808f003632cc6ca840121f607bc00790f308165dd43a883a108b214641f284950e3613dc20e400f80ce0ffc3bd90651d520fe487a8803011e022c6598d9503de043487c8091215a008c06c8d8f080243ec1c08d2b0cb24404c0b90f7088e003a695c35b00a600c42ce852d1172557409d886d0f624a34bf696132abe096412d94508ef7019c1ff90f901b23aa41fc90f50e7e43cc11390d70cbe15423a8c40b2c05003e1ff806721ee0d7c1dd8053006201e42968d8f1b2643cc3bd94e92d060964402928d01861edc3a8875f001e21b467791b31b5e058c3ba955c900710841ff806707f243d420090fb01b2200c8328d2b215a01e42ab8405081643cc02b8da506b6123cb07851f26863fa401c8f23100a61cc0074f23871a111421e4da580ce0ffc401906507f243d420590f300ae0d6c202840121f6036469590ad00f2155c87b803b2eee) (ReplayFast.packedGroup 6 0x249e4c6802b012a009c00c80ad2872106c4d889b911c6266c2eb80b712d608047144515af36249c7f79439136a14544c64927927600aa487d1c511f923ce23389b491635cec2e189a48f9b0bd40aa45258e4a5eda015c52500563dc22e1c46512fd0d9639785f0805700ac2928dd1131a0d841b183670b861f341b283f911623e122e1c36306ce148447983f31f56111c7cc402b8056170c20d898d121e249c471490f921e266a493d439013e246a487c52512aa0f2c4d3402b931a00ac47148b1888e3e021b2c36106c60d941b389968f9b0ffc1f889548a430d841b18367239e111c8de402b8a4a0d841b1802b0a42243c3e68dd1088e26c44dc89c70b820fcc8de47cd9ba20d841b389b91362271c2e08f2a8a431484458897e8a4325543e6852106c20d8c223897f1f020fc41da8f991f2e1b74aa248b186c20d8c1b38f9307523e12015c525013e07d44588931005609944d3816112fe138423589b526c224f4493892f02366192458c5c31162246c4dc892f286626c2498c9311a0b23f4236897e9263106c49888fc92ab0d8c1b283671f22111c7ce4931822a1384253836506ce26344d8893111c6266c0fa809f016e175c68289a72796170c4aa89b90686057c9dd8d0e9a0b05841e58d0528a143d64da846f11f91496292898c939b47144d54525934a3fbc4d289cd121e5e6c4da85159ba20d8cb53871106ca0d9c22e81e90832078438584a52f36149428a89a7133626c44dc8627079617a42e08659242927364d296a706c60d9c22e871106ca07a420c81e10e1612944e68345021a43d40f989a7133626c40b083cb0d2a528ca2850f5af0623f27f7d78311fa3fbc23a89aa9fdf5e6c4da4f7587964eb23e4cf4b230a0fcc8cd402b8f9200ac4d24991935611a447e402b805626443e68f71894e26ac232897f13620d841b1892f11c61764a5e95728f9b1f34487d43912351f364dc898d0f9a0d941b38f7109b24f2c4b58325121d3dc67b8836106c6374447189b112fe24bc39085c12c9253544b592d30ea93dc6458841b1ba2271c4d383cb13353cae1f991ce938f23cc2e089b091e70d8c1b2836711e524c61b1836506ce11b448d897f116250e44d3898d083626e44d88dd1133617041e588f3a406111c8f447cd8f9a23cc1f9893093231f244d289c7005623cc49889910f99271e196896a93430584a8c4997a382111c8da493186c20d8c1b3917b088e45da479c36306ce3dc42238f7490c7027caf147cd86c60d941b39187088e46423e4c36306ce4c54bcd978311e61f24bcd836306ce11740f483652d4e1c4420c89a103c21c2c25289c70c6604344e682b90f9a20744cb940f12611f26b53863306c60d9c98a979b2f061174479810d139a0ae43e583450f920d8c1b3845d03d20d94b5387110832078438584a50c66269c4cd89b909be1a2c38f88630bae26c24e6c36306ce4c5449e47c986c60d9c22e81e106ca5a9c38584a52f065e6c98a893d136a23f44d38345238a137c4d594391236238c0f981612c121dd2015c4a706c60d941b3831f00564c54b53845d2f365e0c38581e1094a1f2449e89b511fa269cb3b91c50f9a26ac3c5943912360584a3747c9927a26d447e89a713725f3cb3b868b0e3e1af444a87c880570c7c292802b0a2a27344d29495136a3cac31790f511fa3fbc14082f3236d3fbe7f782a9223543d679589a5238a11b44d5897f11c607ec29285150c5e26e44e6836106ca263487a891b1162106c4d389b11ba2266c2e083cb2c2e0aa482150f59372129c1b2836702fa03e4a2784d927962552795c9a5139a0d8c1b390f511fa47144d594391236263447180f9013e3cbc2238f2aa1eb1b5436d9495136a2694292802b21ea446c14082f30c8e19fa87ac4a72a2226ac18f90f511c55446a4a89b5134a2734292802b04165a6c14082a91fdd52564d289cd06ca1954ba5846f08ce25fc47e89ab292a5f3ca1c85c30836246c4d3898d11c6266c04f83cb05523cb2a4ac5150a4a18b4015911b1c7e0a02a40c68b0e4a1af22d0c07b0b4208e288dc36306ce446c223910c9fdf0d8c1b38fef088e3faa960c647296948fea4094aea36f129c09081530416238c4d590f5a73225aa0f3c1e70e35434e32382cea1274aa41ec4ef182da0c5274ad1890756468a21bc4e109be10da685c53f2581252615282a320a524ee013801901590adea4a82b723860fe47c3451daee214748e183f71f0d237686d829722d1234e2028424856f0fc415b451d87de0ff47cf42b787fe3e7a010c52500560d841b189491e1a08b41148021055a0adc8a59093055e0a0488242b780420ab41b0836312923c34114822d0a4a00ac15b83ad2282421c157828121f10ade1b0836312923c3401082ad045208b4292802b1d8a3a5415782812fa100861b0836312923c3411488dd00420adcb79893b11a50ade01088dd06c20d8c4a48f0d045a234c12883ad22fa0a6c8a0402186c60d844a48f0d056e08a428e802106c625241b088dd1e1a08a47718e95008614fcb9895310f5924ee29c8361006a0eb484390d32e6123761b0836312923c3415b82290a3a3bc46858021805600840138019127638ec47c806d11b9342e1b08363236e0d948f2894907e20fccb7982531f29274e112822e939b00ac00c90f492930adc4bf49458a6e58aa494cee31df6))))) (q (q (q (ReplayFast.packedGroup 6 0x3e421b2c5d906c913d60ff84f481b3018406c519187e6609a274c4e9307543fe10292ce822f045cbda41438e56050a864c7312e41071e2b581c68f870814a62443b810e1f0a0b9c173087542f632097a8a1570efc93a49578a6643220fcc1f926b5050e1758142832f07f40cb48cb817a5c4a053c72b014d0aee15d87e48d7723844b389ad04021aec4654933a1fe003c7a648d7a5ea227235dc9670642259c108820f0d764d6449588d712ae08042ec91992e920b9c16c89329fdf17644b54de78e6a4fea465d39f119624aa4eac28f1f8523d69ab88f4937b4e6c97b8262930702d4a65490380661482477c5d92eb923ae0fc930c91cb1764396942f262523063f4834e8d7724ac8c882d70d7625dc4ea88f10bb21cbc10088e48d7746444b386bb03ee08040fe88d1119e3dc417782f511ae23540e188ee8d77259c392919105ae084410783570d761a1c37a868d062e255c8cc88d68d77259c392919105ae0d5c3f0892b068e149c28b86bb05de0bd419786291182260c48188eb11dd260e495820d041e17644e8861b217a096c84049038fc21c94495834723322744475c6390c36379c43048c18fc21c9449588c11286232e2ec91988d77259c392919105ae0d5c3f0892b0d76230446585d905ae23968cc83569197240c4de8942918324ac108820d11d623542ec8d8f1fde45ec47288d72d6e23ba35dc9670e4a464416b83570d761fa44658983119e23043f087d30fd21e2c4b39191045a0cbc85588d7105a3dc447388d1133f12cca37498386ae466449580b506ae1fa41a389030226075c6bc84dd133e272cbdb841b00da260a465c92b068e1bf42ec88eb120602d408981d68d771f843e98967232208b44958211041e056c18a86bb0bb2255c47588cb12060c944de90ab128526f6108820d1b1e45ec4de89d108de5c9a35dc211041e056c18a81cf039a1f8c44a87e125ea259c3929191045a24ac1a3826304c221842ae91ab235a18fc31b832f12660bf475394732aa21aea499c93322f6256235dc725006a084c19785390c3e1aea8d6c8e5233226f28d5c7e10422083c0ad83150fa608346c791ad1182235c8d588d4a35b08441068d8f0fc2083c0ad83150fa646644a18957119646ae19290aaa3331f9c44587e90ee224ac107973d1f564fd28cac6870d161a34b6151918a4e084428b862f233d461e3f092f50fd20d1c05a8201113a0ad40eb4fa7860e3e9c18450ab92560844106820f04ce42ac83190ef060e3a9c11a82172b8a00d4bf6879aa2f7084410682f121a5446e3f4881d281943d601e8d229fdf0844106820f062e0c5438596789f5716dc4974fa7846a17f217fc1232f4d0ace2f88573045d0ac617f82b105664b8a7cec20112d52556100872f12a93e4e05b840893870804ba44921841e095c18f8523004a0fa47ce88eb133e25c449080b70402027c06593c30ed61bbc392881713aa101c7c983cb13853e761078257063e148c01283e912a23e4c4ce88df11e2234446c85d70b824f024cec99d122a249448885c11c530804bc4499d813e07d44ce85d7016e5e1c7148976933b268c9ef896492a30c7c4a883391f563e7404f81f51f4e268c4ce943b12c93eae46f88f111ce4e9c468495192a2237c47388d111b2235c258899727aa4e7a4a8cf9d013e07d47d3899d12ca2544258872f15c93e9e2eb80b72f0e032c4b694150ed53e7648a891d1222175c05b83cb040256849cf4f938a2e005c264927b11553e4619295d69f0b46b414b90ec9eeb0844107833926b13dc6108820f066e3bc24cdc4b727cd1bce37982b8905b05e44cd44098e565eda1c1c383102e20b420486f92c413cae04392b8961730e458584b31865374619d81ba9a0b155c299858096671c44382867a9637190c2b849cd98422edc6148c1f0afe2e424e3cbd316fe2f545ed857f175926e695c93f2936b0cbc58d49b1897222ca4d5c2430639269e2af9752934b07e40fb81f5141d266e108820f0d4e0c724cbc1f703ea236235fc4b90d7d2646252849f0d36136a4c6c32f065a2cca4bfc9d9069d25ae397957492ab4f1cba4493d80da5eda49dc53b06e124c6118892f812a095a47ec5d911f9249e05b93da92374a3c6e0490f8e1a1b8a480c7372d4123f610a826291e7191c16948ed806e23b2332c63905c21992471d2551ecd22c638586e28faf476c7c583f7238d1d36b0b8fa723960fe47c74695a32a46648c183ef2355170e1d384268a431d34038451583fa5d221b3c8610d221a4c955402181f2524a00cc01900410d8e29895d10aaa4c3a126c0b71ee900ae19782e71089009e10a938080330064bc1890f06c60d9c00c845d03b600acb53870309f65e0c4e689008033093428a802b004e0064290934b015a5df2290c9ab134a119c45889b486c35a3c3eb424d849a269401594b313561194b9d897e849b14540be802b134a0d8447989ab049a238c9a5831f137225ac20d898d136208044cd85c12f1114564d2802b0a2a43d44c88d050e6e106c4b584fb13b20d040ec81dd28ae23f408a891b1362269c471899b0d2a58244c681612d29145687a802b29662642015c5150a4226942e1802b1355148601589ab2e76145447989a486c325fc23589b4805700ac0138019015a2634a1c8dd10a2a2694493836106c626c44dc897f0b821484b2483a91ded) (ReplayFast.packedGroup 6 0x21dc34797ed0856122a000c92b0c6a080c2568485090e0004a52818124c22164b38400186ba080c49580b50e5a13742ec86bb063e0d1c000895f2ce2249c29688530062015497a87d310c2200c7d3826280030e0439684dd125617641a38211041a00042f89293111e221431984491af24bd4086844b04c500062968555075e4a5c43b887f10f24a343b387411a4616040008467071518d61e98203016a1cb42ec931327ae1efc97a885b0ee222142798887019a53542f880310a5a546a2f7c381125617641a38211041a37542f79425111e18cc2248d79021a112e15a82d508c224fa0c0c203125602d439684dd0bb20d1ca5294270ed650ac22592f510c2098c15a858480ff156c4d6805712ca4e540ae892b0e5a17640c087bf111e4c4ca6a85f10a5a01fc1fa83f92bc5157625b8862830324ac4b28203016a1dc406580cd0e5a216c27997b109ba0d1c9ca95e100f60fdc1d8855d0896075c0c084c5108e4a3c1ed8d6f11c9157605a85d90aba221497a931304c635bc941887a8abb1764a6a85f107b64a0ca74455b91b2015c47888df02ba24ac4d685d90d760c7c9f3939b040a5d743f487e10fce207497a888b281a501c1b283f50a5a541c46884ad00ff35bc947927880af23844d6815d0e5a24ac2ec86bb063e02d410193850ab6015c2f7938b27f24cdc44788850ee2207497a80cd006224aca88896480af259449580b500ae12e498f85d928da214c97a826300a61f4c101872d10b616f426e86bb063e0d1ca32835b232a219c992815f1f4d015e49585d904064e1405a872d12ca15749d2892b016a176410193850aba1efc13193130b7216f439684dd00ae207c3b980cd0196014c461876280af24ac05a85d904064e142ae87bf04c64c4c2dc85bd0e5a13741a393952bc20d7403f80570c6a0ecc3b194a52bc61dac25586ad10c2204431e863b0b0918d649587bf26264e5403f835d2bc202d42ec82630aae16e42de8203270a1cb426e8347124e4c7c1d784ab0d5a35bc4088867101618d443747638fb21aec18f892b068e00c44018d230d1a1d8443397ed1f4d15762dc820310b61dc440e94a9019a032c018939500f64a721a8c5bd0bb2080c9c280b50e5a13741a387e90fc2216c3b892f52f6213cc06680cb2626098c3568031077601e42ab835110c1156e49589ad0bb205741019385016a1cb426e86bb063e0d1c9e6979929964f9cba2939b137a16f435687e90fc21f9c430877125ea222c2ae875526260d9401883bb00f20d4632b876282bb156c1a889ad02ba1aec18f8881133a244a440c55b135a0d440ae86bb066e23144408966918b24ac05a85d90d760c7c4d1897713321cbcbcc94cb2bae0fe488d48818e4224ac05a85d90d760c7c1a397992996575c2e085bd0b721fa43f0894f130e23143b8881d25ea1f4c34684e30eaa4e54989826310c200c4029807b014a3e9cbf687608ab7057435d855b067a245240cc6bb067a247a2adc92b06a202d44d6815d0bb21aec18f950712221cbcbcc94cb2bae1fa440e939507f2244a1a8c15d135a1aec4688351067a23c21a8c8d90e4224ac2ec83510fce222cb9e85c111b50d4635d831f042208341a8948d05ae0b64467935711a90576470892b016a26b42ec86bb063e0574355855b27221cbcbcc94cb2bae14b404f87e125ea4c4c3dac8811ef117ee2c08cd300e1156e35d824f04a205f4014801f004a005c4b7892111f505760ae817d067e1aea0aec15d1eea26da0aec9ad0e4220b417c817d1256176435d831f068e265c4a8815d11be239c46c84e30172058434584b327de0d5440c85bd0fd21f843ef881d25ea21849a793d1280e156c2fd415d905a0574259898e82bb0be40ae89668bf717ec5bc415d925602d439085d90d760c7cbcc94cb2bae16e404b809b0fd21f843c58771103a4bd40ae87552626098c029932d0f6a1d2c1ad95e1118d4c9635d831f129a20b47ba896d12ee05843919324939320b47ba89c8a64b4c941549518aa2350349e8940727020ec46b7881310161d7c3fe8daf08d221eaa83c33d0d7553165c58150a947150c317458d80be57ea2c3c58d0b0e14a2a4ac09f25cd51ae0bc86a7296e110418c4f9d85ce3e72a09d19707ea46a26e8c16d1ba11bbe06586ef28261daaa2bd50707d616bc372544f840e4d240db456dab3e15b2a1dd86728c150c605e802ca85f02ac05491bca85b05849a788432ca54c7e101931ea82b150c30386770c59500e22d945b0c920a029bbd2e90a224dda9fdc69b0dc14fae39085c128d54f6e38887050cf94e1625a9698911307ec036938511114f5619e81bea7a70124a6f4585ac4e5cc22c1c58509fa160a9e3c0332a794f062b397a0a1f70b9cb9994d28033006487d53bb80325c7a9d6c0192a5d4e9e00c9850a6b70064a01530f8032612a986c01930654c2600c942ca5ef0064bd752ed80325eca971c0192f7d4b3e00c93d2a4eb0064bf0525f80325c72435c01910d5497600c9430a4070064af251e9803257fa8e7c01927d5017600c805ca39700649844159803205620e0c0190381471600c92eca383006492e4b8b80322e2a8dec01924bd00b600c802c8a53006429446f38fca1f843e587d30de546de0148017020d46b61fc83ff210923d6108820d11ea24d28d5c10b067d079e0f281e6a33308041ab4f918e4a)) (q (ReplayFast.packedGroup 6 0x10aeb758b1088130d2427287350d3a4f021a8c4b511650ae639284bb013e065a15aca6108ea2db2138d403024e1172134c7f50fe2220c3a088ba846b4ab49e541d38fce222c39085d9279a53541a885f0839f1a1c18e4163896a4f9a0aecf6d052e3d22000c0011359007e1548fe48003000439789668003259c35d892b081209c418f956f0fce222c00f815d0002252c035893880031aec00088e104e20c7cab787e71116099c4c486bb063e24ac10894d5001e4f120aec6bb067a245a00fc8e102c62622000c6bb00020ce44a940019256176400f840904e2238405a86bb063e0d1c108820f000225dc4a5895b04021cbcab78f7113921fa43f0892509be05848c381d710c2044c343890b063a0bd498b4001925609c447086bb063e1c84000894d067e55bc0be87e71116073c035c7210b825352000c40904e223840008405105a3dc40ae806b03a625b40b0891083a7074c48e8163131d074e390892b0bb21aec18f81612622073e49594790bb202d435d831f278a5e64bdb80311005057635d831f125624d44a0890d2ade51e40b187e911461f7c9d4406b9ee220b400f827111c205744b3892b0bb21aec18f956f00d61bec8c3406b8d760c7cab787e50f9624ac2ec95f504321f843f494790e4202d403581d309be0ae448e88c9278a5e649c897b70b7a09a2035c2010e4224ac2ec80b5068e075c430811302361a2c4dd88ff123a191417a93cd296a270200fc40904e2007c47086bb063e24ac1a389d1128e176403581cf12b220b44e284df12e63dd4397956f13ae1f848c39628839f01ac204801f128e274413888e104ce24ac2ec86bb063e25cc397956f2bea1f8437981d3056a53444eb833d124626540b1c72f0d760c7c495809f278901ae495801f13a217642048947119a09c447080b502ba000435d831f0396073c0ad816312e61cbcab794792bea1f943f087e704321f2c445842b137e08d44ac826702be0ae449186330c7a0cf49f889d7130a4b849e297992f6e56e42e0806b0ec2348a215c92b068e0844107863f10c25b44343831d12b1058e49585d9128e233435d831f049e25cc17b956f28f257d43f28219042e1f2c0b18959046b20b47b889c502c2248a0b1c07d039624ac108826702c608d415c90e31e9218f429e803b25e5102600f917b136509c600f8211041a0b5c13890d326ae241c172897284e309c44b3892b0bb20b5c47086bb063e0834100872f273e1f9c44582b284e325c416c89428053191433f401f803e0b5c17382dd05d223d200fc92b11c202d40ae80010d76112c1168251049e12144d685d90e4e102400f8271244617c4b0c802884e31c9c49585d90422083410785790af615d41388657219a3ecc9129123214609a60298268803f0844c308f1d003e3c6a204c92b0bb202d435d831f118657d42048f9d0a12140c005857b0a4500a6393892b0bb202d410884eb090e198c2bc857504e2618478e801f8caa24ac05a8029003e009400b84090856106c47d896f08024c7a138c27100a6148a138c92b068e0844106820f20c241bc85382631ae21674ae287bd0f3617fc37f4269806201e42ce8271236609a413592f284e31eb43d4874b04e21e62291d5c5006a1e6c3d1879d24d61d743a091b3055a17ea243c211041a083c32b90d1245a3c6c8958487214913ae393892b016a0844107857b0f7243449168f1b2256198c243c5390b3a014c2fe44858d76112c1278251045a187430d8211041e0a5c24284eb090e42c432c90ae89d73d5c32c8f52890b44a432c91208897057435d82110896121430d861d0a4609442754523849e1aea275c29721c23d24243c00f0f6912160ae844b0002101435d8211041a438c83b8251049e45d47b697770f361ec4935928f19de0f64133915d2e62102c8a9444b8422083c8548297217111260b0899e82bb145c293815d0c5910ae4b9895d0af625c21e9c72d0be1057629385170c5e057435d831f067a26244b3899b122d05760ae899302ba272c47486bb063e24ac1e9881912de027c4c143d39256176435d831f139e1704bcc896e87a302d498f415d8002106c35d85270a2e0574ad1941e82bb1cdc8bd85230d76094400084eb0a2e0094106801707a208bc33683d3294e13ec0ef971506fa057421588ab081a0fac94c882d0d360cfa215c029003e009400b893905b223ea1e9c6bb0a4e145cad143d18d760944293851705ae19bc12795a302bb149c28b815d0c5d0606259942c82bb005c28b80010e6e0df427d81df09d61aec4958029003e0094362871b081a22ac4d6896711b625e447c872f016a24f202bc1f50976343a000c6bb063e24ac1a389ad0bb2057426e872d00ae156c05a820300fe0004bcc94cb27ce5d149cd89bd08021fa43f087e70ee24bd4445875526260d9401880530b3a14b42ab83bb0b8e21dc43f88790f6249ac3ae87670e8233bc8d980711a4616040af82b10ee901fe10180b50e5a13742ec881f102e1f043b98853110a4c4c13180cd01965ec427994d50be2014c01884010b3a14b41dd85c710ee21fc3d8926b0eba1d9c67791b300e2348c0af9870800326b402b855b12ca0574101892b0e5a13742ec93952bc201fca07800127124e2c24284870bdd0006495863507a20f4c1ae80b500024de498f95e32bb2214c01880550a5a155442085c72556) (q (ReplayFast.packedGroup 6 0x323c5e2832517e1225e3929583112d2e4e5c98c38a3172a3c2368bf884f708f413d83189dab462c76a4f01a37a117a731cf011cc60fc47364f0187fe0fcc780408d811a0902a22c4ed291e349a8c5d1a90aa2462a310c0eb0c4150b632291169f4f3e9c38d542ba5c6499c360871aa84b0c3c13f408f811e0f9aa08c49109a1502ebe2943ca8131c3437254039dae0ebc768456d905215b29fdc8e722f542be97c90aea7f30c6c0b88959062d12062408ceaa7af12e458253c197ba5d1462453a5989210aea8b842a95cb1cac57248d191a25f64294536d869207ba585c045118912ae58584ab2dce2c3a9b5c05f02460e92817d02f18994c0e287936aa4974c0c92f42c5858a04ba4d3c35b134d3dce7b983f924954d3e26993fb09b54d3689c8f5d07fe44ba9a2cd8f2fb6516a99bc5630ca5383e322812e9c0f31244598bdc91ef383c49f88f7150d24fe49f8e06827f253c09f83b7257d4c9632782d09def193c9e44d719dee35c298fc0492f3907e60af81f8968b193c16a4a5b94b60ba45a24a5b94b629a2988ca6516e22dd2981c04502a94896b6692249dfb150c36288cc8d430c743508efca603021c20c52a595fa0b7456e520987de482294ec7110e0a19fa94cc6a10d4a4eb287bd0f725614a4e38a81eb08c14a0e350831ca4b31c2c92c5279a28e3b2c1d69150a4cf4b8c33d4a5b85ba296a92cc5b50c9d494607489588d4f1a9cb1a51cb8c8608927bad7c528e92de600d8b78977716341d24b9397763dd45c95195ad0a2aea8c3d3631e473c8c94f517b8b1a0e8a890c023017d446ebe2862d0a1e194a866c6cb0d3607144554d979b2e0a0236ac6cb0da942e6327871a890f121c6245043a0865d6c1dc9746a15f068c4554c35986a402a854cf0f23ae0ee4910509d8e66231a821cf811f160ecc72f4271a55a09c232bc657151d3e9ea08864d0a5125de4bb8bfe98072a245f6846917e127064e08c029f4b5c4473349bf970e26fc5ff4f75838630da7b8ca41147e280c0e18a069e6f2f5c0368a8e9e5b07fc4ef4efd8d4a14a25e9c51917a53bde7d28e570272399a750cf6b1ec60fd47b34dd5a0b240ac1dc8e889b433c8445546d58daa1c6a6b8cfa51cb5356e7b286591ed124fe49f8d5a97672ecc8214d6f9e523cdc1f88f2c9ab70b8c5c04d0f840e06e2669c8e70741193e327864b0a5129de31c8a7698b716bc38d4141828213d261ac29521c130c6a08934c97a7147c3294b9b8cde19d438d4b8d87760ebc7304b79804604ba586c8a30c611ee63dc8bd6957f2dfc16e8bd8937f0b8c54749bb937e04f44dd4aa59cb63d7c1d68f6088b3017c22c49c99d7644bc1db91328cb7272432d91b10cba468a32dc65b0cbe469a515c207036d28965129181075e45da512c3a9076a46324ebc3b91d412746b2e961f1dd20eac77b49cfa5c619f24e5cfaf2d8e3e1a4e4d13b226e196489949c58ae247124e0cb8d05c62a524dfce7902723b4a4ddc135202d26de75d9741226526ce4c884d2935b1ccc37049ab8e161c0433e49a3835606840f7499fa2760aa47fd427b84f614a24ced2e310fd266636697c4932f106421142698cb209a4b08499581ca00b24c7c54b1b41261e4f280f913ed261629985391f75260e8e286de92a34c344a8497997164b1a4bbc2dd170d25ce049802c92e308f42da496fa37a11724b6d80508f1259e41d847892cb1914b54495d8b364a924adc2a9234d2566451828092a711b464e49518b5e0fb24a7d34505520a54891494d852a0a7486d44ab897212ac584494b8cfe1904140445988b251124a3ced3075a46224a1c08f07d525062a08d58927f0b7c1758b9a927311cca004935869604840f7492785e6191c2c99116924b02ec212492385ea24861059250923f0f7c351983708312476185928092371cd426484fa8927115424884930e361634bba49178a7e59aa48ac40b26c5244e297926692234d5cb2f8440921b14ec9b6490b8046041a483c8c511ff06640f748fb811a07ba47cc1f705ca591a47ac3e907ce16bc25048f18c8a1a0a474d78b0c4d1636acf858c91cf567c9e048e5ab3e5f52470d59f2a05168eacf85a291bf567cb014621ab3e188246dd59f2d152366acf95ba91ab567cb2748d1ab3e5f22467d59f2bdd2336acf97009193567cb6a460bab3e182a3c3d59f0f0d231eacf97de918b567cb0648c3ab3e582a45dd59f2139228eacf94089107567ca4440ebab3e03aa440d59f28150176acf805c8cf3567c33c487fab3e472a43cd59f253121beacf92588e37567c38d41efab3e07ba431c1f7064660e49ae48479dfa3b7c1fe8e62905b4b8c33f481fab3e16341d048198e6e6082216c6090859204648d879a9007157c3cb47f1836204123efca89157e0c9454147c18f3a1d04a8f47b997a611a454247b58b1614a23d4c5f92b711dde28d862c8eeb00d4a4d93030ec11dce1ff8a728ec70edca4e4761806a356a37fc01128a51bee2a1957c8d5b0b8c6d7468f888e17fca8694e08caf0b6c5c3463d93560cfa31dcc390bfa2a9207dc3bb00e21ddc07d4635961a30d22ffc44710f517f62348473186117ee5718b9f095a2e822f7c053278d16f6596855b9652119c598450988ce3252275d86d17ce0ba454344e5945612ac5124485890a3122243d3011889121662784ab188d112e25684b918b5) (ReplayFast.packedGroup 6 0xe761ce839f0a32362a4e5c9cb304e39ac1da8e5eb04f0edc1dd8f8ab0433b341db9148b00b523c8c1cec523064502bf0c01d017e50daba5c6432e9529c65388a8505b62dfabefd2df18615c5e20781ee9b130a3c6c445b18e4a6152188c3110b614e7662d92de95bb04ac56e530187fe3b92922c0812601462e1529148a3070eb48a54add817a5c5a528cbb51cb50b8e5288add14a60b8c57e516d984e2a6c1758bd0a2b746649ce93f4a2af022c0f74acba2ae2b2c547515785d20b945ff513fafbe3dae7b583fd07fe45b27b5cf6b07f63d9a0e2d4872aca0712865d3352aca023a69fd2451ede460c200917e85270a4c1538fe495970b9c5654c31986244fc1fd91569863451c8b683ef22b52a2e69f8c308f731ee48c5847308ca2a2a569cac7159a119c56950c39ad65aaa4ebd0cb13ae430a967c0ab01524b3a89fd14307ea44fabefd147228610047af57d996222f741918bbeafab182c21e57d1af8a4dc2be7c29f05123ae2bdfd7bf01595f2686b829722915c4e11e8528a91f5c4ca478ebc928f251c8be57bf810e08fc2da57bb94e64502bdac0bf10dd38de3978e36af67456432c915c8b6316c435457af88de2ca2bd5d43705015dcea4e912e8be7048c7d385f30e226174bb957a980922312bd0d2ff2e015e7e1dd8edcaf370ee43b95791a6d60f1abc5c45908315e2636d84daaf07159420c577d80260422bb8c20f2e215da62b2917aaeb74dec0aa5753918614a2ba5c64507455d1e1f89204ae834ff4294573b8e36239c32957338c9e0b3a2c3c5870b5b16b42d8887892cf1fd432c8966995332a42378c9cae435dbcb9f4d5b9ab63db2b8fd363078d5c761c78422ae2b45d41548297201618c487057118ce619b4b885713876e0ea475f571190fe5f14a51570f8bb24e2ab80d133054a45a2b79d437050558d614092ad22293ca6794917f2c6a061c7b756ebae920d5cb7d8ca6a7db26349f64e4f9c9e4092826c32f191d393e14a90f895e3447414a904c95cf2bc45738e4f17ed5a66b4c83a2adcf1a9c1219844adab2f44614833116095b1e2238584ad8728dc4f2846f147d5ade2d19544ad5325ac6015643ac863efab50d76916592f7eb508bdead4f2fb45fa846f15115a86543846f17cd310e6218c3d08de2a9a56cc5d90bae2b62af2d0bd0ace50aa97ec5cb2bc92fa61928bc6936b26d45f4833315e926d619689b49f13323c97e8c809e535a847c481891e515a860c58185204d5a663d588e6ad1f1b3436090b8aa330784a8c41ad835a068c0f7568b8d7606bcc1756718d021914c319117131d59be38a87090cf549663889258acd70a0c99788cea86f03a4a1b565d90de041ab04d173052e437a92ac7370e6a18aa4b1c73712c53d8eb33829d1765238e92a88e32c120fbc7b1564fac065c3ab23d009052a437ab1ad49d201d35be0ec966e976735bc5d983f907fe4082a02c533280a084ab15cc5b07c958a62e08c8eac1f583c28f97baac4f2bec304936d81da03a49b6827e98c7316c1f54aaf955e31542378c62ac431ccc33e561f953603e458243edb02e123c0118aff07d9586e3179619a65e5f1262dc5ab18b5573e21c8d94ab87573c54d4d05ab863412b0bcaff307d5836312887e91a30d2c32385a29063143c41845f38be62342b05ccf707fe372ab04d2551ebd580eb0191450752453a4e7c5cd139d580e1d783b5227956d602195b4a0db3cec007906cabff309454d8b59172236045e855fb8e6e19eaafbc7330dc557be0ee8418a1730d2c85c50bda17a4eeaaf2c5cd28555766b6b83e907ce1a8c5cd55bb95c62bdc52a8b2f1b022b6aadbc48f2f1956d601d803f1e5156860b6808cab3f1c2c380867aab073c84c228cd6aaeb118422d8127302d55462ce89a6a8571ccca15553d847600b2a9ccb2d165211a452a553183be06daa97cb5b18962f745cb8d81155151d63138d5f28e928a628f97aa9447278c514846f1445546ea8d82a3051e3fd2a8dd0ef052a406a858d0b1052a3f8aa8cc1db036d09a61dc8268a673077499c4d8183fa36022bec3af0af949460f59250889712dc22553eb895e4faa332c72b0cc94bb697b92eca89700f4a2554258c22509248fc5df123d071e02f81c682e71a7c0b95517891e14441f580230a26110a2b6c2150ad9255e1548956aa231c842f540cf82da033a6c0c5d91b0115f6297857c8d7f07f4ada443f8e461afa1cac39528b503be077843eaa1b081cbcf525d84224972a32d44528ca2cb2a83c2a3054a403213dc17104f5540e7e4829520c93fce7f98be6a8df057ca3754e185a25acc8e054d18d76473c5155325a64a083416654a9950a03e457953ed97ee0ccc57b471f8e3e4fb2967d6b3259d52961748bf4972b0b9c1728abc957f2afc16c8b9497030b9c16e8b80a937317c1738be2a91f0ec489e548984ce057c37954758c92116a4dfd49d2281242648489be94f308ec18e46578cae0b9416c8a7894db0b645364a7185b20b94538515787e2455a13dc6bb04f60c6aa1bc0ed03dd391e10d94371965344e68983fb07fa346a689ce4707fe344aa36c4671891304e01181752b6d2ed675e83ff1d952ec61fc915695db2bb4196832717612bb657c832115d92e3e6088bb51826070c5c754658976323a423c3f7108d50de1db8cc2832b50dc0ca5453abee405c14a90ea9873)))) (q (q (ReplayFast.packedGroup 6 0x579417b5765878e0e9c35d85b7311a108c26d84d308164eecab2817304fa62e4b9ad76715de1764703527f8b4e577c81b808b104d178e2e685cb0d8e5d842f188e71f4e071c93f83a4a917052c0f749499c86052c389488391060d2c0338251048e522c11697652dda089c17882ef2d425cd4aea84f9129204140ce9439106245eabb2d48b1106091c12885b7044e0bc417796a12baa5d94be994391c6d5d9691190a31e2247642ab80530a7e148aa45c883084d3d2e0d4819d03dd178e36388d911ce178a703cf291e960cb41938bae91070bc41a58067048e0944129948b145220c411683c71c0e089c20d84f905de5a841d2801d00b604a4b818011020e220cb9bd6f31c855c0e00e810530ba390ab50cd8f2b3b449c94f4e0789a2559425383c705ae0bbc211838f08165cfc7038bcb2e05522e1a582510d7617342e586c70da6193c38d976128cb08b41e3490b8026242a9d2c1fb2ec94c262b685e2a2f31364ab28ae72dda56745ac50e5a1ca62aca458c8497d32fa464950e5aeae17642eb8b629edf3ddc72e87631edd3d2e5978af704025d5a794c9ef141938de5828bd1184a301c5ac8e371431349ea4e8cb292e72c446258bdd189a2efc39388628ab7024c8de439b90623564252431b88460e4c209840b12e5019e123825104a616dc1168067037e0c6c17882f52b3e62dca4395f7073612eeaff8bcb2dd90e6e1d398ba8637094c1288067248e495c0df822d044e1aec16b831b09760824a209439294e06f4999870302d6156c17791cf0842018c1cd8bcb2dda27322add25705ee0b54514988a8977109c18dc06704a2094c1d3831b041250e49998a2931162f2c7c28f4b21ca0ff4c56431b84a609440339257037e089c35d831b040e03fc0de93091196108a18dc22d078e094c16b82f708465dbc20598be80cf08b412382510636019c17882f52b3e0414afb93ed1c865bb4c4198a280cf0c6c116822704a2094c25d8067084e1cd427d86e3317a082c210870b0e1a15c420583992baa61846038b1117ba0cb4b764067820a0534033842689774fb4b7684ba8637094412985b7074e0c6c17882f5020a3ca4add431b845a091c128825305ae0c6c2ad82ef1a4e620c8bc934b041628a408e5179874e45e49d28e06a2f35a848bf82a3293a409a2adc31b074e094412985b705ae0bdc2ad841b15b23ca6a4e8f288ab7091c1288e43224e4a7c215d73f30a90c6e11683c7048e094412982d701ea041493b82ef0296349c71a945d0c62449cc41851b0a3e1834308845f2ec20c6c38d8fa1074a056c38e841b28ca496c2158b2d17e25cdc624442b8856156c703809f116d349e1d385b71a4e4d2cc538ae731663e12693d1791a4e3e128bcc3c73182108c381986d1f0a4fc420591790ab612dc626846718896306c4698bcb17f5cfca32c51d28c962f635d85cd238a1b8ac5dcbcb31735274872d0e5052e4612c5bd45d0c6262a63089486938b1aec2e689c4af5728a421084132f550c4e0f783132de512eebe98c29160a45fc25d98a8b16762ccc5658b5b156186c5fa8c91147e38a463758b3883662ac25d98b1965e2bdc4fb8e29163962be8e082d4b15b5f1cc5456a188565a824e2c6e30e1a2712c51d6d5314536065978a5515b6360457158ab97ee324c6388e2914812b665978a5515ee2b644f89756b15329cc8c258a7862e0c5438081d909f5629613e88e504fe50dc20a932eab3b30945e88b050bb25672c51d17f2eff30a458284b3184145fea4e917ea5434a84b025179b13631247a583f707fa45e25e5d77f17ee0c845e558a188565a849d2589f989e2f741928bbeb13b081cc45589b97e26254190942317896266091845f31231c0cc48589788ce2fb2826d04d17e1598694f973e8c1f55943098317062a183cb305893a3b63ed41f9920ca8cb624c6244d27a8ca349ac4acbf1065a2cb2c49cc4b17ba43fc510588db11a0f1ac48c70b0e223e9ac47c1bd02d6473ac46c391084504763188281023a0542893d1270c25622e0df93332b29621e318925102a1449eab292809f0b449c7c25883aaca51a2c32c34730c961f604f80c8b0e761cc363987d04fe4cbc472587d86364fe40f1932f2f5561ce51484d92aca09fabd7d7af16616176514985d09b1449e152828f224d61b6c3682a5051e448ac36d1a7052e43aac33c70b0e221c547d349438b4e250a9b6d36d050161864a49702b0bb55941414c8191ce14a2284cc810a12323ac2ac94912b7256c80b585196662564721584b974231ec5e2857f190560ee1f983ff24215d8e526809f16755d665f19763162946fe5a982e914b923860d581a111c11ece3d98ee90802397a4bcc979289d1d0e3a19759237e0ecc8f044a5a61a12924d3c601134d4d569aa82e705b22e92ba0d40118914d565c182dd17e930465e682e7182143c661b82e717ad3f9e1ef864e8cc31cc44d042a18e524d543948660851b43c4150828d1fcd43c680f828b21e1220644097132e8160e61ef84d2b06f082ca215833a38a1b82c17c58d03de207c05d802c975316340f78089005925de4bb82d905ce2ea2c13c64f276936ce42193b892f302ac05489789b1336246d94b8197022f9a47dc08911f55d064409740a08703944674abd957a0b9c5444d8b861a0b320bdc3a322f6006c0bd448d93a2410c20083ff0919) (q (ReplayFast.packedGroup 6 0x4a7c5ca96a6931b162c111822e92b750dc13e48d1acd2116a267d6db16e10e4e1bf83930412094412980672b1a06fc6349587036e133c0f28a292e6d0e4e1c987c9a766019a3e3c1f5013e4b5a277d0e9052e466a1c9c7c906fe0e4c1058a2900ce15242e7824704a24decc37931d276e4ff4b9b43938f9228a403385490b9e5c8c1bf824704a21f1c39b88d1072609fc27747c780ce1f241bf824704a20b5c17b82270a92173c2d28a290f8e16dc9bd927b2d420054721985d2cea106c4ad8dfd2d4e26344ec90e492b74fb44ad47c986fe091c12880670a924dec93d80150f92082c9db931d126a4cd485c47c980ce15241bf85cb00021f2411695fe8f93019c2a4927b002a4dec2e5837f048e094400082d705ee089c116834b0c9e5a841df87350b6e5c5c4e2841b094e4cbc3e494ab02b661546fe96a713b22b64196897f0fd21e2ca4a898703211f261418e42872b3a0c2a8903086ff109c1ca806706fe1f1c12382510a920efcbbc84232e4628a420c81e327fa0bc413f82510a9213be9bd8e42897705ac049439584a261841bf873900ce1524b9185cf0f8e3a540f693b70b460bdc1608e42872716941a4928927f20d2c16085a286ff000403385490b9608b41bf873324cd0dfe128824700ce61841bf825104a613bcc3081bf045a089c03382d705ee15242e583950f920e4c00085b72e7e0efc2b88529214612ec4ad44ef8b96019c36997af09dd5aeea4396ba89df1b1c36980672b1a172c12382510a9216dc277837f85de4c7499a958d06fe005485cc27d1c8513be00082d705ee2ba485c85d1094e5cfc277989b12b513bea0084ef17e56186ac68066b0a3395c1548e6eaf5f00042a48427078a499a74ace95084d464e7bb919307ee4682bd5c20b27e52ba61df945a8f9f00041df8ae90845018e3e7924700c547de8fb8f1095830bdc94f8ac09d2b0efc4cb496f81ce25ba512ca251d2a45f26cfc03b1b3d5d96160830f0e355d661a4827caeab40a414a90fcac6f58ccb1b96c4ae3f1ccc93386d709f54c4627d81db2f4d463e1d58eaa994746148c783ad1db52dcebd78a5496e331842588ca288eb4c445b8847514d12dc69888b7116e508d611a827eacf31b0436688ccac6f1f0cbab53bfac6e3172465d3bf1716232a851c64f04f259e499e4f55a446428c8d98f108f9f1aecc47950c85231b5c3e78f3305223d525e0cbc10386318223ac46708ea298ab8bc8d913895c3e36b934aa24349dc462912102115c0e1fe8a72abff1cdc933408d837a4ccc04655e589ee168c2e754d18b76534426d546d989a51b46225541945220c42a398292e461062a18c0a901564efe10391cf29894e2e3669309ac3218b28e0d3ab253e54228bcc32116953ca65d7832715ed3bc67948aed2ece080ca00970f17e538a66638b4505ed31a60f181dd036d28e66348a3917de38a46424e3788260f1a70fd61d17a105ee0bd8ff2971f242c08391c101ca0b52189c90f078d079e15f82c10626079c0f74b4788365c7a574c94908312b561cc945a8c1f183ca00975718b92736984871a929302eca18490f8b465d8438d48b186422ba20b8d359295605c457d44bb94ae12ea441d203084105ee459975902f51f26382890e8e272f341968b008c1f2f945a7970f17c512ee5778aed28024e2c2ec8b47064e2b521c9c703116105ee62e8b5d27ca2c52033c06704a2091c2db817b0cee0e4c307954126360bc417a84ba8c1f19d433b82510d761b5c210927525fa077c27d84268727019c0bd86750cee585c1e3854704a21aec2e586d7003257940ef84fb311905ee033854728f653bc113862b0c5a1b34301817b084e13ec0ed820b05aa0bda0bdc0670a8e18b4301851b0c561b3436085cb045a53bc12886bb04a60e9c1e3976113325a3c27481e703be32cc24082f7037a61bc93b8fa11c3e29ca09fd7552ad1019e30783931106094435d82470b6e019c11682f52b3e2ccc3a1842725fa1cdc9fc84ba80cf220c17b80670c1e0e4c12382510b6e0b5c11696ed084e108410584f70e261044209874302f65eac09f814b1e9645e23a1ccb304360edc1da8cde82f7082c35d85cd0b961b1c26784c91f4e4fec47393f9263a038c0bd4713854a1d0a307c393110616dc30782f52bfd183e2db83931106094412982f70c1e4c745158e368c1f220c17b82d70b6e0e4c0338421045a252427c824704a2094c0a593bf14520474307871322f2132c77889cc8e275c1c22f84130e2645e2307d7d30c1e543c5de87c9171d4efe2db84cf1c6d49feaef9716a17b17649df50adb0ce117a4a4c393084d178e7a5815082e705cc13e4393874e349c2f1822d078e019c1d38883048e094412985b7072613dc20d84f9099650e4ab48a2930d62524afd82f5215a004400e810730a1252617b98871de22f2cc5a87c931590e4e2f1822d078e019c441824704a2094cc4684230726104c205838f082225242688a290b76559413f809329a20bdcacf83cf267e390a4a4c22d1106019c12886bb048e1b4ca1188d9217a23944a482f68bc708b41e380671106091c12882d72eca13dc20d84f90bc625ce1d38d268bc7019c116888304a21aec12382530bc625cc33d82f52e0642b24b9c4d92aca20c4c3984a70b6e0b5c17b936b02a203d493b83a524fe4fb44b998b50f91178e2e685cb0bc6) (ReplayFast.packedGroup 6 0x4d6e20083ff23b546aea5b91aaa43f487c9bf49d38a36144c2ca89d2a6374eac117521fa43e4d6c1d8931aa6ff47dc89282971d620ecc882535bacfe3c6a98dd1ff052e442290fc3af07763aac14b8ef8a24b0a5c88f511da4520a5c8925107a20e0a5c8fd4eefa23a0a5c90f46698af619a2743cf1b05523a1a2d4c3af07763bbc2d48e60a5fb1c3c37052a3a8060eec1d8918ca3271f0c70350e58f8643940fd8a0e81e707a40798948a1db4ad41609844a1cb1f0c7038a8e94ef18dc53b503fa0b20ffc79a4f2d9faa0ffc78f4ef187f60fc481f4ed59dd23b7c1fc8e5e84e3516c1384eb38f4a4a8a703c2031e592566bac89589b03323c2578c82990323d424f4b718b46320258dc19b02012bc64ec8a5294933c5c14b8eb2948f3c4414b8eb094733ecc14b8f52915b09440b8460f8ada089213dc02304f60902225c44b2acd031610094b1018913962728a47115a289a272c60f09c922b62578a4e902b2054456460f896a12a45244313a25e0ff47ae42918b9626720bdd0ed051244d20b8c2530626019c1c98549048e585c2e581710c5a4c6c2a4862d0c0e51ec00081c12c2e1b049b98d89037e0b5c2db83bf08b6183c17b970f263a1284c508af10522496c0bd809f0b79183eb0b82d70b6e00041a582ef2d1e4e2c2e8841b081a58dc52b860f1de2464a0b8c3130726019cb0b85cb04a608b4113824705e20bd40b8854924f6005457d800102b21954009961726e636240df82d70b6e0e9c1df8b1b0ba21c6493a95d908465c7c0ec938f1c0e3b54a8d8b712bda3604a9784b11471362636b961696e3404473c8fc70abe0154291c5330a450c4e189854904a6091c97e831b29de36dc9b981bf0b961b349b981550c5a49ec28d86070c1200445b8822521c92dc65b8932503c2076c08584fb31425cfc5784b3ba2c63d941fe914089d356c4b82810b30d10c4e97e935b0a8e094c2db83a7000236dc2e586c10d9a0c4c2b9822916761824b998d8909d25c3ca7185f3133217449bf925b277e3fcc10093552ebd4dfe9aa97ba89d30e9c53784e89b134d543038db729de238c09f840d1b110c4e9ad92fd1b6e0004189822e89d35eec316902f1bfa13a420d932e9b1318246c4899886271b3436085cb0a8e085441481c106254bf62c9910329ba000497e961726b70c6c928c5930d01040ead897b50205462e082927727925b3a644c4a9096a322288dc29b2315273e2e586d3139d133ea42899e8897112c26741c58b8a0712865c5c52195265639b88f0824f049cae7434384222652158c34305614336381911aa15f07d49bf419f833e42ba77ec6d11df91b2636490cc828311cc0a04907808a241a474c54311d148e6043945686c70d6c1b1517f8a8e4e9a8abc6bb26b523ae3b788eaa173174c2ea8796a03f0a7c8974bbb8c924d0a59dc5410f69156e0f081e90ab52636c37931d078e4fcc5dd40ed850209fc07693349287089c6c748db9286455cc34488185de510a1bfd5950c62048446d431b87262634418837f0002220418d89792b1a00044bc80ff048e094c9b390b9128221aa02ec2151052017218dc25306fe22044c68b3b040e0c6c1cdd31703790c6e129824701fa03fc103819d09a25634514800125de4cec1cd854106352cee0008978963325242114881931a28a44cf919f2b2a0dfc123816d04a6525c31880e511020824c45810716322cea7b7ca7322912cee9fe9545045d2c661638f4b08365b4a4cfd01f2a0e267a4c6c393131926463819866931b0dfca1c837f048e508c000898d290a108cbb797a12f2a5cfa4c6c2472846467c94082530b9a172c0df95190da65e8485681552e7d0c6e98b831a91b3108c468c3c30831193e9a08b3117ea32344cd8c4c86ff193c468837f24a22206bd097210845196e10196968c9f2344327865b16623234b9c8bf48cb7193c92888d106fe263498b9239110216442e693ed0cb522061bf8247233e16dc00088810b964cd4c1382292e6a196a327d251247223441bf919f048e0e9c32785130b2215242e6959511b255942698b1927da45fa327d251247223441bf919f131a4c5c000864f1101236614d865a8c9f26348cf85cb2d4a4a7c0009827048e4c5c99a97e924725e84129958d16763dbc327488194521ce4b9188812b29193e91c958d131a091c98b834b074e172c99a864f304e08a49958fa111b22644c50934122fd3dbe17398969677526c96b976316762ffc1968f6ea5af0b9c5f8501f853a0a6c14f901ea4a34944468837f0b6e04145379855133e40bcb629895272e56ea928c8d106fe05549288a290c620dfc8cf525191a20dfc0aa9317048e52aca424b739ad648d218dc00106360f1a4e2d36504490a36146967c91a30e4c9288b7311a2091c96b93ed1389567616782cd286f1c0cb9649c5b0aa27144cf52ff850209ec13f52d78726467a933c3c708360e92928cb7302092776bd9915485c7277404f82e2a1d308a4b2f50b98416106cbc8815696e738fc10588d107264ce4a71815510de28a4140919e91a323449a583930e6a467c123820b083638fca71987295b345a489982a7200923462e585cd0726091c56c919f2e021cd40008105224e267c85c8b7330ce117c4689250a1cb0f1411750b9820a267cb808b7116e75a9c1968b7296e356749584ad9a5fe467c4e2ca6f224e))) (q (ReplayFast.packedGroup 6 0x1c1c2a597908e0f059419e8707037e095c2a5927b00261aec634983d2bce1d4ca1c84228ea7152c1df841924065ba4304947e8e0f4dcc0b242d38c120dfcabf4165867a50e4b3e86e702ca095caf382d326f61f5428883bf132e0124a1c8a7d28fe03943e7442b8dce3d2c38392fc85a70cf4b3e816504ae31a437395e72872265c19e86e7077e4cc20b2c165067a4f8437381b1015202aca9880bd0d7650e41df969d2bb610aa0b2c33d0dce06ac0d880a901561aeca6240bd867a05c40b286e7017a06ac0d880a9015606a4a9886bb28724cc41e194c52d3a10aa05ec33d02e2059405e81a98d761ccc2c4858f306502f619e817102ca1b9c12b95e72cfa50e405e8c690846234499840bd867a1aec0b8825703520224a1c81650dce579c21180bd239e07a4a7f95312662199c1d39393056e13ac11697ba83530cf40b881650dce4cc419e817102ca1b9c12b95e72cfa50e446c4165867a5ecc0b881a902ca495c9ea941d0b2608b411482d30f5e51fca1f965a83530cf40b8816504ae5ecc2c98543099a18b4a1f860928fe3c846b497b30a861b3c0b2833d0d76162c8e28171287206a20f2c5372a9906a693785930a8618b4301943f094e162c1d3857304ae08c4116822904f65acc0f281a9020e4bbca71871b0ba21d4c92d95d90f85228614d8f728f873fcc9df957312ee51e45ae4753856e5eec4bb947d170255cc5d541e58c5a180c30383a72a320794a27930914de5cacb33973f2f75059611681648ccf4b142114165867a05c40b2941d04524b3c33385432f66164c1d394390ea6147cc24979125be29bc618902f2f751d4e19e85430d765ecc2c585292f66164ca1f4667867a02a405586bb040e08b492f4165815202ac19e86bb036206ac0b28b8b2f1d05961229423045208b426684a7012a5ecc2c986150ae650e40b286330df24b3c45087c30cce1d4c6489573147d199e45087c30df218e43338ba12ae6280a333d6332c7a199a450c6f9114218e45008b872ae62e22450ca13180255cc5ff4165a87205923a9cca72bd629345ba80cb25a60d920b2d7cd1c0e22846268bc9190e28fc5b6816519221d4c64648a185d62282be6cabb13ca2984af18ab89c0f2d44b628bf317e2381c2ec96f491435bec331889f1142216c3f597b52d8a2fcc5f897b114195ed63e18356af67515c3998171067a150c35d8589238a4cc437257af8c464eb20b8c33d287205c421355318e065ffa0f2c1e52a615d4e36786c32f8a5d4abc8c0ab24f55e2e3958662acb706fc12b808d0482081c48550278d3a596a810caa9180e3134510947117b9260e28c8511287e260a778d7cd1de2409c1fa9020af0b2f741908bbeaef30cf4a0e4c5189c2137c628573b8dbe5cecbab576b915a1082bb1d76b25952b7656e8420aebf50fca0c5759af0a0bdababc9ab0dbd5cee34c8697275953f601d94fd2b315b8e87a941b1ef159be0f4978aac1b420414b9062a93f0d2cb3782f683cf079c9b64f758dae3dd2a34d2ad296e51a23d4c35f0f514e4e8e7973e9c1f0854414820d2c1919a64638e0e8913592c73183b1076e46d41fc8f8086cf4a54a86430187961dac40b939482cf19a44e14147a83e1b6c34040db8bca0d9a03ec85903a24e4a034c2eb0e4e18dc23785d9016a07ec1a3811509c25b8ca3c87e50fd21f843be882f03ae21840a3949f00fa122406d830100ca01a40b357398c8e2402a38c1fb00da11dc39582eb28e25eda953c4a509b10e0e05b92a707061daab12d7570fd21dc440e962501955cde88f828f23455cd6a1c8104ae670f0c81956b3ad660b3c3048528ad97167411c558f90f25f42aa6c03d2b1d48fe91f93b0a7375b2c1b24e2586ca4e349cd4d079c4a553468357219eda45241f9915ca463342c8a051439a16450a6e2d693246133de67b83fd1b8950263829408a637539498d5693ae425a4c8eb572187fa0fec7d8499d8a8226748ee571f8aca0f0c21a571781d6605ab87c4cb294d239638d82c111c95c3619f84d9279617143534759806a1d62469c8d307b15c2e1cc8460ae030edcb8040f383c603ca3e4c8ad0f915c061d48ef4adb74ae495d94a6831f07d404f818e908f211c77256cfad9e0ebc1dd8ef8ad9f47fc1d88f1aad4b313423b8aa8a3870fd48e152eb8a1e144c6cb45678ace4baab50c6452bb50c4645183110e355a5e15b8e63026e2eca92cc557043d3ade72c800f1d6d3f9e7f39258a917066ca45568fa27e301ab3fc6b31e1a2afab3ec7050e1a1b82b34c22d02a958de29c9878abb33dccae7c29b2ccd56ee34e95678e6a1b82a97c681222e18baa83d4a30d8621e2077d4c101de5c1aa01c8e7074522c6a01832d1161537635d854d3065515ea99943c9dab052ca2b4e639cc63b52a58ccd711551f5ec49970d0fad273e36b89ce9c3f387c6114c958d821b34b9d4ba797ee2e9c1708c94a92f2e5c62682e117b94c1629f9304a90b0834030802ca887152c1bd4e019c0214b429a91e0a6930854414944326921e1a3bbc50f0eed515e025886aa8075c2c57953a7851e0a9475c538f87f6342a5d5c2d905ce2eaa9c5ce9d26323b7a904c3fb24114dfeb33829f0e992d260e18b4890d318e41938868811f125c047535bb0760fe48e34f7d9d3a0eec8624f739ee63df2913d2271f163eec1fd8fb4a44f4d6c8ef83fd244d) (q (ReplayFast.packedGroup 6 0x6c427d443b81ce53c211cc1ed19661f0c21341ed96ea0efc949821b047220a410a871903da01149bd85170dd23a54b9f84230876021c46546e98e12077c27d96db03621ba25bac04506f108e611c89730e121c54116867a847320a410a9375045d000e43688730f621d7411c800300e125ce4b98b75172a19dca2b4b9592e6510c3a18d26970f06c49434b75a9c63fa495d8fe912e61c2421394a7257125ce9b989728f4f1e9c8d942758d2209d4a264b1b8446609a56cc5472cf12a06138844094fb0004a184a6d9d1610cc81c4a4d989e311c5df8b970afe3112500d31d145526ae10389ab05ea28040a948a382da228a51fca3b27ce2832509d8571403047c10380012862561a4d5c2f51356494c19b88f29357081c07f823b1297000492f48f382da62dc18a48e18f5e252a451d627063920ce13293608ac316b4bb884110ac1038e0718b1a8f833b3414b8ea48f2742b40f58fa683cf228c0f34765807632da3a9d10328551ae62ce92d12591199e01d8d048b6b07ccb5c45758e060b044ac42e18e5e0d0417086392992270a06dc52d0aea036a263d3ad13551316c48845a852703649d54259aaba547caaf94e90d7236ba069c5b501a63d6c12c910d04b70efc9f04259852641bc0698f5b26ea44ac2ab8765225a14e4262879d0e821e8c3ae879b251a0e0489196cf1d72566c3b040d39d72199c3b2912d098a1e6c94783cd2226034c85982432b05034e6d68db1098a1e6c947866700761e8c3b38765225a14e41e6911321564434263912b29fe3fe4935829320de08741ad8053001e1ec46778d230f26229c12c825b0ea6057c0fa80d328a11d962da8eb904a63d6c33393b28ea70a4c837928d2b260ec489146679b6236b41df83c5221a44ac263c4c7090516d68808667225616d4149906f1d72010c26287a30eba448c344c3b70ef5199e26287a30fee229475c44c5898a44ac3338f5b2eee44b4aa39101078a4c7c7fc829d0b69199e262912b26ea551c88045b5845a438a262d5c51d710d8e02a93c685273ae41b18229225636c46d684c5098e443406c93ab115a0a4c89644c7ab8a1e6c94680350a660d6c2aa80550ff61544219955f29d2030c06087270bae18dc2378115089e223c43394910b32003c3cb86892c6d113e41981d700ee113a262c2271eb6093c8cf4363845244ac11390e31d7257143ce874106c5120e29995c507661f02226c2f929b110ce29983b3072f01543ac429381b24d8c202829286c708a489585332fd6448a195c6472c410a4e9d583a7122a0efc889910121262512052c07924d21d949618cef014a0cac7bc428d851a3c6c77583b51e210a3614683b70772488a146d1e1077647620d5d2811b1d0686a1c842681470a342b4817102ca0cf4355817d072e370c8b38dbf228214dc2da81a12d5a3d9401e829311e645548b181bf2852139c8af88a928961fbc3fc87f50fe642dc410876910964b0cac480a50146131426385c709fe102c00697b109061cb428585d32296214c219844d10c106860b88569051a0e5c2da80bd22ca05948a0916704360cf4054866707f60fc48b19155099a1b3c0d081ab03625e343c8961507ce0fac20597c52f825bcc802915f0b2e452c86d860106c5199e0b28569072e45040b8916728721aac12290b7008616742e188bc8b6b02f4359833d0d7650b42da80bd285a05948a091670a6e1acc19e96ad1eca23cca0e92572972117a2dac0ab015210e6a1f862d0382181c7804397851a15a40b88165017a0cf435d94390ea602ac05485b5285e50b41cb8c2f08721c544d18e37084510e6a1c8666872f1aeca0e969d1e020e5c21c902f287e5f7a1cbc02d072e109a2dad43908462384388833d051a50e40b8973f0c4a1d4c35d870b25c615a40b280bd140209142da4a018816580c4cb95c291c302f4a1c91172e7d1d4e2b4817102ca02f419e94390ea6507488b913f205d1d4e2b4817102ca02f419e9439094e1d4c88b8645090e284c60147538ad205c40b2833d287240bc3a99666851b15a40b88165017a0cf4a1c86e725ba54c4253962114025cfcb62902f11c20a34509d667269a579c459989a851b1aec05580a903623c04956828c940302f419e81710dce15a40b291671c02284c50096ac942705948a0833d11e63d94500c1b115b123ce355817d05264554af396e3216d0a4e03d953f28364ffa146c28d05265b8480648e1b09e5cfa450d2df04ad15a60b880bd067a15a45378733306215a453787332872195c0b8833d0c4a188c47085190d321b9497f84a728fe23cc2b4833d14de188c31288e10a321a6497f947f0e6605c437284a72872195c0b288a10b56280404a81b119d61c6c322945318060b949f3832114d928064709439067a05940b8856914de189431186990e661b943a988a0932f102c1e348a191421aec12285b52406108a479d62f05ca4f9c1908a8091c315a453780bd067a189435d81c1222d19f68df82e705ca29a22b4c8d1017a0cf435d87330c8e19f431285690d8647141118647259e495c4794569817a1ccc323867d0c4618940b8834b067a1aec372871b240608bc2b49423132e33f4ac2801d11c2095a4cbc2c704ae02ac05494e091b35d1c90e48d1957a2e54a5247cf88be1aeca1795188f870e9ca4e4753abce095a0b2c1650e0f22b49d9416582ca) (ReplayFast.packedGroup 6 0x342a157ceff055e120468f8cdb19570a5c67942af845a32ac1578cc3053632fa67bc5a71fb132ae1168cb3105214fc0218cab04261e8c3ae8cf71b961a2410d4cf7996614fc41480431dfe084c3d1875d1a36086c344836b19ee0fcc36b89411b75346e157834b0692133a655cd1319650abe659853f0086084c3d187f7055e3bfc4548cb30902347c65596110435344e29f804315bf084c3d187f711510abe6598eff1aa20abc1288ce3076e086a157ca7304a208b429f8e3510520d2c68d8da919c6344cb0595bf2b5e06cc1578131013e0b8c2c98ade9aa309446598ceb1dfe08b4685960b07fe0a746a84eff812a3bd60f68cea9d731b0c367856c9d2b0aa414b8f250c623d22745c8c30d0503ee4c88f00806700cc09b80fa9c8f0eec9e34e2f88164ba2714c3f92599381e0fb953682d305a424d9875249d200e1ad8802826b599c73181351765098e2ec82629c034d4caed4dc38aaa0ebc2c045a38a5247142d186e49b631824ad14dad846a36c49b98dad1b8660f477a91f3074e04dc29c95bf053a4254113914e9b8742ac11a4db1872e08d485582351b620aa46d68049080247e4152918d036649b414b800e9b6342ac8ff4dada15640d26b4d51724f6004c00a960e9a57022c4a483e8970f039493681072b2a06cc0e2894906fd0e5e11a83971e6a42ac9b98fbd052e3d5c13880e500924dec5c3926d020e110428992a10f220dfa1cbcfaf0a7208d48558f971cd601541d88d68871301541d88388846b08d41f883f9043e3e2c6958539072e3cd402493731f7a2e1e1528f7b052e06cc9368f56872f3ebc1548fbd307a0e9c1df8e6b1b5e3e5a10fc23507e2087c6958b7320520a8c1279180843f34ac6b385391b5a2e1c78d821f27c20e9c1df839723fd087e6b38131026e1fc410f4b8785522e1a6d7c137072d2e1e6958b87054a093c80d4b87808e2e1a6d6cd2b008e36b45c3904e9b5b359caab4d55877e0e8a695c23507ea0fc48ed83f91f6a34ac9b992291e26355409895c1054a504a6aac23507ea0fc48ed83f91f6a14e46aa825b072e47e26aac3a727c134ae11a83f107ea476c1fc8fb5008e415493d854b055248a2693d1152ab108d66958d271f4616dc9ad853922b2481c6aa983d1dfe0e9c1df823500aa479a6aad159053e484a695cd271f46100490685b726b634ac6d6937326de35549094dada40e16dc6938fa326b6410429c8db120823bfc09b8dac9a5704c46938fa30b6e4d6c77f8daf0faa4dec1d383bf0a5634aa6d7cd271f4616dc9ad8eff208214e46d78db1b07a0aa49094daf826236b61d395bf044e426a4dcc123119226e26b1c4f70d9e136a693cd63238e0fec9068b7320820a8c6934b7383622dca6b1c04727c249ec1d383bf0a56152c9038eff23ce01546b18d69826e1d626b1d21320824a1c0d78d55854a465a695c39723cd349e12791968e2b1c4438a490783da241a586ce35161912ce29c84b28d1300dc34447b58e6a1ed22bac7110ae933f6388966e8ad30b5c2b44a798c9a5c2a1f0c3692b6902ee05d83e082eb05d453c4cb7a1ca13b48c948ff834a07b447f465b840a196a653c62b31590bf6ae68e2880c7081c03142b185fa0ac2646d2bd2dd5321e2a197108a4f149c8514c69b13641325c7d1b7171d30de6fa95409753083c5d44bcd86924fe238ac71521992d562a1977091f329cc7af47b58d365c6a3c1c7370d06258c8e543cb816e05841e5818f0f06205c42084070dea2172389c2f50d011736024926488bf16443da41f383e607d40fb89de87374904294822305010686456839b179a303c0d08b010b6e4f945aa439b88be019c18f8bcd181e16dc389943901463034102825316aa081c2ec9389094e0e6a22fc5cd06ed0e8622f845d0ad60e823bfc1fd065a1dfc47c4c2f8a7204dcadf4729985e1ca43958bd6985f30dc3988bd897ff2eac5f24bc9855247824b9d4db091e147c3c884432c0e03aa4aece8b12ba25ca5cad7e30ff125765ca905312ba40b4114822d1d163f5c806813d0ee92e56829895d205a0edc745497392ba40b4356905a92bb25741e28d5d12bb25cc74544b387f201ecbbb895d0b360fe4a7e84b32c6d2dd6ad4881292e7416c10f905d12e60b5c536c251133d20261d987c28a930eec69592490ef5087e82d95c50f364a3c4048f39043e4034829813d0a9229b245cc65f027a22e2404c80920b525ce10f900c9013087c127899e843f089c10f47c380aa00d43ac82131012154424181fb0f361c9c71797f0846b04f43ac421f9fae087c11a8f390d5a096c81646ad8772527211acfd7043e00d4959879b251e08d482e85492f3640b22a4c3bf21560f34822421f8aae014c01a92b30f3649ac10f87a30eba4a3481c8a6d07661544241838b0ff61ab49d242359fae14cc829803504261e8c3ae8235205a1a24033900c846b00d410987a30eba08d43bd87c920190df62a48d62846b15246aa83a707760ec41be905b2072004400b856529ca5dd48ee864510fe5adc39b842682e74ab411a93cb02e51c668f68f050766485a231d691079e106438584628e1f0fe481e4709a5121a9c0d984d88dd34d8c16742cdad625e0c2ca412982520b3228bce37084d10e6a0e940910fd08e66d2843883db145c127823912e61c3c129956703da0d246938ae71c8d145e11c870903be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x218c5b79019a7be2d6a431c8ad0672218c5b48e3f02aa1d0c98b87af2679218e4ff89c30fd2216c9bc84b716b5015e5a88adb16965d9c02b8b6f10c62da44aac99b16b5218e0aa88632695015e4ff89c30fd21e2c02b8b5a90c703d4253886291132d4438fc2e716d9114620d8b6282cf2db44ff8b5902ce2d8c05b845114c222245b5445188a22db45ac8b6908e24062228c16708a22db2235c32f0e3d11465ac8b6316d6255422882d715262d920b3cb6d16b2059c23b8a6108d62d942388b6916b603bc4ff8b5116d615ec54982d713861f9c44585ed045a08d2077c1230416102c20780ef03dd40665a8901785ce5002192cb5116965d9c192943916dd059e5b58b5113fe2d645b682e702cd40561e493a2a0272ae407c8b2ca0230b9416c8a74a01f490c648500d864e51ba7fdc53925b2084a2d1c6990d8a50622b8d41d0ae2168a7fccbd114325c946134ff385120a7c069401f803e25747ebc29501a5007e14b801e9d2b3a547b64fc7a56e0c1c0af8b2a92ab2d445b58b6312aa27fa4dcd5f1257e1544af941df83be26e2745c1df1d15168e0ef85a292e7077c4b9456183be15827dac1df2cb91d4e0ef87528873077c21c4ad983be2b6247dc1df11f53ebe0ef97529eeb077c7ba44c583be13127d3c1df2b1d26760ef899c91cb077c4724fa383be500a0f3c1df03cd3d6e0ef97169e97077c9844f4983be522a79cc1df2f512c2e0ef8b0a992b077c64a45e383be178a793c1df2a0d256e0ef895a9e37077cbb24b7183be2dc2081c1df02050a460ef829091b7077c46d4f0583be57924e6c1df13993c060ef8f4a9dff077cc4c4efd83be448277ac1df3149243e0ef890e9da3077c93f4e7983be410a729c1df2fa9392e0ef939c9347077c4d14ba983be2ea271ac1df305d38560ef96988be7077c2f94c8783be321a6fcc1df2ed12d560ef8b548b5b077c2d64c6383be318a0d6c1df0359316e0ef8c5a9be3077cb154de183be5862310c1df0c41372e0ef8fa69b8f077c9fd46d583be1b526ddc1df1df936a60ef917a99a7077c6694b9b83be2e6a4ccc1df1331124e0ef8492903f077c40f458d83be1632473c1df11cd237e0ef88de91ab077c46a48cf83be233a466c1df119923260ef88c89b17077cbe2478783be1e1a462c1df1189209e0ef88269187077c46148bb83be22ea075c1df01d519e60ef867890ff077c43f487983be21e2437c1df10dd1c6e0ef871a83df077c0f74d87ab862ae42368c7a8b0f44bc89987631d75083e0ef820f0b0d35fe99d860b83be4cbc3054d5185120a747fa4d4d853e257269dc1df2cd6008cbf04d1f83f64fa2444c5d7111103b607693589a37004c9424d17a4ea1092683d36105e6191c39b97bd0cfe258c13c94a299f3082c1d386b31d8a05540ab8a9326f6047c8a083b9075a4594a72914a99d7175cbcc8ceb2f0d33ce10085d7016e58944e14ceb87f24e52188c1df01ca15d4586904321da0c425e0cc5f17822e62673c1f503ee282a671c0f91551337e08a873108d25aba66dc1df2c35335e46893c926a90e76205839c889b1aac2264cc3841e54f2659d509253e4d8a657d26d313a55fa4a3c9470d131a241d883a91d9d1a268bb83b71da10f86657900f07c2351c80d43e1995e403c1f0901d1cf21a2480c8cc31e4e5ddc259879b1966404c94690ab2022332e342955e99871a2480c8e79006a0f8480e8539195e403c959879b0f3e32cc94692c3252a530c288895d0d624a5c80990ab25d261fc80846899cf200d4657900f0d123c9c9598cb327c11a26657900f1cf20f8480e97770f364a349478cb3079a405c344901299671e743a087a30eba1e6c9468e79006a0f8480e8539195e403c1df901712fe4042657ce790ec6405a655c1df281530be3ed840d0992107a4bfd4e92a5211bcaae4689a15635a4808889920290f861f0901b1cf257143d187f7115a4ecc452900e87c30df4807825307c214fc0338ffb1cf2084c3d1875d04523f1c3449016832b05f417280f9032a25fa578c341068e2d42439c1e11b1520a68f493da8f4f351cb334743867256ea267cbdd17ee17045f94481948228f42e08a20869345f43b991a4855f155c3d3421ba1ee52120efc21b1b0e0d240ef41ed806a0eec68241eb80a6155c29141df83be07b41bc82ae83bf0abc024821b03d6077c0a8949e869307b4c1e82ae84370abc6ae81ed915a07b415783bf078a0e9c4148215045e086c1578349105212047258cdf185e3532240d5151052155c95994050f361e8c946875d090211bc43d8ccb0bde34ea240d5151052155ca0286590a6656fc6578ce71ca635fa1a4d373293d07b615783bf03d6086c1e283a71052077c09894e302a20b5c07a81ed1c6a4dec9b9852b09020d2433384ce890320a4adf8cde8693196467387c31c2907ce0f989f115e10abe24082af069232cc1288d1319c50abe157848199b6120467581ed099f32ac68f42af99660abc1a486ad012a094468b8d0a869332cc15787430692019c6e3821b06970ed4a4e4349855e0d2414d8de086930abc16b8df9196621cc1a4834b0902133a439c829007a086ca8083b51be221ca497c3fd1a151d0e659892f055e120404a834904ae335c683874314e532fe1da8a7289033bd4240492f925e33ac0f68cf9054a347a497ccb3012a0d244978cd71a0e) (ReplayFast.packedGroup 6 0x11ac1da97008a2b081c228800101fe06cc44492530e3e497a235c46b07620ebc773446baf3e46ea228c207000211ac07e80ff08a2178c23587d501fe0a1c0f284cb2872081c000933902ae494c92f811f09ee3854a47935508424a7434085150831178e23587d5033a06cc0d880ff050e07942659439040e000492a862b2ae236a4344989f0bc64ce40ab925f0842184cb0b85150911184ea1c95710c5649540d981b109961a0c88186410c26095c7908cfc8bc750e42f0c2f50c5513c69f0837906ee60f46ae83750a1e36a42d491ef07623c1a235c7cd30ae04849db828703ca081ca1c83e30c56256cbeb4287850e132c25394391852307c50c8c2104021a2c2788c272f2a2afcbe9846a89e30a1c50c8201287230a44d58d07176e53345c841e583ca055417a85e1050e50e46138c29183e5c9c50c41e58bc250e4103800101fa03fc0d881b30faa218c0f2814b0bc6252417a97d30c56301c8ec8fb3234e0fcc5de81c524150796a1c820702fa000499c925324be01d443589ab177a10848be8f7709e246941ff81e490d75f4c315886a90c706742f09439040e00044318da91bf2494c28785192ae257fcbe9886b957e45a22f0d439040e00042f081b1033a1f544358da91bf2143c28c88312ae257fc146839d056e5f1a435c5e10faa50e40008f0d11124ce4210886b106213c48ee486b8bc21f540d989471112000410380ff24be494c0d884cb10d60adc45dcf2104ad21aea1c989f0e3f08ec47945e1840e132c39383e3263a1c7cb348f0c87c7615c08f84f7099650e45098e14850f132c103828707c6616498e872717a2178438fc3771aba0dd42878da90e311786a1c84cb050e0f8cc2c815505ae615c0908bd1040e17844d5857e8bc34c740aa8bf50bc236a46fc84cf17e620c4b6045e19e1a22ec2f04653a60623a46d48f0c87c713dc103943909960a1c07e80ff03621f54444871f10d6494c99c81b3000210841f1892b145213c432991dd2cfe3c12495c2072872132c07e80ff03621f54444871f10d62f442f0c4cf2c950f8ea1c851b0bc2106479088f307c6190c2b18f0d157e271a435c157023e000427b839d1c2a330c435488981fa03fc000820708a3052c22885e290c7081c000814b01fa03fc0ce8f01129216341cf43e387c61c6a393d56b276e2352143c4cb0e4e0a1c091882988c25c1c5dd9858850f0a1c17a96bc8aff2fdc5f68bef175e15fc5c14727899650e410387272d7a1cdc4d58e15023e016c2f1472789961aa60918001040e615c2f180fd01fe067402d89491c6a0e8428d93428c270004c1484b5883210821f1cc6307c61aa2143c1550e3e5af4a1c8d0713561cdc2658001040e03fc0d881b328ba252c00d8e15096a07a421084f1050e440c20c809104ad0a1e00d8e150faa2f74b5e85150f4e3dcc7318bbd07620edc14390f28a2b1f6c1f193ad1b16190433f44f1ac2e28a441486811282106225ac0fd01fe000478084519292108215ac41b07862632010c2b514c200841728b5081b71facaeb402196a227fc15a8a6103f6036c25a834f0fd21f8c3b8889500421cdc2288b5900da03245ad809f15b650e4b8784f116dd1146228802089e32d9c9f58b6a80430ad453089ff16d224e45ac81fb096a0d3c3f4881d0f161f943e280db125622b427880210c262d9428a8b6f0e660cf497697b90dc9145625a85148c270ad453084b508d25d12010cb4b056a298406d89ff12562b6c0828cdf01f200848068b6507c22d9c2538645067e1a6c39997ad0e36185493a95e916c62d0c5b595e10702516a278cb69056a298425a84f115b6041407c83e1067226c45b744f1856a29844ff8b6912722d6445684b501b613c45b7851582c62d6a278c733204e129c9cc44b593fe0ad453081fb01b60c7c25a87e910b645e4196832f15b62dbc0b88733287251fc34e89ad25ca409c5b486090c26129c3988d2726f259b4278445196d6106c5b1845113fd12d615a8a610a2a2daa15ac0db05ea0ad2192d3ad26450ad65b589ff01b62d4410082b516d21cdca0f84a7096a2b6c4d594392e1e0c945ad8b6f16ce17049f744b581b6507c253820b16a21cbc4ff886316de246c5ad8b67013e0584196954a856b27fc5a884b516860ad416c90fe856b015c5ac8b5108ca2d9438f82b515b51c7e10392ee896b036c4918b6916a2036c02b8b59056a2b6c4d591792c265d142328b64856b0cb44aa405781b60bd42c996a326462d4402b8b431c7e5e5484e8b6915b64f345b7405796d62d4439789ff0402036c17a92510c2a1f3407a82d900ae0d5c4d587e5169645e49784167a46e0f1a06dcb5116d6059c5b689ff115a036c15a8a610e4e2da44448b630e3e43fc4598467094e2d6c5b284b527e25de45b7488993fe2dac5a88b6d05ce11466798b5a856b2d6c5b68b6b16a20bac4ff8131056a2da4228816681b72d445b589ff1112036c098872716d20ad615a90fe8e4f22245b58b5113fe059c5ad845199e6114206dca6116d62d444ff888913861f9c44587e10fa61fa440e885b15b6059c4568af116da1c9c496805705de2d0c31c832d20322dbc6758b6909ba4de44439397094e2d9c80d8b4b02be099c18386f51f3a036cb9e501b86721a7491d86e499d727fc20d8b5b19d62d8a80ccb5116d6218e80c89fe80af2d444ff8adb00ae)) (q (ReplayFast.packedGroup 6 0x13743d1883d1be6196423c452fa9f214bc32c89ada51a21b46e1498d877e0f0c6fd496799b25f94a7c495b90d6184a4aac41b18b1251e3448ce4925b1374495841b189124ae2718c3a91f723cc1d3825b0a76464401e882909c6137c1e1893b12561fd47268e2310960ffcc06840b11f63912495c25b0a76464401e882909c6137c49d88470fea390470e884b07fe60342058e3911f7123c61f48f3874e096c01e9811105238cc30987ef251a23cc70483c31c62211c71648f38d12335246cc38700aa338246acd77304a37b2465d5c9070d211e27084dd108d222626f84dd07ee5fe22f1c3f30bc65ff2435d2d529f1211e1da8967127520a6456825b2766019c12882a5053e36d23ebc2a51bbd1eae39b802884b7096c72a87d7105238ac67488471c061eac70b868910c73acc40247ab99d21eac12d8e55206e102c00d90330d5a3942423c7ab04b64ecc72a4747afee035c3a348298f56096c72a88292766380a414c3f32ffa3acc40947d784a634823d5c25b115a3952393c7492fed1aa601e86138a6e526212dc25b1c0633a4309879b251a4a3c3208e2b0d12385c20586a90e3f0e9c21046a984b6380c9ee86128d13138c2708055075a0e1a320c3f13005184ea918ce884b733a401a85390c26348495793751ca2138c946955f04b6385a309c6131a8e3942309cce909c657143cd928d251e557c1ec8e17215638aa2f1d28f0fde562a2bfc4e307b2606c40943d589c6137c2cd83f107aa5524409451d80764c2a28ad2092386475a278c8d923a513be990945904161cdc249941e897722b411e825688d711cc2328ab4887b29cc75e431184fa547413f420faba610f2046d7d3011906de46a8e5302eb105421040bb893e103c640408d9ff2307a02bc243048a56840db40338022006ca62400f8176015cc2b811f14fa54342659859001e0cdca1c8033023e106c27b81c72dfe4dac3d5871a806750e40078e3f00ae615c08f8a7d040e05d419b93b712b605f49198155045a00ca02bc0bb1c7e003c19b9439040e03fc0d9819b09f6507c38e87010836015c93d83bf0a22144ca60933f09420f9410782d706220232228cf17086647ea188c0210afe3dc48cc87e90fce2074445831100d631b4a078c848623324c6798c70841f06bc07f82072672252c12184ba811b50e400781b30336081c27d87010176015c1df94c101fe49ec289933f09420cdc71f82d71499015e05d800f0366081c27d8701283e0cdc71f819b035e03d418f9439115a000404683c70b1a473ca84822f05ae3d24045972911565f1c02b408d845a003c0d980bb0ae6081c27d9255283e0cdc71f81af063e0e9ca1c808d2f8e3dbc5c08bff28fa08049cd8b4116be2d245b0408da83e02ec4569355227d018e103800126a2531202bcc47172e50ec5df400f817650e41038001001e025405580a91716023407e81b103325b6c483894b283e114438e870105ae530471f8063290e13c493d85111a565ca402b419d84025e4a02bc0571ee2456c2bf408d8002003c05580a91716615a031c245001f280405d88ad04ae081c07f8063033a083c93d94ff0a1e0234007846b11f5003e09880bb074e50e4456820704ae03fc031819d001e083c93d852b0a1e023428e926f28823c840be800124be473c46582f5009a13dcb6e83110a2a13bc1fc87591cb9147676c95bf20fd1456be3919b29fa3dfa107c00f017650e4456820704ae03fca208f21074e00047b9820f24be0bd4653420f874e006c47d81230296329c39b92510836083a007c0bb287222b4103825700c60674a208f21001e13c447d823b0296573cc4f420f8c5655c46f0820f24cd13c607f80bb040e000492f91cf045a0d9e2c683c6801f081c05d88ad04ae018c0ce80ff24f6143c04694410a2614aca7f926f1e4203fc07e80bb287222b41d38207000238fc389822f0c62052c47d8ba9239e013400797c703cb0a3c069400f8262003c15287591e39003e0988235001e0a9473784331f35003e147800e811b38fc3c3406381fe510405d9439115a095c79082072666018cc4f88ab24f614440464063840e06f498b84fb24aa495ca0f9441017650e445682571e420e9c11380d5077e018a06acf73315900ce09892bf129e57c4af980551b36257406980d5006505d63e6862a8177081c0f280bb02ea1f54c2c931d06ce143c6d4417583ca108405d840b283e50e40ba84510c5613c44e5828d2f8e14743eb83b50776211a278c1e501761144a1c941f2a1a081c27d87010842102cb9487030aca4774a9988ab2f2a4d0c9908df926aa05b4526446b829608ba0bac1e5084202ec205845102ea22ac603417583ca507c05d84512872081c210840b09f61c04b94950d2f2a2afc31580ff082628a41c9837f1526252c471817514991146103800114fa02a4055858d033253121f1d09700e102ee0f280bb2a1a615c08f8a7c82d311ac78640bb83ca5304103842109f61c14380800101fa03fc4a4841901765814790816902ae241c46d8f4904ad05a6a6080bb2c0a1f5407f941f2872081c00081e10242052c5c59355248a06f40b48c13149a0a1e128913e82d354cc514964f2d1d02ee07f800101fa252420c82072ad605a405d8b8b03dd079626581e502461aa441441e58996081c39381e5050e11440b684f10a2a05541f1822d08d7) (q (ReplayFast.packedGroup 6 0x23a4aa284d78b4a21e2124c24919fe138426e8d11076e04dc12dc47b10761fd4a734249845660f41df8cad1a0614ec688422b84b6135c124822b055233b2115c24909ae32b426b8249045653fc68c825b1052347429a87d51a220e9c1df86591a06370c94587d6849309241159375008e096c1bc83bf117a0aa46a787f31a7914ee27084dd026e0ec42ac87d6849308ac9ba804704b6092414f82a51b92378c0d795c1083b02b40a5814d119109261159375049214ec12d85f909be13842f186b5083a382a35ac429077623622f1c5e3045514ee12d822b19c233643f985e319990926115853b251a092435a47d789c61384bf746b584564dd42708cd51c6253a470485e3877e1f5229dc22b26ea1e6c29d8cd52b8a38c229dc22b0493011c12d80e70faa49ec289933f15d2092225ec6591b85092615287450c620a5c6c6422b919608ac414825b108e00dc424887d097a178c29d8e2707de092229dc82904b63cac0d782a51bc912f61158847119600dc424887d1052096c724882b1c423cac0d787d68493096c29d92cb0fea212c3f7928f1052137c26e85e3097a389c35a98251bca09246c2487d8456211c465803704b6243443e882904b6235471c490d9052096c6a585e31aa5211e12d88291bfe08ac6fb890d1bda135c67f88471e5606bcc0c4847908e096a465c8cb199124361fa97f2919708ac4658cdc91ab178c72048cb9052339412d80430bc714ec2f1484984b614ec26b88291a3a34542f1c3fb2ec66032115c25b0456178c423c2a91a712096043808511a9178e412843b0bc5209612d822b3032178c11589671a72096c6f7980f104a20341218d77304a542c6f6422b8bc6096c1158cd9006e211c6a4891d109260444868e2d0fde123c94692fb0d12102c7054849874e0eb41dc8e0b0cba38f2423ccd9006e20a4720882b2a16387240fc037008232c21eac3a7076e0ea46708ccd08161594047881e8457096c2f1884907aa232c668950b196201044238ce104560e9c1d48ccd0cbb102cb8f808f083e13e42c6422b84b601044238ce109c2137448698110fde1fd466a928d1076123c23c92fb0cba102c6608ccd111208ac65a48cb84b600dcb0883b710fa1fbcc08928d0d12251c4658d412a6a3512465d50b1c310f5612d882907aa00dc1db887d10566044c0e43d590520f54672484984b620a4098884919ca0f5412d853b0262232c4248ccd0bc6138c26e8cd12a16102c717851926d64724635484989c213744249610928f3814a858d3c9197138c27084dd075211ec41a883b251a1fd4465491d905239046a48e1d008220aa479c9731c39178e26b825b19fe178c6768d11195a21f627084dd2c2204dc424c3b72af120ae32092a906e5178e26b8d1109ae096c27084dd195a58441db87f510760a9423d8cfb02624dba26bc4d704b6178c01e853515bd135e424882b11e6178c26b825b128e1f544b38d4b12aa212c43e82a52a5a0a5c1f08d29123a34ba4b3c2a904b5251e3ea8d69128d212641588f309ae096c42487d5128f0aa46a048499056135c12d90ab128e13846ae83751c62212466a494790021d24c0782a90faa3512077c4e309c231146038c3b081603bcc3196a49057096c26b85e311e637b44a3882b1bde10046fb829710ea364a415d80f303620aa4a3c03b0a6a251c6f7980f105620943db876925860a9414b8dd317ba090c6bb8f7919de48fc6914947928e37dcc06884b10fa0a94a9682971ba635dc48e8d92928f137c247892b181637cc49dc40b1bd623ee1d88cc891e715fc2f148bd85523522444c4e309c2598a438c3f907fe37b2424d4e91c11178e41485e31c8120e603d84e309be0fdcbfa88888bc720a42f18ce48fe7138426e83af0cb225b4a7c45e39052178c6ff87f31c26096c27184e109ba0ec402a8387100220ec23c847b0cb204dc72694ff1aa51fce41485e31bfe42ac7138ce51052178c6ff84d70fe60eec6ae8e4c8fe701ec414825b09c6137c27084dd06ee14ac2a28e4d0cb211e441a883b251e21c4c0a83dc8bc7135c414825b0a7600f472085e31c4e1fcc297c52f1c251fce414825b07521fca297c4e3081633941db8c1489af20a426b852f1bfe00f447d8e13074e20a412d87f392761fbc94689468a5f0e9c414825b077e0f147098e4d0a5e390226bc3a704b6138c27084dd09ae0efc1e288f311b21fcc32c8479106a20e4946928f109253e41ec895511791fce27184e11c22338402a8387100a20043ff87a5109620341ec87f312ab1004c0648d989c613844aa880112ce2364708496789c2137432c94f908f2601c704495589c213743a4883b301e11e432c8e3091e7382c4b38e3c917b38146b48e0c8fe71fccae28e448fe735a4ae28e2289af096c29a83a709c613844aa83c309ae33246f58055070e367c40244d792aa0f0c12d8535074e137c26e803d11e60ffc30991910fea212c26b8e051256603420d8e0d091e316226bc3a7007a184c3f992c30fde4a3412d853523220ffc47984e309c20e1c1c28689000e1414668954d117a22d40be86ab19ba24ac20d84d692ab096c29a83a709c6137c27084dd138e37ec01e88f311f60ffc30991911c221fbc3f98e23251a4b0c1c28505116a391424789551255271e1d3825b138e00f447d8613108e607c3f749c79992096cae283a709c2) (ReplayFast.packedGroup 6 0x27c6fb8dd314661b6c456982d146906e611584dd03722c540c381851bee5e246e941b9845613740dc8b39115a37fc20085c11bee2cf436d82a31ba506e611584dd030e061404f8df71ba6292c36d88ad305a293a0cfc3cf001a138426e819f03722cdc629809f148906e627184e108362c7c61e809f145d067e1e7836309c6137c270819f0372106c2658c728373137c27084dd192e13346298c9d115a60b464c419f879e0d8c0128df707da06fc27184e1083608244568c3d033e06e21e7c025001a137c27084dd079e30ac6168c091436027c58384c3899605bc10481b8879f0f3c0068c070807286404f8b04879f13741e78c2309be132c61043cf86c6003427184dd1bee0f3c2018c1b081637b41fb8c0c88070d8c6fb8025001a138c26f8209037205bc60c840b18160fdc6f643cf86c637dc012800d0456138c26f83cf287208240dc81e302de30646058c37080237fa1e7c3631bd60094b00800d0456138c26f84dd1866306c4c0984902de0f3c2a385430bf10f3e53c930e86c7009411584e309be138426e854b06c60f3c25384c30a16100c6198c1b185a2604c24816f261e480c0dc83992bdd100e253960104560efc201450b86c6580427184df09c208240dc816f04de0efc20d94a7297e31ca261c363094e08ac261820903724be420d983c89870d8c85584a72c0208ac201c54b07da1174bd394b887db129c0df831f001a1bf427084dd18a6100464c8a452f322fe21e7c02506c608ac2a584c3307a49bc1df8013002e142c1e783c902ca14741f6841b09960f9a1f6c0250456185437b86f109c213741f68c9d063e1af440a84028a3b1314c318cc68807138426e8c530806170464c43ed89c21374a8c845d18f50f3e11584df09c213741e786db2d1a50e4a8c845d192d0f3e11584e309be138428e8627198e18142628577079e0fb228ec4e309be1384c31851d07da134228ec22b02de55c4252450b845649bc00a910f099a263a261c36302fa00340df8d4b0072130c2858e2107f20944724450b99ba42ac70687d7100a1e94ae28d471c89130e66e84c31c4242ac70687d7100a1da469182431b05130ebfe929b1ad913063eb853b10021c9c71643638a1609bc1e283bf0456185491984c3001a13041df84e109ba0d8c402883f0fae60047054363878a0efc3af97e31c220d8c71e44c1878a0efc11586150dee137c0e484dd19c23334a7c880110960a741518cc50a3a33742608b1115ee100444b451d8a961b6c6d884db131e106cb86450b801a09bc1e283bf0456152c28e92330a16061435b8cc51b620a5465e46b7830a08ac2a586b71bba36c414a8da28d6f061411598090a7638246eb8607311114761e283bf001a48cc28581871c72337429d8e0c8a1708ac30a84c39962352469e8d4f0a6622e43e143ed883631ca137d83d045509261fb97fc804b0034012826f0492138c26f84dd1832306c2658c051606027c50b4249845609241ee840b07da37fc21bcd8904550fb64388c0684df0034012822b04920f741f68dff0a7237dc20080f50c2a138c0e486f12eee12cc3cd87a31bda2134205873f031625ec5e78b57183a35846e983552736090c3f286670aae35dc3e282e72b72147413782aa87db00ec115824907ba37dc1f68dcf1bd90fb61fb97fd10261da4c3b9822804b0034124802504560f7466495c51319009611583dd0f364a3c2858ded081620843d894fb1aee00941f68cef19ee37fa1f6c22b05f2565c6c9828f04de09b46e984370db60fb46f7402584560f743cd928f0a1637b4a7d8d7700f2263466485330f461d9c3d8879f006237dc0128dff08021674b658ffb014a348c17c86ab29b2374a012c40b0456151c81b8d592ad200940bb86c10d9a50a4303845516e10f761df9442849308ac124824ba6e637aa0c5c4df09ba062c35b84c2849308ac12483dd0a8621ac40287a52eee37fc1258ded0b4e35647ec86c10db21b3435d88c31fda60a409f840d133121ae3eb8cc887bb09241ee85f98bf237fa1eec3dd049237eca7c824b10d637b2125c22b0ffe2034bfe982507ee35dc6fb824b2b4e374c1478d9290d7169c115854709c235647ec86c10db21b346fb86bb1ba6062c2138421287210346e58b0687bb09241ee85f99bf653e440287a50a5a5662285c4e307b20f764568dfe84934dcc115402fa9f21f5c670400d84560924676800d26e633fa006c8cb1a06003468a887d005e343445e8d11049233b411584df09c213742fc83c31a3232b445287ef0fea208441d8d3508f233d432a82110f5e18ac082890b1bd24a7ca1c9392801b0924676822b117a4dbc0178d0d1a22138c26f84e109ba14fc0218cad076e0dc43f787f5251e208441d8d35085e10c423c8cf50a16003432a959707ba18ac082869d290e579c684402f8456092467688bd1a22137c27084dd29be0414017817d195a14fc1db83710fde1fd4947883b109621ac23c8d150caa1304355862a9197232c94687ef1a220ea4a7348cb8d1232b245ecd110262138426e825b10fb34441db8cac90d70924676822b0c0e543c6848641304a3474678854729d5212630080dd086d211e11585471ab120a62d38ad92a891fce29883708d6b0ed429898132fed17e62718c07182a0fbc2058d088493092465645e38756169643595d08ab301bc27b871a8a6b)))) (q (q (ReplayFast.packedGroup 6 0x1fbc946954d000e0e1c69e97fb1c1106e607780250456185437e86f70de213746a98e130b4a322c2f58c8e81df009400680ef037214d41f983ff1c4e0e64456841e873306e40778535092a08ac006802507e60ffc71386d70b76136c27483cf03661aec2a394ed094a0e6423145358372142a274c1b93069125e3a4884885f749f442441b9801a138c26f82fb001e06e424b8a311642027c61f4497837203bc271849707be30ea0dcc1b90836125e17d8497041608ac48d84e90c5613be32284ee89d313846224497837203bc012800d04560fcc1ff84951c4e1324514954283730bec007820b01de0094006822b29ae06e46d293210e0613eca77812d07e60ffc7134495804a00341f983fd1c410bee07782fb083624ac1efc025001a0fcc1ff88ad1c4d0bee0778025001a0f7c1f983ff07fa389c710936f1c3a376417d83ed876e334217dc22b0dae03bcad38d9d0a8e1384c1f94bb29de3c143848d7d0c8a0bec5dc43df825a0fb407783df02090fb6265810487bf5ca4104870109f504b626f8c4681df04b4077836304550eae93b800f1bd10d8e92a826f0c56507ca53810484df50e49a58104825b138c26e8c6b01de04b421a840b06c609bc26e945b17310d8e205840d01de04b421a80f5004a0da411584dd06c6535c24c83df092a0eac43c83ec892b13744c9826f045651644c8854307db265c0b48c0c8757137462f822b0c2a0724378849715590d8e20580ef025a10d413784df09ba116c22e870b03c21284641433b88b650dc22e426f89c21374629412d8456169c09f854701de04b4303933f29ae09bc24c849b0d7626446e58b71081a5b5cb91801328b205c4274412d8456169c096813f8a8e1b342e7412d845603bc09f840d025a0f3c2d38547108e1b6436086bb1b9504fe2d38547027e173a096c5a70456151cc1f80010e6a1b040e0871a81df08acaa783ab081a102c19d841b01de33dc09640ef845613dc6c580ef1c16067c1b18e3c81df003401283ff01dd04b611583ab081a0cec27b8d8b0836553c096836307d90cee27084dd18f60eac205840d067608acaa7812d01ea0094006861503921bc426e957530c65c1c381870b10ca3dd435d849507fe2ab45cc8c5f092f40bc2e44495881a08ac26f84dd07da150c3c983df19050eae096822b2a9e12541d585c52aea618c3018cbb10ca095a24ac4950456009400684e309ba107c62083c307fe33dc1f64495811e01bc012800d09c613e427b858d19a622b4b8f83ed082f0ffc61d43ed801a009401e8e331b563904726884926fa53da19dc22b2a9e0cec94f83ab89c61384633433b8456553c012836909be1384205931506760f3c1d58c78879f138426e8c7a87570e9caa7840b262a125424b840f081a13e427b84c9126a231cb1c865286770cec115954f08164c5427084dd083631ea096c22b09c2137410887af0c12565c1d5812d2a9e2e1c009833b079e102c20d931518f50f3e04783e90b8a14446d893fc867708acaa784e309c20cec94f8c16867708acaa784df09c21374207840b262a30ac616849709f2132c49a8104825b08ac3d795970756137c270833b025a52dc29a83cf185504b6096822a867708ac3d795970676004c30483ed267e19442fc8417305617e611587af0c12565c1f6976f267d10d6012800d07fe0ff472443ed89be138426e94b70a6a102c20d85f887570fb4115802506d20eacacb86090f5e0cec0088013086a191c313862f0d3a1ccc84e8c5b081a0fa2313c22b0a8e150c72683b919c910d61d3860928f650f43bb8547086a274219dd5970c1249b4657957f067626ac31543ed874e08ac0128369075600341ff83ec8bf34c5464b453589c6137c270929f18e50fb611595970f5e0fb4096c12d0026022c169c2d324d904b630487af267e194409685350816118229ac41f082f0fa492a8c5a87db138c26f94b718a230fc1e7c40b26290eae1d386090f5e553c1b18169253e0e721b1d4a3287a30bc793426f8c0e369a124c0073015067e0068025007a0eac4ad4025833e00941d3826e833f00941d3800d0456067c6fb83631bf6150c1148d61082e37b41fb82491026202c3b487fd111237ac2b285950ac200ec1e78d7707da37fa20bcdf70a6a105c1288dfe882f17e400084168bf308a46b085651bd61de444444178456150c1d385950ce619b46f98c5b19920ec42948c871bd6181c20b89748a6b08ac1d386bb1ba605646ff84010a6905662a185a71052356433981590d82230a29ac18b3036213a1f6d5b330450d8e01283ed1be5067e01283a70456067c6ff85470dae5c8c6f983631bf60fb61dd8cc886c71b5c29a419f804a1c7c01283a7084e0094006819f06c60f3e2bf8dec86c713246f984f70456102c20684951bd63e9c1d78dfa833f067c6f941b989be138459a8c51013e290a0cfc00d004a137c623893b10e100961b183cf115a37fc0068363004a0f3c0dc83ed033e142c26f84dd1906322c26696288a171374624419f86c6067c1e7850b00020fb40068025037234e411584dd1bee58049628a790c0620e46f698291bfe1004624450b88460fb6006802506c60f3c0dc84e309be106ca1c88ad1bfe130c63a8c3f0b8231da0dccd3909c606e420d8c3b09c6137c1f68b21164a22b46ff84010b8237dc2648b2687db08ac2718187030a) (q (ReplayFast.packedGroup 6 0x21e2077c22b01de181c0068185024e095435d91e902b214642b18831027e1b0438d4159a3d2150c8ee84d70a51049e0938ce5024e39040ac80ee830b03bc09388ad1c8233940acc1590a76354a0acc22b0c0e150c006804501ce50546678dcd05363792077c127000a03ba096c00d1a8225cc6a54127825a00240068159024e37cc66480550fae20143ff875f101a20940c28df72576067a0c2c009001a37cc0028def125a14ec1fa8d391bda585411586070a86535c24c88790c59049e0ac812d000a049c0c281bf07f624b20c2c53703910566096857302b206141f883fb0a6e00140df81c9806e04b44828688837f003466a8cdd12e633420dcc00d11e638e20cfd3c71a71062e073805d25710616004812d19921f5c40287a52a45056600680950dfa07240ea86f1181e28549e785f0825b002409688fb1be504b61d683a919b1049e27184e10a6e0fc432083d7251e0e1c3f7964081df00341298e32804b094c00640098456152c91b800c800b00341158429001200142a59373252a35241d384c119b1001600480051be500260028009004a03bc69c853b199103be00488230ffa0034115854b26ea4a541d3802e804b208c3fe800504564dcc47d886a8013001411584e309be1384bfb8431085e00240688507071a200441d8025074e0ebc077944311f503be0068d3926ea353a012c4e109ba11ec0988024807b46cc6924025801a56f4006822b1ace34e2002c4e309be138401283a9007a10c42178005030900f627184e110461d243fe87f5070a0e1c27e95c8804b00943f7928d0079009626f84e1025a10c421780050a020dc41d68cd8801b0094077819f02b2049c0068d492fee04b641187fd007b1a2466c400d824e067c0ac800d004a00f427184df09c20ea40968431085e06160048501120a0e1a096c025033e05641d4800d007a138c27088230e921ff43fa95630709049e0cf8159045604b4093818b09f206140778d451c5a14ec66a419f845604b4093818b09f2061427b80ef004a0da400684e30816023c037858d11ce334c15a88ad033e35147168cd51c6604dc1ff8aa6833f062c096840b024e01bc27b84f9011e163466988ad074e03bc012800d033e352472083ff2ff5067e0c5812d0816049c03784f709f2023c2c68cd3115a03bc012800d09c6067c20b8d52833f062c096840b024e01bc27b84f9011e163466988ad074e009400697fb30120ffc6724159845604b4093818b09f20614077800d004a00f469e8e0b02b2382435a8e10830b123c3c88f5a82b300940ac818b001a08ac2a18185083622b470983ff1255061626f8c210316049c096822b09c21324247897d0a3a307a0acc12d024e062c27c8025076a0f52093c0ef024e06e40968025001a08ac0cf8d4f02b2354c45487ef251a06fc0c28d3c837f03bc093800d004a352c1fe812d081624aa0cfc00d004a03bc0938d4b07fa35240dc83b5180d049e00680250372067c1ff818b025a137c210840d081606fc19d94c12042311c39b8645024e237a0dfc00d004a06e40cf83ff03162f7407784e118a231542618399162506e60c584e3083622b421a8c3a833f04b401284e3033e06e40df8e391c8a0ed42f18e0d081630520dfc18b045604b42d3813f294e009400683fd030e2c420dcc00d004a00f426f84dd086a39247208e4d037e614ca7b419f825a009411584df09ba056421a8e491c8206fc25f884b0fea1fb41d4852e82b300040ac41858d1232c2096c00d025a12540c297fd251e1fbc48b8024830b04b424a80ef004a003426f84dd1c4235040c384bf10961fd448b412d81de0094006812d030a352470e83f32ffa203c3a4819f2fee38b20cfc00d004a0fccbfe928f0fde062c26484f7092206e40cf8e3c83730094ad58cd8833f003411585431f4e5c8c2bf8e40830b062c09684c9094e0094006818507e65ff494787ef2b4a003401283f3007a08ac30a86fd0dee20ac6279511189506160c5812d099203bc26184a7004a003411586150dee138c0e481d50de235040cf8e2707fe2c4461d8c4f030a106c35e9553090222bc1db8d64833f009427188ad033e0fb460a419f831604b426488ad0456151c0778d4109f200941b484e11b6e019c7828dbd19fa191409c8153156904b60c58025001a08ac26f84e1025a0fcc1ff8e270a8e1b5c63c8db70c8a3c120c5c4df09ba320c285800d0316027c26e8a3a831706e426e89f9001a009426e81b9162a0ffc2718b2309c22cdc0c580ef007a0d6404c842707be22b41c7848f1aa638cc709874700aa33920c5c1b901de0034012803d0dfa138426e842708460e9c456843518a62c5462e8bdd071e06fc30987f510960e646a58d3d0316067a1ccc00d0dfa061c0c28e0d033f067c9c841bf81de00346a981871c9106e6c1580ef004a0da437e84df0392075437884e109ba06e40df831f073210d462c8c532d0e2ab45138bdd06aa1fa43f387711116347c606838f18ba52f42f8439981de06e412881be837306e4124c8ad084d06e621384df09ba320cc1583a7094e05f4012800d0456185437e86f709c2137426681b907be314c62e8c61071e092471395110a624642124c00d004a00f427184e10a6e184c8c887ef2a9a092470241b9899a60ac1d384a702fa03bc0068025007a138c270840b091e06e429b83ff0c26) (ReplayFast.packedGroup 6 0x9dc30484432d1a50e4a11854b0a86109c11cd4fb078d0226817808914162f8c5f2896104722d3a11fc05901024a7c17b423997ce1dbc40d4089a8022d74513947918b901660b6942303ae150c051860904560dfc07f808906860164117422b848a28aa0ebd47b010305c419e808083ab49bc00a9512810302040ea81d7289e028a0ebc1d501021aec31280a304ae081c07f81d725c608fc4a541d7810202f431186252a5d075604086230c4a07540d8941d017a54ba0eac0810d7625e40514081844e1aeca1c80810d862e6c93a84228103188c31294390102108a002c00505c10726002844e837f0014c3241b9800a0ac20cfc00530e1062e002825e830b0014a134159800a1e3a096c00503ad049e002874e824700143c04107800a219a077c00510c1039e36886c50e35021677882a30d29020e96f8c630cde50fa040c733017a0cf40009439281215c421383910871019e1a194e080bf1cccb9d4041a2de0a5c86e403d98464f5c614403787420e7a017c14b029a241a016c51509e1003617889588013150c6c58528800b00b41158005005e009402f8009000a00bc1e1856512ca617a004c05f001200dc71c822b005e19cc02088790d8619b401e8e41001a00142b285430816387400083f1261a314426c81b1036a1f3a02fc009006e38e4115802f0ce6010443c86c3007a390400284e309be50440dc849109f20fc43108413187d010600480371c72001401783c304565dd4208805b083e617c4ba84f90c0e124c38b403d801200dc21b8e38806f0024006938f04a63902002c0050012382a017c02d005e00243568e3c805f002466c402d801208ac6f9854b001200140068e0b005e37ca004c009006e00b414e8cc0805b00dc016822d19c100b6004802d008253dc3fc87a50a62591201bc009005a0edc09b8036805b0014006822b005a359c6f5402d805a33240168009045600f46fd805f0cee0a746dc405f804a08aa01ec3bb2b8a002409b84e109ba1e8c41e847a805b003401e822a80130014006822b001200b469c8d3d007b152c017c3bf252900b6004800d045600b401e81a500be021c04295b1029a00bc4128db91bda35dc40987b726320be414495971b25017e00681a5257100f6004802d001a00f4000805f00ce06642c691ce80cf002401e800d2572017e006822b0102020c49a88270f5e50a46b388251bde0bec6c9403d807a430c006403d805a0034022822b09c613740d88fb508260d8c635402f87ba08aa016c005049608aa004c005001a08ac0048607005e011499f803d00be00b446480670246115c6eb81af2e0900b600680450002039c1d5802c80cf00341158607267e011400284e30102021c041808505a6232441384572e9a36647068d7b1c0a0fbcb7e405f84160824b82403d801a039c02f803d034a48d202fc00d0002039c0228949305500f6006803d03c2241a01ec00d0456181c99f8001008a07bc4138fe9237900be0048cb1076e00bc4568d53007a129c02f812c807b00bc01e88ad1aa6106c6a583fb125500f6017803d115a354a01ed82b000a34f427084dd08160e3c6a083f118a500be65883b7005e00f42718c15000a34f41b4840b1a82019c6a9805f928a4aa4320403d9a9e32c427084dd02aa34cc09e865f153a2a844ca8aa2805f32c41db8001000a34f411584e309be150c2b283c32cd208b4699813d153e2a64986841110f20092004c0091a8a207c658803d076e353c017813d045a34ca01ec0091962207c6a283b5005e00f409e8d32807b08ac26f84e1114a1fbc9358821086221240688d2f15f60ab415e803c804b150c0834009845600242a1805f01de0edc098800509c21374a7387ef0fea208441d84790caa009470481078aca34c2012c4df09c210c421780d10bea003411596ab017a4dc2004c05f01de0edc0988009001a137c2708e3129ce1fbc410802481df002402f8131000a338466683c300860014006822b00023384666856501de5c7cbba8cd1105633940938a2902b1017e0048037074e0edc66a8ce1000a00341158ccd00be006c043808529ca334465c929f304a1ebc40784971979017e0028ccd0aca000400680450456041c0c2805f257106162a1823929c9041e2b280010456150c006804501de5c7ca729733237a365420982cc81df0004022801d0202017e02f801d008a06640d28e34806f138426e825a805f138426e847b09be138441a883b10421fd4217850106e100261da800d09be138426e800919aa539c3f787f5104220ec218847b01a204c4ade4009876a0022012c43101a256f2004c531006e2e541b840058702001400480ef004a05a4017928d0fde041c66a88a51c61041e0838025103e03bc004838102d200bc94687ef0fe603bc71e8d4f0a763382083c0ef00120e041158607078e003499f81072d1606147f4800c830b039c022818b15ba00b2083c0e70456535c303933f0702003417f945900021c0c385864d0e8a48d421d862b033245fc372402580123324004800d1be603bc6fd83af29f21ffc4068825004a4aec69c88050ebe01547234025801237cc0778dfb075e08ac0028def0c0e0e0400684dd078e332429d80251a72011499f94d701ce09c4083874528b6048ca6097a708c26114a0e8b92827f04fc36c81270d7647a209fcdf510620562093cad90d82))) (q (ReplayFast.packedGroup 6 0x113a08ac0c3018245941f883fb22aa458c04396152a16224c06f8879055245a2083c0c11a8e4592061c115115a03048b28115045241cc1be91412a8e1e6c3d187b1251a1d9c061914b075a1a14ac940c386fa450412891330d76091c85b8f650d66030c87a810702fa45542d082f92fb1045606091651a8e5ab491841078aca1654000840b2e3e159c212985f00361eac4a88878818715948a08f6516760fcc0959154818336fc2209167086e10e42f385e508c20efc8a581851eca00c42aa805506b614b4ae287fb0aa210cc3cd80c101864a34a748637022a072444f8107241e16642fb4185886e11841df914b00aa0d6c22091671b7e025412290b7006a57143fd84330b3a1e6c0fd928d2fda557ca7480b7022a0612230c437089f0e9c4df4439886e0e9c4df8437077e120c8a544378882459c21d90730d6610dc1d983b90872452c8a091552fb64a542028f6507b200c45ba44378882459c21d90732b8a1e8c3fb8437228235cc4a2844e886f60f421b444fa2961cfc8aa44418e0e45041dc843b20e622b4ae297bb0f364a3439e91550e7e332c8a5443b8ae6350a21cc3b30772452c8559140886f45a4359937b086b0aa406f441d883a460a218c9bf01be04dca4e8ebc885f106c2ac441d874e5394a47441791fe095c0cdc19b034e07ba1f7cc9105ce2fca0e2c41b147a07146368c4b07922fcc1f7800f165e027c10080b70dde4f0a1f7cabb17e60fbc16b8a7b05d65ce464841c5838a2fca1f7c41b082e071618f83ef165e50e40e28be8882f106c63683c9082e1fa440e940d0041105e51e8201069d0fbe18f83310646324c8658bc6843f087c82c43ed89d603e45438ab113c63e4c55343dfa27e4bec61843dd94de0bdc06f43d7ad0a04141f043d5813e532a1e7cac708ca2b321d4c5c12179083e1548189041d00de2098036874309f4c548280861f1c6c18788ce873b0a8c152895c850b230c47383c684e72e3c17b420f9d9a267c139820f1aba45ca107c273041e45bc06f8533050a454cae2879b251a332a142d0ab22ba093c7b6818707ee53f2139c0df074e0f141df917322a645a402a8295278e034c1398756841f083c1d383c5077e45cc76680df22d2454c02a93c70eae007c139d28d11322a048b0420f9d9a45a46a39173276645d406f83bb026e05543408a9715460dd48b08d6927c227741fc8f6c81bf09cc7fe82852012083c80582511cee0e74299895d01be60f2107c28504e63ff41078f251ace2574127839c841f4024296820f04e63ff473b95c501be1e6c94783cd200235a41ba9002850b09cc6a38ffc84e739dc3b19004841f401c1078f2504e624bc7fe42738752402c1078f25200e0e84259900121563ffcbbb879b251a09cc8048ccb1ced09ce1d4900b041e3c9480383a1096640048558fff06b65ddc3cd926b251a14e411497a31f8a005473b821d0abe5cc4139978107124012139c2ad0f621674677879705f209cc2fa82851fc90ea69d983a19cee0e847fe83c5201214cc06f43a1874e083c7929703200d037e1d383c5077e40247ff900501be1f0a107c253041e3ff4805938f200d083e9f083a120024dd48049007077e39dc0aa8fff200a083c6b3895d0d0219641d494e9088a511c80583f50d625cfc3da8c64841f4dd480483bf1ffe401473b83a9113253a48018445041d0ea69ba90092fca39da1d0d3e121563ffc9ba9009074e39dc02a9377080a5f94428439f8002143c28c8b1a873b18544cf4399935a22621c8c66d18b600221c6d2b1074a15ac374405f8002017a1c2c17128390e0e36186cf0e3504a6110812886ff1ccc040802886e304540fd806d07050d6694c932285f72bd417d834385ea108448087cd0b2649449b39373038e0f1a17dc92315c20b6420d8b01162e27d44e187e90fce1dc44458ad70eaa0d941dd82f519f10b86220965f25590b4e4568256857b122415b42b5b0c6181cb3d4167878e152c0b342b1aada313a12fc25f076e0ed478c425fa3be0eec774425b8e1619147d14255971a3e5c1d88e6a84975a94603423f8e364c34631412b873a5c7c2058011003a04ac20f808f09f238d2108c045083a430a0ebc0352dbd062614e8d4c82a703e419683e0824b3b3c77281891cf5039e3d98e8480b318b432382f100b254ba05fc1250c120ce4141801d04fe4a0494f80e7017e016499540bf849e182419c8283004609fc940929f0db65b24acb86d10db21b1410888c711ca260c1f588ab02aa37f427580be81cf182436886c50422039c31281531106231a073c15328f6150c0eb80e705920b04117422b94e6474a0ebc6d9024a093c0eb86092c621b6c36886c528f6150c220810b06720a0c011801d117e3e8c4558169180d075e94f83392501054e19c8d56824b182419c8283002a49ba05fd16322ce3d942599154811329641738a5280b3164ca1e402d867a02240eb854b00b20204304828300464a04273827f0a2250e405f83eb253e5cfc0169785278102fe0eb85430a960164304827f050604940118511287202fc4d19418817f00740118517017d0226304805904fe0a0c0929597040e0bbc0a94059a84605b402c808905de1ebc1154089847e016404081d705ee09dc2a585110c124cec27382d728725cfca1182450476092c118808884970fac15b423f847e02040eb805905ee) (q (ReplayFast.packedGroup 6 0x41424942b3826e037a08acd470d02152c93d801109c2351c159868126e605541df8655022a121c06082dd053a0e5216ec29d209d0b2e67180de85673574c1e868084b7096c33d422b8816107c047806f09f213dc2c68cd283f3383cb1041f197220b645e8412f816a080439795d727361f842b992f511fa08ba020c5d90ed61dc497a888f0082098a076c2e515750356b1d82e505ce2b3a020c2150565005e097801701fe234200bc017008208a416b810509124ed49ab864b2b29005e0208229025e005c19c810526aa0b5c43982d71222048418f857305ae055c0f8820b09b646acc50802107de17649cd957b17e1005e0208229025e0b5c0248045002e035408281f901da091c11e8f731e421714ac1840f02f20b84a5b9355276a609c49a87030a86082c9a740ed84ae0b4c11588312a660e7c07641f981aa0104114812f05ae01140fc93b5073e1c0c38587110c9632ac8ab93ec8457095c16991dc83f315cca3e823903f208c412b82d323ba20c4a9980ec83f307e411581f5254908e611c82e72c7d08e659f82dd16a508ae05a81f9254a027c9ec8b8905ba30020fcc34d1c362eaa06ac041045204bc16b8045002e2c44082848d19ce035460882d309761644118982717022ffca3e872f26264bd43f0832d06a90356588812f008208a40828ce7091a15cc16b8049002e00441d38d9128ae03540fc965f304e4ed4a728541194654c4be341f997024e6c5ff40d5874e08a406a87032ac2525a06ad53328ae26d434e88c322ad010616b848900822484165812f09d50106165812f09d60b2c020848905ae08bc0978049008a005c00a801101fe048406a94670456136c18d825703f208f4b73839b0592153436789cd09c6109a115c0d5059601040978049008a109c45682d303f208e49d141f981fe5f640fc40d5825e0b2c020842701fe62842698049008a0e9c45682d31e4208ac37389b501a908ae1d3862b29ae5074990946d045512365af82e7169d0b2e020848d01fe127416584d3093d0b2e16b812f09120104246849d059608bc26e88ad0846139cb7384e305924fc4a3544e7808a004ca0c851f287e5654a9893c889c7011416988ad0092005c00a8011047a5b9c164839b27e21534c2186cf081a4ad226ec49d084d0b2e090822f04460124022801500260044a68862b0e72127ca338427115a0b4c16588ab0a9a5dec545946a893f01240228427115a3684169449d89121374246c12f11a10b2e45694b105a5010624e831f05ae08bc2448223025e123439c804109d6526c07f944527ce2f72020c251009218ac2a6824305ae011400b8013059603fc26d88ab084608fc1648fe708960102165c10526de22ac211840f047e0b2c20b448d84a2122416b822f025e0124022849f09ba04149b78337115612342059186891b12341e3916c89bb0b5c490449f9c7e13aa24ec251063e122409782d706720cf4082812126ce07e6024804501ea07e496b864e83f3127432796fb093e13744cd81f9175d13769f38af6893f129c25b922715ee197cba2449d97ba0b9c6264489a6aa04be16b8049008a03d400a8011093e04bc117849709c2440c9918681044a109c21188c70c2a585cbb783a7132e0f1c38e95130aee127445584850456137407f8b11136a138c9f38a2718c2122462c44e397c626845f0412f893e0b5c1148593084e1cdc097864721a61bec33f412f8b26109c39b84210b1e162424f82d7002a23847f98737002e005400980110cda321c57f94a3047e5d8420a86070a3a138c082812f1e02529a271c01701fe4c5c953941e893f0b5c00b80110e66138c28f8699093e164c05e8421084e04142ef820b124621e4c438ff289c71ccc27191172f5e19fa271c70b25c6163c24fc22f092e440c84e8224893b127c24e81e128cd13863c1822e89bf29641728afc889b348c2268f7889bb5c7424344d78c8e163c43f44c3ada63bf211fc40d047d13060a5814d03dd12fe082808115fd125e287851b0c8654ba24ac589190d124e67183e080833fcc020448984021222248c71b26462d5433f421bacbe086cb4e448f8c16110a075d68901d51226392984129010ca6346826706520c1a241c3bb056d12060af945e88f717142d98ed085c70b8c49f447987c20a7486a44638026492a230c609017e18ba22cc3bb1225113e75c9302888317b4969987c86370c6c21cc13f0dba1b5c2b48105133d0c6e18d843782424d9c213431b8dba1b5c18d837d8b260caa0c2c1052c3e037a09fc8ad030a068409f86dd0d76273c36b933104a6309c2018d5a85230414af680de827f22b409f41c98cb6269457c413f8da61b1c4618541027e16520c2c6d30d8e0e9c0c281c90a8223320e4c185074e03040e493b32c05072621386c70dba1b5c36988e722ae13e40e486d30d8e243a0e4c4590c92055caea41858dba1aec4e786d30d8e1504461813f8dba1aec36b929d05210456b3883c6820f1c0c3858711290e233a060c0c11d89030e09f95330c4628a2060c0c30182459408397a50182459406191410a7e041c12991670002548408a879b075a4a3c8a58565030a1084095840522aa0fc46e08245216d06168a080c304a6459c9c79162822b03048b280c3020e1acc129916722825eec1f883fb022a109c8aa91630b2a5ac427b80871126158c38d4107820e) (ReplayFast.packedGroup 6 0x7446038dfd08de5dbc2c28114800b31345108021016a312c01382d717ba270c3f092f504c61f9c44587e9103a1f9444d87cb28f208c42ec872f03a2301c4c582ad0c72001410b821905ee045c343859f026206e405382df0cc615e4170806305a60c5c04a8211177e5f6406283e10466240a170ca21004202d4625802705ae2f744e187e125ea098c10c82170fca1f14a3c898b063e0b845df83392dce313c3458c4685c3167caf482330d2200fc97942df8c3a186c30b865925565d0a053c02705ae28845ee8c4b13861f943e587e9103a06e401094790bb200142cf80b50fc24bd413182190c72226c10081d1180e22b44c590fb014e19942bc861725565b320dcc02705de2e5c51082d703a2301c13292ad28aa3114b838381071e312c08ad5e1187502e619c933c804f00845ee80271442080462597490fce222c2ec872f0be228840138c4b0bb22f7410097490fc24bd421d889c804f009c5548bdd017204543f487e10fce216c3b892f511162f740dc8c490e62288405a8c4b05c21764bd8929104c61d54a6a85f11622026c2968548837307446038e3f292e106c1a14115944208049cf8c4a8173009c5548bdd13120c7c07f832d1621009e5ee81fd004e3124398802101724bd43f082e506ad02e65ee80270262074460380b9042a4e0461d81b9090e40bc1c78593022a0f1a0dccbdd004e3124a0082e517b902e65ee80b9172e0b9409880272cbe121cba040b9804e312416f92bd2802009c624813103a2301c243902f0c8a312c2c99117189e074c510402783fa0d040e88c0718961cbc17d8027172e0b7c08983570fca1fa43f087cb25ea02e42c9873711e24c8c5108c452942515413280210bb202d498981b9025902e697a881d022607446038c4b189a11bc31c96771f6e106c61d85d701de1a1c05c96812bc2288205cc2650172501c6bc81b9846206e40ad831d177d009e17d81fd026207446039739189a37f417595370836597c3f08c3b004e008217dc2e501810b8605d802f040e2204a4b41d183a2312c626857b14422f747ce85d9004107462e181d112462e5c17d82f517ba28841008c4b0e5e0b64196835701821fa43b882e1004107466258a2117ba1cbc554806d0a462c4429282d72f6e074424945259552148c5ee82e50595148e2e19439189e28840368bdd0a2f0b9415885248a2b4c5c6d443ad875a463c75a43ad875a0ee4884450b805e055209cc8ad0185039e6e2913f027204f4073450983ee12b4696450185d62faa272d2f512620982257c00f1551123e936802f2afd114628f827904810c9634f86a3064910ae2ab855521310e5e29c9750870b26ec4db434d8aca4772145c3971f7509ce0729483005e042211dc73301024d7a0dec22d21d106be2579480834b1b8409f86e283331914b5a40f3809603ca00fc01f053e0a2a075c0eb091d05ae0178207037505969d88843275103fe0178978817700bc3e640af801e2fc2054c7b302c9011611381a5005e011413980a91f6a104c21140a982d609cc21385930846069401780451f6a38dc16b802f036206bc2138593037a1aec02295bd01fe06640d28fb50152537c05d80af2afe02549b9986d180659b4397819d09ca3e120b5c273015206bc0d8802f008a0bdc017957f047605ac315986c84e706c40d2802f008a52cc27d870304e50ac605a80208477537cb3041bd870a0204aed416b8d760e1411398ae82cb39a49808f1481ff008c4b740aba30241e40f58ece806700040194063805e081c0a880630156546207ed463276900be01780ff01fa05940a5800f1e02000458c402f82ca1f2411d816502960bbc17a80fd01fe003c103800102d62c64017416b85ae4ccc92381bd04ae05ac158975f08550ac60b78f2102d60904288937b11562f04be38bdd0562311a11dc16501fa03fc1a68001129208ea0b6c45124510596103816d02ca125c4d587132b2e4d8411782bba62e1e1a11dc00f0845059611d8215001e081c28081652f2a055c97780c1021a496c28582030a1231fc5f68b9d005618e415d450988ce2fd42848ba48a172fc45d08c7b04021426b1194d282cb05945fb8165001e323c0b2800f040e142c97785088a175004280d25326a908ee0b6822e82cb494c280816d045e0594a8483c682db02f42808207045a4ce407f894b2f2a01d42c983a7115a02a4285945d26da0cdc11d816c8a1718ac0be919f0366142a11cc0c128fa25dc11c895f1409142e315935502ba49c4982913f2a9a5f22283d47d12ee08e450285d92ae50d261a48f768a03003c21344fd9b7623a225fcff311b9120625f943e864f0c9c24044498d4a25c2199c33308910df6178837c85f7003c17d437188da0dc2278c6431d150e5628f839489d305c401641d78086075a1cfc54b29710e6e177839e862b3784294416da90e05b43088314841b08341cd44e780a6148a271c0470b51040e37f810289c31c448c544dd8a86158225dc6690e35127e4cc8c94879712c41e5449d9fe65f22249c2e50efd12362a18fae89131cccbab425584aa3e9220fcf2728790fbeb6791f6872b144c293434d829a3d2218dc95905920c3a145c95d01a60a2c00f415d9fe60572136d3c30192073405980b1006a0c24a56823704da5122013d2f5004d0b7616e8b1085c31d541dd939a85972c4408282ca85bb))))) (q (q (q (ReplayFast.packedGroup 6 0x2cbc196809718fa30940b18c8b08ca58720b1c14500562cbc1968143147a082c0b180050f12027c198414582860bd404b8c7d00562cbc0008c9302de594c64587e50416248c39b87cb17465284b688215178e0d642788145184a14540b58d47300905ae340983d2c9d051617a8593045d050e0158b2f147a2aec0a18c91030206ec0c78c9282872aec04b8c7d0056050c597409782d606bc04b86ab0056403c3158105232a257204bc1af192205043f2877d0fc21cac0b58abb068228f40158b2f03ea26bc64981810f9204148ca82f7065a051415883d7184a0ce45e3815f2db2049c04f80970136043c088873b0fde21dc1b684ff15d240aa0d7c16b005606bc649823303772aec0158b2f05e204148ca8ba3065a044c1f08339178d06be55d802b165e28f40c7c2b900090606015823282d700ac597800102d60bd46d286450852018c649816f0302322c642890109dd05be649802b13622cba031c2f5285a164c031416b947a00ac59781f519221cac0a087e910b605ac105816f191505ae64881410fd205ac648872b10b6322c51e802b165e07d40b7c4f3096e00120b5d3f301ea32440a087e90f1600ac5978a3d02d6324c9a5891b094e32140c7800482d74fcc07a8c9102821f943e28d7504ca03d40158b2f147a07d43c68c8525de0bbc5d181c32dce2f1a0b1c02b165e28f4133891b094e3214be58004828300ac7038b2e805700ac55d800f191628f45f9820102c6324c3928141094e13cc42f87eb02d606fc8cc416b80565e5455d402b97e600ac6128a3d00da058c28b8c9282c700ac6129439014e322c648847117e6405c648402b82c62aec103802f001e322c0158c9317e607b4ba2831f06422f1ca11824526d100ae5f98163157600bc01587cd192100ae51e81631576003c64582030282129c39184f310be1fac015416382c6322ca1c816b201e2fcc649948d0fc622541978005035e3214265970f0e0207149d7416b97e6058c6459439192652343f4881d0e6e5c3c20d8005190a31b4a07802082c700145f982e528020d440f68c9282832fcc51e800f1916080c01782070e6200140a08c85095213cc42f87eb02c6324c51e8731065e575a0b1ca3d1ba22f1c19095d6828300140078c8b005e081c0b781bb02c605046494163863e058a0a0c005028205bc0bc8b2f178e0c741958c8b04ce2fca0a0c00502824d2c645414183fe2cbc0a0816a83ff28f4101809f096e2fcc0ff84f310b20cc693093f500410cae51e815f063a3e0c3988bf2863b0c8c5f942e1a192322a133ca3d001e2cbc13382df813e0012133ca3d03fe4f14010424d85ce32420ffc7310e56322ca0f8c9082830c7c0ff974517e501f610184f500fa0502119c105232a037a0f6c4ed03fe2aec2b496332cda07b404085932d4107fe01787cd30b232442338c7c83f310e4371411382be0b940fb832d0226099c37983530dd61bb41b0832681db03b416b89af024238ec0108215045202d44918c8b0e6207e46498233165e4ec419894770fc21f8c4de92f5112a1bd42ed81ff04b908ce01792c683ff12e421f86bd245e186435c41f9924638ec1118647000207e419589271a2d06fe16b850b14f502be0578a0c824b07fc23996f4815f2fcc2b98005046613b416f8125151202bc57b8441037e133a092c233049a04945e84233800a2fcc2b9842717e2164c17096c504650b861168155005e2bdc2ae802085bf00145f984ed049a2f440368a89015e2bdc0df8bf7286600820dfc22d09da02bc57b81f5000a027c1058157123604345f78161037e0082126c00517e615cc20d8beb0bae02dc16f943915ee027c0fa80cb0ed6205c203824d07922fbc6b7891a85bf02dc5f985d7000a2fdc26787210bd249cc3e38bef111e2bdcb87881d0e025cba119c95f004104961d3842700da04941588d1e824b351c0028bf3026215cc3b6876b0ee2201c420888f0bda133ca1c8af7024a129c2648bef02c208cc42e848b07e23b8c1de846d08ee0e045f68bf50852618a119c6eb0dea17c2092d43915ee1cd42db800509f602a40ec8245049e430ca558de7024a2ebc5f783f107f64ee20f6cc8b127230920c7c161031d074678d8b0c81e303c446741cf8c760f3c2fe8952837300bc9364177a7a600bc2e641178cb2116208acaf3161e4fbc58440ef82ee0fa2053c0ef014e02041c940ef8102000499880ef067a57da077c6990d2e131a053d331014d031639981a93061029e04092da80d304144c380de80c71ccc17a82ff1b4a0dfc014942d0c0e189424a92032bfa49dc0aa4005804e0b5c5ee83411442080462580210e5e270c05a85d928f21f943f487e104621f2c00282f505e22aa45cb8113025a056c031863f28aa5b440778265039e2efa031ca21004202d4625802705ae2f744e187e125ea098c00282f1172e086410b86550fce222c39781d100c60e2c946886d29aa0d94296858080c700140e88c07004e19545108021016a312c16b8bdd13861f8497a82630fce222c3f4881d0ee2216caf08c3b08363124bd8836503da1d52002ca21004202d4625802705ae2f744e187e125ea098c3f4881d03a2301c4c58c4d000a2e5c1778aa900c643fc62480690b0a106c08a4069828601a2031c027000a2e5c1778aa9189a288401080b518960b5c5ee89c30fc24bd413187e9103a) (ReplayFast.packedGroup 6 0x351c05988ab081a0e42059c0630db6351c5548593027208b426c832510f2103420882bd1535025e2c9867300c6150cb8784af29660824230936f034606d421080010b263574025822d0cda08a416785890272018c04b84dd0256104c6fc855b03dd025e6ae866d0ce608b42a182b52f1a03cc0f78b79047e1e9c15e8a708013000c004851f0b12164c336854315fe1aec441887e801302cc01586bb045a025c2c482290cda19cc03185430ae65ebcb5980090ba22a2439782d90be229fc448832f01b502ce03189e4812f08b42c485930272018c04b8a9113d2299c05a80b315a21c940ce80b1012a17445aa82568167029c11940b1816a46640ce84e50fc1025e2c980630ae6025c54289e114be08047f74097845a164c05980c10272018c2a18573076e02c42e8809712d608040f9808106ee12bc4f685c1228d025e05885d10d76164c09c80630ae6277c52e809704ae08c42d693132f5e4bd40a18a94812f08b4bd28097300902c611685930d76162409c866d0ce6018c2a1887f07222d54004844904ae5e943ef89c880c708b40aa80b10b12018c0008c8680c7018c085809788221082031c16f01620bfca1485430216018c11485891c761ebc1169317000200bc12286a1049e3cac21084a524ea025c22584d515ce05ea0b7c0b102161624116816e8163042c2a1802f00c600041168d912d6223a499c848d2696109479582cc80c7150c08580b10aca08b42ca8155005e018c6d292772635018e11685430162042c2b2859502aa08a471d87af027200bc98b80010c0e535ca1493ad064a018c2d6863d04ad02c61168155021606040c680b12dc906360858181031a364434c8878831b06040858001091a4d2c2134181845a4c5c017810b045223a471d81810e1a1ebc31e83190b1204e42a182570b5a090413d977c830308b4474858902df19cc99c8001072212d2085c3c5021605bc2c99669005e000411685430ae653cc0c081390b164714a3d943f267a3bdc77f818d04ae09ecbbe9418831b4ce40178b0b041608e49aa85bd0b0e0cb47944181845a4c5a085c22d262e08b42c9854328f608a49ab886502de1b449a386d90ae6093c0858507227e450a085c5932cd200bc0b7886529e6042c3689347314105be2c9862a82d752544604163af1654eca9b41459abe14720a1c88524e505065118aaf17be55dc20d8c4281ef08040fb89fa81db39ec14a8ea8819b49547a540c3816622b40618d471d7a03045da8e5b1d960fec76383f11d8225cc7619615010e224c43c83c31d7e0e9c2a182291d1e1a3ca3d8ea48187030406180b307823afc9b980df115a3b2c1d382291d1e14e4b22879b251a21ec2ff844503aa3b0a061c0b3074e10f2059c0b31a8e033407680b31a8e3af40618ecb0a6e159426e8e9b0842101420580430426204476040ed8166351c01280cdb00a10f2059c0c31d96351c75e83fb07e23b1c0598ec081934e3c76340b39a8e02cc05cc22b300902ce6a38ebd04563afc67b8ecb04523a3c0598e5b0d521fbc94680c110f617fc22295b71d8502ce2a19615010e109c44984f710f22332058c0012f5e12542ef8420813b2a24541832314a9026610581de80d70ce4a0b400380062f1404c8c83016201ac053808100562fc451d820106424e7c3f087d328c20df45d0409980d61ccc0588081014e000c5e28a3b17e20804015823b099a1a6c18f86df273e0df42c987c90fca2e8491e87cb05b25b4463d406b991e01ac058802f040e000c5e28a3b17e20264b4d8ba0813300bc10094cd30b231ea035cab917e228ec0018bc5191e30e44d48655005600147c887e711161f8c44a87e10fa61fa43b887e5105e1a34397820127d6170403594c70bda16c4bae861f0c321be42e985d5217209b428687990f2a1d5c41a886d013a0fdc04c87490ffa1edc11b8309060a07340e582991a6a033468f86bf04b2114a058cb2d147600ac0018bc515da0b7c5f88ddb0fc21f4c3f4878b0fca1f2c0af8a3b040200040c680f9157202cc64780b117420b64b68806318f502c66ed87e10fa61fa43c5815f0402063407c8ab901ee1dc44d4936104ca0c1c1818693016102ce0af94af0652099405c40b18e5e532c9e280c9016202cc11b8035289102e69b08ba0800700ac51d8bf10e5e000c09882e52f6a1f8497a8021262608c463487e90f1602e4596810501f2037c1f08339191e0ccc64186a705e22cb40158bf10e5e04c417297b50fd21e2c64783331906041407c83e1255a611a05cc02b14762fc4397800302620b94bda87e125ea008498982310fce222ca118c8f00d60012001c0b90056008455c89ab165a0e9c17c8bf11476080432a85d9065a4f949cf939b0fd21f84296877125ea000c3aa82af1139000e100939b0a5a02d42ec872f05b251e4bdb95f50b3a086410b80030b0102e60158bf11476008405a8c230e5e02e455c82e5127902e64d582f5165a0cb4097409789b2507a015cbf30056093451e82d901da2e8a015ca3d012e31f405c8c9102821fa442d8143056200aa0a1cc8b08ce0b82015c0b9192205043f287cb0fd2025c63e8143068228f40158b2f03ea38fc5d1811b28aa04b4132815f02c22f1cb738c848173050c17a809718fa28f40158b2f03ea0cb40a281630f9a249c92893170f5e2e8c05c811b178e52241a741638056)) (q (ReplayFast.packedGroup 6 0x6c612991af036208648c09373053e46c210cd38f2351085e3d187f70a7e3dec10b95812351085e3e49137042e0a2487741b1a35e028410c91b11ace4604aa387a30fee06c210cc217052e43ba0d8cd67230206c479591971dae5bb44a2421781ca53c410b80a123621f2414f9136842f569cb5f80a19ef603d48d797770f361e7c94692c30142085c85d8219046f344c8c04219a156171476b918d234610149b9805525460e1c1c491b1088e141445a919d1ad246a210bd7770f3e4b0c3cd85390076344c8c0804921563b5c8c691a326e60d6c02a92a32362229c3ac952d026246a46b4919d2afe037487740a1aeee1e7c96187a30ece1e6c94785390076465c11a84b300f6166c0508d6d07b238a42e383db03ea05842eb8191264e49ca107c0bf0c5508266c3846b2b85081e0248272834b1cd40d241ff813e50d20f6c1f504022bca0efc09f0049072e072831a838b146c1118630838709448cf41bf88f20a6c0ddc2a301bd05964f98a09143e059450e41b98dbe509437341b5841e037a0d7c53d072d044617a81af0b2604420d7c6810a965d6a088c1110d02510c0aa41118a8a0dec0aa410f821e04443a541a38f925f4c9d99720833b587c1f0418faf920edc3e0418d857e589a0c0c1052026037a0bdc3a7045605a2049c925012505be5698ca1195105168e0845b253e117432681e10f0d050e6a380b88283258c3238009296901be037808f07ce1f6c3c881ef0036008c25d413f846a596209ad5d5018104ae274862a80fb01b403e4125809206e2085c7010c7903ce017833e81cf1144b89828281b7155c1dd84e6819b3cf483a83ff20e1030e06d80cd07e6030c76040db817a04fc4a040cd9cb6030e3b180c0817302e47af80cd1cb502e605e80b907e60ffc061813f12823b04066c3b70181030e1d380bd249a08ac93c40b9874e02f406180b92499030e00482512236272205ec8e3017a0e9c210840b300902f689f88ad227e238c2d38421080a102c0619545084e1cd42068001133a230c34e825101b602f445840c3818603341fe8f611ed2396cae3954681b70c4c89a40cd9ece45348b58ec710c6557a061c8e31d7a451421097e5080a102caaf913c815f10342104089853a0a247fb40638e36159c251402581120ba426f40098a86002403180c30d76009404ec62d287e181c2624063813a036c2a1800900c65cfc20d80cc813b036c1d3822d0182018c0618139078a027414d8349053a1fc41f0409d845a030406d83c502720e9c0618009004a08a404e8ed320f646948be918923425bdc2af83fb0a6e223447687ef24d60b6ca39409d845a030409c80c300c60024085809d282e15a452b857301aa2b2cb7a85d90cf90276085822d0182018c2b48009015e4d04175809c81b70024a2b40c3801213f4004822d0452036cb2f806301ce0304b1e80c312120f1409c857311ee093c18f97451b8a5a4c36d93870b822702073c0630012030c81780c300c60024b6280c30012018cb1980c300c632dc11680090452036cb2f83c502720c7c30a85730e5e4e7c9cd87e50fce226c44585ed0be2170437c8a5b049e198c89f86db16ed036e061806300125cfc00480db01860c7c0318cb701ce5d1456540e78186018c0048acb0012150ca3d8229045a18542b980e718025bd42ec8b5281cf0a8431986370c720b3c5c240db81860c7c0048063045a15cc06096c5193e55bc3f3888b06ca11d2061c0090a8651ec012822900c608b42b980c326de53ccae0959d067604e453780c101ce0f1489f81408187036c00480250a86000406194390289030e1278001045a150c004822901b6597c012806301ce0f140618aa901e629bc14340f38db60512061c063001208b46b882e301820acc06140e7801213f206dc00901b60f1427e40db849e0944004854328f6018c114822d01b6042c05e8dbb0db603cc1d3841b2b3a039c1728a7307ba2c441f693070181042e004862a81e708b403180db049e0944004854328f636ec36d83a701ce29cc5ef8e4e81b700242a1947b063e018c114822d0c2a15cc05780db13d6276c4f4956f271a0d9206dc20101e604bc33e8a6301b629a2079c0d5159e058c31982cf14ed036e31b816281670a247f84009801200aa02bcd6d1a463f72004c0570166000424a80090b12164c09c866d045a150c2108d5d012e10340139697049e4fb41c24057845a00240598001092a1c342e880570b1208a42c981390cda19cc03185430ae6020466d862f15fe103420a84110c0e5acc22d80f30412357445180db049e2f2c1c240f3996e03cc53881250cad03ceb5480c081b704d401340b38002125402b8593027219cc031822d288604144858481275a02cc12b936f309222fc45580268167164cb6d842680af00042c4866d0ce6018c1168543092216b49d686090486015c082890b019e5ba202bc243000216b49d686092f5e08b42c486730cda12442e880090b26150c2b9838527da015c0678209177a049461c4041820a0e12004c02b001213b40318041196e15cc03189db0bb2164cafc96f48083002409c8063045a15cc010872d0bb202d41e98041110a4a4497a8095262608c412b831f1c4a2a2204bd27510fd00260318009012e0c7c1168ac9151e279c0978a64812f093c04b80b30b261082059c589027219cc03180011552) (q (ReplayFast.packedGroup 6 0x2b8c56a82ff2689092e08283e104ce3f1c124824b050724dc53a4267950603e4575424b84ca088c16742478d361a74343808104ce092c12342679e522ebc5f78249256e20cc5c1425397e2320c5e28aed165a518495b8ba104ca4d8408281531571092e04086c3283e02c434d869d0d0e0b5c179802b00065d243f487e110b61f4c058821f0e5a13cc396824b04922e7c2568ae284972bac4438bc284930c9ca308b2a848f1c2c39982b0840b11a412382050102094c52a420589da092412393e7094e1ccc37280bf040a1cc41aa87e50f9602049b0824b04a7266c002424b95d62b8c16c96d0848f020410fc321065a2baa07ec12101f907760ee84c284373cdc50741ff83ea07fa0e8c1d11cf108463e4825683f3099c242403783d200da0f6c3c30cb9073610081ec81470cf4051417182e24b920e4c0e926fd070e20e816880b71b042d1403780b600da0d4c651043506962c4833a834700849e88bea8343120c73140b1934a196c05881c8833b27ac034418f8f9210e2074c7c901f603a40e141399fe6063c25f41359f0e4754333908681f722b49d996170b96151c3e48139064a092421080e90dae1b3427d81db264a03ec9a58a6f2c9e068412980bc81f71b04366854708220c4c24f40e9849203ec0ce80e90502146c3e4813504160aea09ac19d01d20a0457d86110f921834a5a8a6f0f9228a412881a481f7067407482810c1a146c57d87c9049222b4a5a91dd045d03a6074822903460924074801d033a1f243c188ad003a4ab49c180e50f920554011801501f604d20d1c0e9033a4baa074c8ad002a5e743e481a3045e03a4456801d033a4ab43e481a9300a0d346ca94e4835303943e48155033a08e20d1c0e50f9222b40aa819d14e222b407287c902aa10c454d419d915a09243e4819d12c6068c105824704a21f24893929f0269068e12487c9033a258c0d1854728f5068e0d187c914d9068e3e48249124206a4163819d12c6088c12881a314521a5c39a81f88347094c1288247263e039418382832aca236c0d18169268647020d1c7c922da03040d1824a83531f24124822f033b1f240a091dd07360d3413887c9026b234409a4167916e0734931412385c6108a043c6452f4e0bfc0f097ad09460ad2041c347016a048a016c4d125be0d0c2694001a872530ca828735010e093c6f3923925be4bec6318519287e191c00081668033132439a802d0032021c041402d849e50e46b587350e8659f4467824f1ad648d47214019849e0064a1c93e11ad648d4a828735005a1b0c11695d51f4609140b4961f084240941088a72803300640ce86c30c4a188c5cd82e1084106761278097aa6206a4aed40198032093c06240198db61b0ca1c93e12a0a1cd42788019033a1084000c6230c4a1b6c0008097083e5d2c0b4419da872067421088b100021122108d74f28721854b0f821f033a587c458933503c6106400095d522da24a43e19030815b021c96f8e4b015a50fc33786470666059e5388184821b0d9c93340b1840227e204cc5d9016101165db8bd1160a2b94613402d849e00b402284e91ad6182414082452aca6132022c69d048a0c5a016c02d008a026439a824f0f92379c6b595850422089c6c782f70cde188c2218d95021a076c27d83830ba200040f9802b0042059c1a5d5ed1e520f820b3c7c905ae1cbcba480b10fd227dc51689e50b6a281a022c22d084e5c740b3402d81020114016985905ed00b63e4802d12850d0e040943e84f709ecb614341846a3c648fe83b1059b08d4910400180020b32051c0010145039e00080e6813b000404e40978002025a18ac0010629086e000821a8677000426b43338002118a198c001105903fe00080fe8657000422f432980022d1207dc00101f50c96000875286470004c57431d80023b5217ec00105f90c6e00085f2862700046e5430980023bda00cc00100310c1e00093ba860b00049d6430380024bda17fc00125d90bae00092e285c7000493a42e18002480a0e0c00103810b6e00091c4859b49d4b3e42bda0a23ec40c3921c85730aa48a442b180121a0a104c20901810a866378501156508fe11f87aa850f0304b9f95d508365b0c6fe827bad4e00ac6799591156509b67508401176102260448c3484cf32246c0425984f63b3c12c87d5307a0f841548eda84b3096472e803b04f63b3c13681b1074e099c9b9854b24de0f8400a829d052a3aec75386092ab651ec74886551a09099e13d8ecf1db60aa414b8266808304c40204259850e3b6c15483e104b23aec14cc04504210a1e13d8d671d9d09ee13681b106963b4a139c5c1000909b60048edb053e08b475d426787c2081c7534259853e3b6a126c57306d25bb43b94241a2ea0a5c87040a381fe028a0fdc3ad21fa43cc1d98ea883db080c0fd81ed17ae003c542419d820a067211fc009132908ee004822e8473404454482db170508de1fc8004842f100400241b1836244dc3e491af047208dc11d8239012a085a11dc3e1048206c489b87c9235e14e41f08ed7307a0e9c1df91a31b5e463211cc1b1226e3dec11c823b07c208fc120c2a9236108fe7bd8d6723463dec0d89137047208ec1f091811dae5bbc09b8775044e41f211dc0451e5508e60d891370f9246bc11a8004836306c410cc29d07c106c60d88217814256348c082172a8d) (ReplayFast.packedGroup 6 0x4a0cb8a8e9507fe5f22062d50b049e44c205bc22f089e1e1a053c8ab0009029628a85650ad61a0a04cc19f024e46cc08787ac812f167403c803100e214843ab875b0f621e5c05282752d9500ce10583ab0065009e05e80268113026404b80290f920b5c044822d0002576c9a984a7157222cc5444097874e029c04c81f3005202243e480010f6a0b5c1d380a701020c7c52a8a89012e2aa204cc2f50051025e0b584b1156d017e000805e805300a400087330cfe191c07485bf0dbe0e9c05381f3094e0224040831f15522954544823902d500a600087330cfe00a41d380a70222055499c92772e96070c213820b002e2312044c3a7014e0204044824f012e04c408282df1ae1025e07480010e66025c04482d7094e01b4040831f018e001204bd3532f5a19ec34b8699060902260368081049e0e9c0538131020a020419c80e900020e9c21380a70e660224340959f1666239495f408980021ed458889f101020c7c6a396970f660f240448aeb1b662caa044c02b273e2bda043c0010e661b7c18184888103000404087c9012d020600080e9018901fe39780988083338c5884003802649ba000c62501021ccc0a9807f00821b6c00080b7047a3ca2000c0410db6000431281530e6601fc38d80fb0c8621e45cd88c70c46020400192ff037d000e3218645010e44e40d884a701ea0414088912f0056000c2f39673147e2bdc1268166810f08e40888089267e49dc04381f1262e3e844d94087874e021a044c1550471021e7d18a24808300040a9873300fe1c6c07d86451736231c31180810dca0c7c020823902aa08e407a933f01f2021cbb682d90bf5021e04382d917422e7c3308ae2810f28345f882470f0a21549bc802a8083054c03f80fb0e661b9418f808100021c6c3228b9b118e188c30a80c10082021c07a933f01f202245f78b8328760ce45d7408982a601fc5cd87330e3602044638645000203ec37280c10082021c311933f01f20c7c0449673000503e698b84a0811302040a9873300fe2e6c38d8645000203ec37280c10112000c19c8204811331ec63c84ad1651021e04081530e6601fc4638b9b0e36191400080fb0dca03040aa8041863e041414881812a72037c42280f905061f9455a87cb2da20ce4133400182a601fc07d87330e3619145cd88c70c4a020404380010dca507c27d80bf20220764a0f8105000a093c05e837724de075420d8089002646ac1f3826c8003021c0a9807f01f61894399871b0c8a190c43c8b9b118e020436d80b7022640440028041246e54148988fa1000101060348f5d013e010452a41138e660204312815300fe021c36d80b7000a132425380fb0e360bac5cd88c7041604440898f7307923c845e6934d05b22dec5018b9f15c62df49de93b882270cccbdf40b7847a087a043c1530e6601fc38d86450c8621e45cd88c70102283457b8b8317da07d41a2811b010e507c1058111028e13240028bef02c2044c20d8beb005602dc2eb969482272f4428a964f05362892043c239052101fe311862501021ccc170807f094e048ca0f8113141a2bdc5f58a8902b61dac40b81a30702021c5e8837126222fb2043c6230c4a00ac0898a0d05c22fac0408af700fe129c0ad876b102e4e541e481a307025dac0a98087000a59d42588bee82b728340ff80048227020403f84a70246507c0f986250c460b84bb581530e661b9405f831f00560084388872f06aa1f8497a815b13ee28b44f29381280e085411884fb03b2076cbe182d5140e044c501415b80fe129c312862305c25dac0a987330dca0c7c0158021016a056c1ea800482b7189431182e12ed6054c399807f094e1b9418f802b01022c74c5882172f0d01fe31186250056008417085d1010219543558249046e056c058800327ce28fc03f855d07a255cc9c48beb272a5784296859b2aba4f8c2e3415b846e0924311862500560084170815b141a2fac0fa80b50322032c857876b02be058440b8baf17de4e5426490148323056c50682df046d056e11b82490c461894015802105c2020439781f727421fa43f0878b25ea092c51694070462064c04a8197020a261c1f0819126ba02fc0ad97c3140d065e312862305c25daca0f81110db6132400287db1ee5064e0fb819703264fdc4f2815b140e507c36d9334849708dc124802b27421fa416f92e6846f0924311862500560b8404089f715ee2c74c5882010e5e0d54bc387e9103a08dc9ca42498c461894015802105c2020418f824913ee246457b8b1d0402087c397824b165a001467982d905ca2b8c4918a5484971dbc2794249863e188c312802b00420b84bb58081065a3ca44b48a0d17d609244758002849328346f3800517de0c040ff423d918e1c6c5e6823d05d5054e34e808102a6087c794424797e22fbca498af682a7020412380b102a61f4c3f087d910b61a6c0158003273e2834bb69378848f054c3e987e10d3a1b143618081283e07cc125802b043e4e7a0a9c62505b61a6434d869d0d8a1b0c34380810e66054c129941f020a092c10f83e104ce09247e38265050613ec0ed82230651054e34e86c50102091c0a9824b820a0d2a0a9c081048e041432d84ed0c4a0b6c34d869d0d8a1a1c3858731043e0f84125826705ae09247e383532c3a09943f4885b056214240a98ab68563189416d80812a72)))) (q (q (ReplayFast.packedGroup 6 0x1b0c08c82451ad62dccb5d88cf044e06fa08cc153084e1b3c0008143287e577c361856d1b160e0c36d82d302320b246cb415782a61b6c36b802d1175054e000943f0db61b5c2648f211141050e20681430fb5051e2f08104828713242114127800a00ac63884cf19e62902091cbd103e20b9471d8a9a82370cb40b5411585ae02dc0888aff12160704a70823882273c2c84f81eb2435043e0008e00819303248f840d182222192064c0d1019247e2077c865287e03ba045d3a704b1006e00d802301160b140f7410983564a7a079cf310e1e4142068c3bb075e3bca066cf3b052a3c7a064cf130762486a062c1df13d5030e8a291710ee63da203dc0b10a1632da02ac40b122a4a7c1e1936510ea0e3201dcd471ebe030c05e966703da2a94a4e8f5e807300ec75e80390e0e3b2a01cc03b1d7a00e472d804724de3b3412782a504b100e60648ec90a7200ec75e97770f361e749478741007249bc766807b01823b0432c83cd1b860efc75f4039aeee1e8c3b380c51d3600ec75e804901be01547638401007101560648ec9018a3eac01d8ebd0092037cbbb879d0e8214e402a803b1d7a152cc1e86db077e5d6c0608ebf1b861954a3a8286819300ec6a38ebc818b00ec75e824304b2031402481ba818b0964062803b24de3af2062c2a51d9901ee01d8ebd21563afcbbb879d0e8214e476684bd018100e60c380391a4500ee01d80e91d9500ee064803b1d820fc4685403b86d200eca8585b714a2001201dc03b1a26396a01dc03b01bd01561548ecc80770a8c1278258806751e4010400f800a00cc05788ad001e00ec1d38131045a5d3cadf8227293a4232019c0af115a0a64007803300760e9c09883f907fe01548da83c3027e14b4adf822723590156057800f07025192007c03b0066003c057811100aa0fe49b980c5074e04c4a7f937b046a14ac03d80cd0cb201cc04f8b30819b0efc8f5407b846a00c416b80f50262366c4044055809200cc01d800f015e031445683a7026253fc06880f324220d7403d83bf23fa015401880cc81e700c445681311b3604941df829722150346024937300620e9c90a835d00f60efc9008055019b14840688108806700ec05780c5019a00cca7f80af115a0a649b98fbf02620a2c01a8d9b077e3e62019c22d0532033405788ad1f1a00ec06283a709da04c409f80330e9a1964b08883708f900ce05788ad053203341e3841b1156082c01982f510ca18ac3bb8f7312360e94a6b929f0f5e0a3c7ac40cd815e0e9ca4e80af115a0a64066803b045a0e9c098813f0a5a56fc1138f40819b53fc05783bf046a02bc01d80c526e60a640668f9b024a0a5c7a740cd8a5a0b5c07a88090afa05dc09282971ea100ee05780c5053222b47319373007639bc73683bf078a3984b32857d02ee399201dc0af115a0a647319373018a0e9c0668f1d29fe599432c803b1a0a089c74b40cd915a0a647319373074e0fe478194ff077e599477686590aaa00eca0240c5853222b415b83c5077e031477d8e6707f23c3a062c299056e4dcc09880c5024a28e2062c2cd018a10cc8fa40c587f210cc8f240af818a001406680af05321f543e4822d01f102be062814b001e3cac06680050faa043c3e4820b015e03cc2108dc50152102c1db83b12c9246e42008f80815f507c0bd80af0cf103ce0bd8d9101f5033606287c90416003c06680f302264d2c48d86db0f22130446287432d05044e066800f067e044c08a96e70f5e248c31541158226003c26c941f0c55044e00780c5019a0a6419f80f30faa00143e4813102261084054822d0816103c91384c102f20c34bbf8433220d044e27b84a7019a003c062833f029603cc1e4831f053200143e482d7041603ec2d581d12dce05940e6802b02261704587816b17b5044e0e69643013e0452087c20b0e0216bc07d934681e71f5406680c5053200143e488ab021e003c43286db09b2248c07981732dcd043e08780c50416246c35587d5000a0a643e4874d115613dc15b80cd001e044c0ba84c1118a0ce4b4141138f92398c11681d1027e09a414b8932821f1f5400280c505321f243a680c505ea5f4a066c7d5018a001414c822d02961f24105800f0262043c45896d5019a01ac39a80810d3a50fc1d580fb1cc604fc089831b1f46089c0f5843321223d0c1f9908282271f2428981eb05de089c318828f20d9043e3e48f731a7e11ec12b40fbabbe3b44c2d81ee819b22c4add96d4818f0a240fd40c5814a001205bc0010d010296105933910de03a4549800f026202dc39b8111014a03140009235118a1a0498280170286031a062c20b152602dc39b80a502224ce443780e9001e04c491a88c5018a5d3c0b48017018d031605b8737018a147c289800906610316105800f016e507c26c8a930e6e0294210933f123e0c1205bc7d504164ce44378921262e2a4c00780c50e6a246c9a59235118a004c06681c928ae02da066cc6317a60faa062c9212672108400780c5268e1c1406684191e564d5405e40cd84164ce407481571526003c3a88b0b115503161058157023e248454980c52636033207cc1a1027d033607481c32c9628142e08ba6818b13dc105933910de03a449093170842003c06240c794a256fc0668229194a10cc89e8f610ee64542062d3552daa0314b33934d081a090c19f886512b2) (q (ReplayFast.packedGroup 6 0x132439a94390036007c00c80250082587c02d837706ea0de4c1e85110a260044009801507d6110c02f834109c61c6202fd61f232a03a41c0825b158a15ec6d6921880b7011400d9439004a587c011804101d2007c00c805b2c3e03a407c405b82f6008a012c045004603a400d801f00320014012805b2baa017c5d9822b28b60bda02fc02309920ddc1ba83790a22144c009801507d6110c81d8f2f07f2412a02dc66b01e60dd46b49046804b0014022802301d2006c00f8019099213e439a8001103206dc012866b06ea411a012c001103201140128089146e11b44f2402581020c7c011801b000a011425394391536100c5e881951609007e022801b003e037c05b88d0803f008c05b84a728720104af69195158a587c2bd898713b251c446889c312d61fa437c8a55292a0a9c0b1401b808a50e420d801b016e007c0ce802505ba0f8402cc059158900960229439033a106c01184c900b62b1406f84eb004a0a8419683cb17f5016e0229439033a106c01184c900b6037c275802505420f2c17382e91519016ea1c819d0836010402cd5ed05ce00ce8ca80c1007233cc09b8ab2803f008c00d841b09f21cd419c86db1a76007a00dc00500b2008ca1c84f9008a018400d80e900be00cc1e395050836132439a82f701d64a7c93387770812016a019c2d701d22ecc8ca8987042257b4118803280370164030841b008a008c26484f928721b6c1278069028610bc04783e70036194417b406981d20adc3a68bb3027e1964562405980460164127831f000a0efc030841b008a132427c84a728720bdca2d8069028610bc047801b07cd01a616b80e900d24654035406980d207cc16b80e900d657b40b58cf3163901ae13d80f280d303a4b61898701e5016600283bf00c20b5c02280e92872017c17b945b044e01ac1f0806f00b22bbc03489ee80b303a43a183950a960162037c0e92d4e61546b380f280d746544c395ed00d301fc0104061810201841df80012bf6191c32a8339062226e2030c02309921cd40008081049e13e420d804500de03a40028bb305521d32022c045004601a436a84f902aa4fcc0a8812100d601843389533266d0186011804500d213e403586cb263a4fcc39a8dc702aa4edc030406b804601ac6a384f902a2011403486d50836071c0aa93b70e6a01860f3806080d7008c27c8151008a01a436a841b038e51940aa40698046050c02284f900d205540a8824f04860c72034c02309f24fcc0a8811f00d21044b7f40698046011427c815102420ce41888d4700c31b6c09892bf2be610ccaf8405bacfa001402d8d6b119e390a02fc0230006050ca98842e80b72ecc7b982a70e9901160408735008a016cc1e943f0eee152c20d831480b7008c27c8151024203a439a95bb00b50116b34804480b73bd472140458102008c27c93b7263a24d4022851b0eee04747214045804613e40a8811f27e64c740aa80e90e6a50e4a6e810d000602b41d1933d02d222c40028f730102008c2539439012a0112011c0e900461cd4372805b01021b9c34b862d0a9609bc6f3941d1c960214002405b804603a437380810e6a1b9434b862d0a96505c02d82570122029a011c25100be089c01180012f5a1a6434b8305021d008ea1c805f00c2093c39a934708360e9ca67826f05ae0c7c17b84fb03b2076c01193530dbe57743da82d50d3a1a5c07881090656001413d86c9077e01d415e98b08047533c05f8d8f0652152c05383e507d203bc0118d7e80c34d2c02f873505ee01ac08484fb03b6575412780051b8a60f41bc93532bba0054187975880bf4d2c02f88d100c250e400280690836021c04e8d47045d0276a1c80cb0f6a0f7a034c31f046601a414881f3069e1f9c445810501be061404480212f2e2b12030c061010e1cd49a3841b018a50e4089809d14de032a04ec735268e152c1df809d14de0a1a089c735018a06e439a93472872041400f406180c20356a1c80af0209018606280610e6a1b7c34e869704fe007a030d83d018a00046dd81130e6a1b142b6943901aa053c030964f030a082c9a4414f818a1cd4362860e82271cd4362856d287249dc11240d5818a00049aa40c58e6a5cb410a831f2872031416880bf269652d401580210bb2067446895f50521032ea1f82cb18624ba405e40c58c8e0854a1c8113029e06740f9867d01aa02d42ec889d0f7e1dc406580c50009053e137820b029d054e1448a73086643ca089c31f04de191ca1c9837033a08cc148812f004101d603a83f9080248146f882c3022501d61458fad1cce3ea47988f950a5a0fd4b7c80d71f3e23d46f883e500ea008c2ba82c30b2e3d4c4d38f4482330edc8a240ad83d2063204dcbc9205102660178d0e812f098c44e969e81070a5c86c402d8e5a221c42c888b24c2214c3e992f510be05842568203068e17642ae80b50106098c989929107a25354ab980510aae01e404d852d0132025a001c11900061324790943909f2002436786db04224bec6b3841b02f602b2001c15300061b6c36b84cd2bce00b412b41538232055c211840b02860e0c36d800102b64cf2001c4230816109c00486db0dae0f1c6b3800302a6506208cc1190475056e16082710e29055e0ab86db03b2078423d86d704ad055eaef81e10846103c4d18153b072108a08cc6cf0db6055c0b881530286) (ReplayFast.packedGroup 6 0x90c0088007002618c4a2e953305f20e9c07480308027004400983a70046123c0728229049e03a401380fd05f200c2013d36f002e009a018c009293a093c01840138022001c01180e52a66565418582f9001203a412783370062527468580b9002e10dc0804011800e083c011822f00224d940e282250046123c12780e90a9a08bc0089365078e0e9c0e2800701ca0b1c16480132a4a105c0829367007a0be419c820d00621ce462d81c914e500f60748f23067e4cac7d086d5014d00c602a829f23c63e3c69b90c68023001c1078023091e004411781c5044a08bc01180e92e9e093c68082130f361ec42478011009600ac2a681c5000e039416480210026176402c82f9041a0ce419b8c292fa6041403a8131124243c403d8739007a4e140188c5b14e601cc9c54059804608bc0e280e5091e03a42a6801300964a048e080590366005c037405980fe0412025c28d053e00e4060803f87760162003c023000e00fca2e82f90616012ca4e824f0b2603a4114812300ab42d48a38d371ebd012e0118007007e0394004929d12b21cdc2e1403f8b2608a4b2f81411c7601b40478208800f008c32a80e901ca03d418f8265045e1a0488182150c2a565c3d7842d03960be41568141049e008419b803f074e123c0828131000e29cc6b180171ed5001eba78d0104261e743a087a10fa21e8c3ae879b0f6201540398759000e012c2c185d9012e006c3dd82ed10ad012e8ef96cb218900fe074974f016e00fc082804b014a29ca025c131007a30a468082130f361ec432a804b00ab397c0758ee8809700ac039801b00622f5a01fc22f2e9e3404109879b251e1ec40208169139603bc025873f19de234c74f836b13ad008e01180bf007e18aa025c041139633bc7be89d6807f012c1138023048608b430495ad0caa0bc433a8afb1aae4ab4a129635003a0be45cd932b1f4605a4a4e824f03ae5d3c109879b0f6205a404d8135007e33bc85f90c11d3a0e64862404b849e008c05f862b004608ec004804b2b5a024c02a8423132e029a049c23f168d0156004823b078e15bc9b28225001208ec1e380551ec60012025c0232b5a090c3049631017e18ac0eb80092e9e084c3cd87b10476012c0aa86090126109c4b18d5714e20be4a4e90b5228e33bc7af409382d24eac39f89952c6a024c0d4409b9f16397c0f58f408047093c011949d0135008e011809b045a1f240208d131395026e01180f1045a026c07b81eb044e423c1548fc881ef008c04d81d70f924c14109879b24d603c411380f705523e3c847805324b20ab495691d104860d7c06b88a7218d03de113809b03ae1f2498282130f3603c46ea895d1f9249ac029855724b20ab4956902304861ea47ed40f19cf60aa47754023831203a406f802305520ae46898f6c81df08bc0b4873f01f103ae6778e9c81cf0e7c000898e81ab0aa47eb40d381a6196487e403fa056477c846803f1a09032eacb925d0f5d031e87e8f4d0cce4192062cf3320ae34dc7f040a5814a109a05dc29b043102be6a89646815b0f8414a9062813b0d3cab780f6812b07640f18f39263900c62ec80b52fce0f44af193790b7200c442992f504c60984029932d2c5a01c200fc01f01764c5c31e407d827a0aca036c593045a002494e85bf0ae606f40d28141118e1c7404a8cb7013a01b423980c1053a5bd4172807d0bb227f2036c06d05ca1ee410d829f1e2101b6060803908da01b4522409d813a32645fe846d05f5027623980c1053a0b9403e8a10812b02545648ac315220274568409593ca02545668a8f14ca0cbc097409593ca02545358a5d14c6027619784652e89025665b92e112be22443dc81cf0fd60cbc9cf408f8b2608b4004929d0ae600ac53881bd034a05046148cb7011e0cbc9cf82e513ca2a840e98a5e811f00ac5048b4d17ae1ee44af406f9a024c1405e806f011e23e46859527228654b48a34091835e084a047cd0b216901be8a48f6d00de0ffc8ba408984ae0e8408392ce810f017412b848f0027004400980e704490216063964e80ff02bc21340759eda45d43b9914880df5c647b7406b85de18c2034c259077606c2030cf1d05523a2202fc1890369016e14a8eb080b300e408c80c0808b39fc1dc90408083097c854403387720eec7274029a57e57c41dd894e804b3fcc1204023831210d48ba401fa64600242df401b8bb20804397835511de4e6c3f0852d055e235a00ac5c120b1003e00a97350036005401184c9015e106c0078791011e130200dc015004613e439a801f0d864dcc00d80af262e0a1497780090219006e011801f09920054a6b93730006000400d84f90fe2009411d81452baa0adc0024025802a007c01184c929ae4dcc20d823b196600241e3401f802a008c27c9439003e1f54024841b0206008c00a801f26f6143c6a3822f09f238fc15d401f802a008c264943901aa346c20d92bb07ce0724002401b802a008c45680af031d006672b8e7f07f23a2200ac01f002a011406f88d1047200049604015808a006400f8015083650e44c380412bda006c01994b50c8e08e200dc059130d0056004801480330114a1c961f130e008c02080e9094e009400c95ed00522b14a388abd0035009600a8d4728720114020961f003e02e44c3802911a1007e116801480372a2452a81f302350056022802301d2))) (q (ReplayFast.packedGroup 6 0x108c524911d3102441a003c003005e052c0a682f502ee0cfc0078007012a4dec4d9851101f5001e001802f067e003c0a6813102ee1f240d7800126a64c8479c81e323561f54c5083a714923bbcbee80730b7a027ca3640038002035495f95f112ba0a5c7e1802903d500060068003000e000c0008047001a0064247899e803300340018001008e351c113848f003100361278001801a18240008002800f152c0034001b10a0004a10400d801a000c6a38031044e081c00cc39d07c2615412c81b1055201a40f59080801b000c10382430062089c0018d470f9206bc91980910f361e8c3ce928d24d61d743a0800d055a00641d3801d007a3d540279281077e008c77c8e992d8e3c22011c1eb12fe426200ec7c90006351c91980910f3649ac154801d1fa65cc41df9034803b0aa43e480031a8e48cc048879d0e821e6c9358059007e008c94082f90039008e3e48d47246602443ce874100b20aa43cd81af008a008c1df86170cb216747e7880320610066018800d05e20ab43e480031a8e48cc048879b24d6012c1218227003200f408495d51ea90066018800d05e20afc15687c90006351c91980910f3a1d043cd926b0096090c11382a900324a0417c804300b200fc00ecd371f823f7c06d8e7280330aa415687c91a8e48cc048879b251a008418f82d7253e015c17c80370056176401d8aa317b200740fe801912d500ee16b861b1852003c5608e1e806f0aa46a3803b003257548274019a15600dc3cf92c30f461d9c3cd926b0f92109c007833f02fa06b400c403b8552351c01d8e872aaa413a01dcd47055209543ce87410f3e4b0c3d1876724661f2401180592a5a03242108427001e0cfc0be81ad1a46575420780f2801b00c43e480031a8e48cc04887a30eba012c11392ad05ee195400683a7008a013c1df803a809f25749118e870bde4292022c3a71a8e48cc048879b251a0aa41df801d808a413c8248fd30bfe40d2006c0310f92012c17b80031a8e195491980910486008411382d700a20be419b805700ba003439b804e801b2ccc006801d04b501764ae81f324660fbc01594a900763fba02bc79d0e821f24154805d0085012e0018125009600c417793290006015c10597ab023a163428d8d5480bb008c02c8d3730a23c7c08b8f3080b30aa40308fd5022e414202bc0310f92000c02582ef0486013c1df8050809f0be419c833709b651a422580c50552433c9158d371f71008e7e08fdf01b6008a025c0030096081c01882ef04160474289800f0262089c3e482d70006351c91980910f461d7402b83a70836013c0158273024d015e1bb80028097000c103803105de4ab409882430f92000c6a3804b0622000a028c27d2b9609fa027c3e300c1012e17c8339066e136cc23844b02da0aa4062403d855a000c6a382f904ee09e401e4019855248cc01f8057003246cc7e08fd12a5a3f52021cf351fc634dc82c403f8086614201ec03d1f7a48b469b90d0807b257401e803f1a6e255c8d99060808b3414a0285551f95010e8d98f1e807f61448d98f46807b01848d990a6807710aca0240318006081c02f40239d460aa473940118bb2025a003d47b010255f2001c003045a089c0118011000e0a9401887af293a009a018c007054a000c0088023045a089c178949d004e04ac1778104804f47648f08eeb01b6423a003c023000608b41138007293a02aa008c023000608b411380070021008e00187c9045a5d3c00396ed00820a94151828d0c12008c3d7806b05e204ac082402382d2075c10987a30fee008c8129029077639ea011c3a706e6373c0224011a93a02ac1518fc9205207ac73d400380060084003801100461ebc00380ff01d20024ba7801101ca08ec02e8d0104261e743a087a10fba1e8c3ae82570462565c17c82150c2a03d40be826504420b240658017025600e4060803f018619540a086830b06501465b871d0bb2025c2a987bb25ea062c3e287e1110a0aac1ab86af0669008e003801101ca000c07497a1004e010caa387a3004608a40448031048a0a6c1528f6d22ea0ffcc108f6e8047001c072800301d208bc2a681c5010d000e011800700061ebc01d802300061ebc072822f2a120a0434083c724ee274a001c023000e000c004803b8452009c02180e9260a5e8410987a300620a6c152803920ee45d4c108f6f2b7e1dcc09890c3007500c63fb875d04b258441db90810ef644ea001c023006208bc00189210209000e0118215055a03940108105246a04c405880e92e9e565c17c861501ea0d1c00382651a02095c10982310f421f7401e829b0072030401f8759009e014412e87bf25ea04b43f0804b0c5632343558335030605fc47c8f670006599a025c08127d900fe01f8038807b5d3c68082130f3a1d043d087d104b206c4b7687590692013c12e87bb25ea1f143f082ab0cbe5fac9cf82ec8063001c025949d004f446c80f91848047001c008c99f001202ec01c80df054644bc0d883b92ee5001e01180110c62146c99492ad28ba1ebc003822d01ca15d416b80f5063e099419b8339020a49dc26087132642077471b83a302d25f4c15587c50fca02745e840118046001c1168011078e0bbc15f848f020a004ea92819a8023001c17882ef044e08b416b8023020a37a419e83372b2a042428d95d5074605a404640078046) (q (ReplayFast.packedGroup 6 0x106c64d966d0036300a00cc00f000200e414e8e748027435c05e952a8017000c0008d470016004c00ac1b105360a3c86f40138002351c001800b015e00542a580490006351c009822e802b00047f996088017000c6a3822f001600048cf854b037e01246a380190102005200cc001233e152c0df862b0eee50fc051810524ee0c24112400d8002030414d828921d5002e6a380030002002c01c97cf05120a742a58e7500920454a1f81c119ad002e00680490006351c117800b0a96004e00980b7002b044424b8aff1bd2242c0e080670449004e000862b28421b4405184e11b15002eae2879d0e821e8c3ae879b251a00d429980011fe612fc4bf800b0106454a006c0031a8e08bcae2879d0e821e8c3ae879b251a00d4299800f000a25fc006400f85120a5406f400d8002001c005c3bf0525001e0008feb053a4362002c001129a02cc0604003844e08b40028003001a001c14c8018800f000400382992a35001e0058299000d00361278003800a089c11687c90002000c0068259051e3aa475b8eb1197e3ad2006c7c9000200340d8828f1eae43f488f9129076e1dca006c00b001e1f2400081eb001a0dac836828f1e7e1dcc83f400d800202ac147906480170004b7683b907760a3c87c4003800a000c113822d0f92002c00a800d002602a45398ee70f9202a4005800d1a025d3c000821314e61e6c04d8ea91dd23a4c77286670aae12cc32a8edf004e3b74205801d1dc2535ca14849b093218ac22a86d100c50076410835f0c0234d4adc847f2b123a72009c22d044e000c002800b002a008c3e492270016003400e8d012e9e0004109836b0f36026c87e908b23b6477c02995bf096604c401391bb005250a4a6f810508ae004a014d1cd06be037445382432189009e935928d06b60874ac997310abe5e041358c56804708b400287c91a025d3c10987a30fee229411687c9000a5d3c11380030016005400681eb05ae03d430a88090136089c3e4908d002a42242598401045a5d3c68082130f461d9c1139083210a102c3e4908d063e0b5c01585e50486008482f85dd0eca57d45f5401d8f92371400e8a7323a9007653981eb210d00361d3800c802b06cc36d8146801b0d8c213400b8f920004006800b002a008c3b9801c8047005401483b5004d005600080ec801b003400a8d010f925d3c00082130f461d74011805301b64f1cbaa903f06d5008e68082130f461fdc000950306d653d4796401580020edc1dd9754801b0004b2a8033006100160018227045a00149b9800c800b093c001822d044e0014006854b0f92000400a81050902242c0679418802b1f2400082f5029a00bca10943f1e72346c30281e306325062007c001001e07acb9b400f800241ec1479068801b0004a29951b00320eec003c1eb0002001c15189d4800f0004056400580064dcc011800301ce089c3e48001000a009c0078007001600540069777003b395c14a8e58801b1e6c94685ff077e003200ac0011d020a54757400b80025932003c227000a003c1168029004e48cc01180030002001c68286550015003e0008e8d1ce1002e073854b10ca2b04007862905fa18140f096010c79001e0018001263a034404c801d084d00160118003044e08b4002803101ce002c1df82430f9200048588015052a04dc88c906b01ae001a00ad23300023fd479a904920b23f4c81a80790c02037429c9550801748cc29980db25661e6c3d1879d251a1d743a0897f077e00047e5829520cd00161168227004600c4015831f0f920b5c005802d084e003c6148721004217642f888910fd655bc5428005026e0052016c00b045a089c0118031005648cc18f800301ce0b5c00080db256603343cd87a30eba00841a3801125ea1ef43f0956f150a282409b813b026602d40328fcd00ee0562005c22d044e008c018802b063e000c073800102620bd4177931d01a2026400e80b123561ca401085d900165c24255863506724e6c5bf8bd515e621a45d6400b8bb20b5c29980db00e61d64afa800b17aa2bcc0168bd680630004b2a81eb2cad00a60008148804f000402d8e82804761ec001401d801e042c9a3401980020964151828f1ce900360008e7d052a3aaa003d2330f92000402981eb0ec256fc85887570a06229c4c24003801a089c11680010006001c127808b03625834b7681ea800f1f2411680031a02089c048879b0f464a3c3fb8007003a52740008018803b00041d3921f051a01044e58421079a0a5c205911107763ab200cc027052e034c06340078f9206bc0008a4714725bc400383ff2ca201040f590a0800f000452396f1111a0ee4892828c80070034113822d0002000c127808b003206c2001c00d0f9208b411380010006001c050808b0033583406d986c801b000415281e4800f0c7c1168227000605dc02487c905ae000400380e326de003400c81a7066e008cacf82f1296612842118427033200740fc8c031f1222ccc254023845a089c001804900020bdc6c7802309f61c0c5c7402380421f2416b801d15565b140b783a9193d00760008a391dde001420092248033038c11681010c7a0384385959f2eb100363e4833d021e4d4cad8832305ed001e11682270006000401780072dce0ce426c822d044e001c19c80012dce000c017814d009201fc1df800d08363bf2006c0010896) (ReplayFast.packedGroup 4 0x300020014003919f00120052003c003000a03a40058001049e001c004823b001e030c14490fd1eae1dcc89440058016000c002800d04b20a6c01c400d801a004414782890b0d004601a8573045e57143cd928d0f461d74299879d0e8225fc3d087d1001e008400080110536197c09e97eb21ce01cc0979509055a0bb2008c0010ec6435a002c0e9000615cc1178533001600041278d0125661e8c3fb800f000a00e41448ea91d6e0dba002c003001615cc117800f000a03a412780071a024acc3cf92c30f461fdc3b382430a6600040088289002602f49b786db003e2192009cd01111a23e485a8055089a451a008c003001615cc117800f000a03a412780070c2a3404959879d0e821e8c3ae802101ea0c7c10a80010026195405b85510b065014008854f0f761f141558019138a007c323890b002e538200cc001052630a488590f3220a17041b540138006002c2b9822f000a03a412780071a024acc3d187f70a660004432801326aa04a4958822300323e8405340198ae6003c000916d052604c40528152801f00041d382930109001e000815d004a04e43b9849c800b000c00c8573045e002c0eb92b30f3a1d043d1875d0f364a340078001063e14cc010803302aa001403e897f00e601c4003804d052654241c680d9055a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39031 : (runProg 6 (evenMask 217) (s39031,get4 s39031 0) p39031).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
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
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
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
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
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
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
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
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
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
  intro h18 h26 h42 h68 h82 h84 h86 h88 h90 h102 h104 h106 h108
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s39031 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3647,Z7110,(R u1 Z3 1)⟩,⟨(R u15 Z766 15),(R (R Z4827 u72 72) u96 96),Z7796,(R u15 Z766 15)⟩,⟨Z1944,(R (R Z5750 u96 96) u120 120),Z1944,Z1944⟩,⟨(R u49 Z2932 49),Z6566,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3817,Z7352,(R u65 Z221 65)⟩,⟨(R Z1285 u90 90),(R Z4993 u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2300,(R (R Z5842 u42 42) u106 106),Z2300,Z2300⟩,⟨(R Z3121 u108 108),(R Z6742 u68 68),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z506 u90 90),Z4108,Z7596,(R Z506 u90 90)⟩,⟨Z1467,(R Z5148 u102 102),Z1467,Z1467⟩,⟨(R u49 Z2511 49),Z6066,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3248 127),(R Z6861 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z680,Z4574,Z7694,Z680⟩,⟨Z1765,(R (R Z5599 u96 96) u102 102),Z1765,Z1765⟩,⟨(R Z2671 u20 20),(R Z6330 u108 108),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3445,Z6992,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3697,Z7129,(R u65 Z27 65)⟩,⟨(R u84 Z951 84),(R (R (R (R Z4869 u42 42) u72 72) u102 102) u106 106),(R Z7846 u108 108),(R u84 Z951 84)⟩,⟨(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R (R Z5769 u42 42) u106 106),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120)⟩,⟨(R Z2986 u42 42),Z6615,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z270 u22 22),Z3864,(R Z7390 u108 108),(R Z270 u22 22)⟩,⟨(R u26 Z1304 26),Z5017,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2344,Z5862,Z2344,Z2344⟩,⟨(R u127 Z3163 127),(R (R Z6788 u68 68) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4178 u120 120),(R Z7625 u108 108),(R u79 Z544 79)⟩,⟨(R u26 Z1501 26),Z5167,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2535 113),Z6099,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3266 63),Z6886,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z706,Z4644,(R Z7723 u108 108),Z706⟩,⟨Z1814,(R (R Z5634 u42 42) u106 106),Z1814,Z1814⟩,⟨(R u49 Z2719 49),(R Z6430 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3493,Z7012,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,Z7149,(R u1 Z44 1)⟩,⟨(R Z1075 u87 87),(R (R (R Z4888 u42 42) u72 72) u106 106),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z2133 u106 106),(R Z5792 u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3045 127),(R Z6683 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z354,(R Z3895 u72 72),Z7447,Z354⟩,⟨Z1371,Z5043,Z1371,Z1371⟩,⟨(R Z2371 u42 42),(R Z5983 u68 68),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3208,(R Z6821 u68 68),Z3208,Z3208⟩⟩,⟨⟨Z587,Z4450,(R Z7647 u108 108),Z587⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5434 u87 87) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2568 113),Z6139,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3320,Z6922,Z3320,Z3320⟩⟩,⟨⟨Z723,Z4694,Z7742,Z723⟩,⟨Z1847,(R Z5676 u102 102),Z1847,Z1847⟩,⟨Z2767,(R Z6474 u108 108),Z2767,Z2767⟩,⟨Z3543,Z7053,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,Z7306,(R u65 Z130 65)⟩,⟨(R Z1153 u24 24),(R (R (R Z4959 u42 42) u87 87) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2240 u108 108),(R Z5813 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3092,(R Z6722 u68 68),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4022 u42 42) u72 72) u106 106),Z7576,(R u65 Z434 65)⟩,⟨Z1401,(R Z5118 u102 102),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6019 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3225,(R Z6842 u68 68),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4519 u96 96) u102 102),Z7677,(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5480 u87 87) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2621 113),Z6255,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3372,Z6973,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z747 79),(R Z4741 u72 72),Z7767,(R u79 Z747 79)⟩,⟨Z1912,(R (R Z5720 u96 96) u102 102),Z1912,Z1912⟩,⟨(R u127 Z2849 127),Z6522,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3614,Z7078,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3661,Z7115,(R u1 Z9 1)⟩,⟨(R u79 Z788 79),(R (R Z4849 u72 72) u96 96),(R Z7810 u108 108),(R u79 Z788 79)⟩,⟨(R Z2002 u40 40),(R Z5755 u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2947 113),Z6579,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3828,Z7358,(R u65 Z232 65)⟩,⟨(R u26 (R u18 Z1290 18) 26),(R (R (R Z5005 u42 42) u96 96) u106 106),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2314,(R (R Z5846 u42 42) u106 106),Z2314,Z2314⟩,⟨(R u63 Z3125 63),(R Z6746 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4116,Z7602,(R (R Z510 u90 90) u106 106)⟩,⟨Z1471,Z5152,Z1471,Z1471⟩,⟨(R u49 Z2516 49),Z6071,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3252 127),(R Z6873 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z690,(R (R (R Z4594 u42 42) u102 102) u106 106),(R Z7700 u108 108),Z690⟩,⟨Z1788,(R (R Z5605 u96 96) u120 120),Z1788,Z1788⟩,⟨(R u84 Z2682 84),Z6402,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3455,Z6997,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3704,Z7134,(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4874 u72 72) u102 102),Z7850,(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2083,(R (R Z5773 u42 42) u106 106),Z2083,Z2083⟩,⟨(R Z3013 u90 90),Z6626,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u86 Z281 86),Z3874,Z7411,(R u86 Z281 86)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R (R (R Z5022 u42 42) u102 102) u106 106),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2350,Z5871,Z2350,Z2350⟩,⟨Z3175,(R Z6808 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4336 u87 87) u102 102),Z7630,(R u79 Z555 79)⟩,⟨(R u26 Z1507 26),(R (R Z5172 u42 42) u106 106),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2540 113),Z6111,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3270 63),Z6891,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z710,(R (R Z4659 u42 42) u106 106),Z7727,Z710⟩,⟨Z1820,Z5648,Z1820,Z1820⟩,⟨(R u113 Z2733 113),Z6442,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3500,(R Z7022 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3745,Z7160,(R u65 Z70 65)⟩,⟨(R u86 Z1110 86),(R Z4897 u72 72),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2197,(R (R (R Z5798 u42 42) u102 102) u106 106),Z2197,Z2197⟩,⟨(R u127 Z3056 127),Z6695,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3955,Z7460,(R (R Z376 u24 24) u40 40)⟩,⟨Z1382,(R Z5051 u120 120),Z1382,Z1382⟩,⟨Z2377,(R Z5991 u68 68),Z2377,Z2377⟩,⟨Z3212,(R Z6826 u68 68),Z3212,Z3212⟩⟩,⟨⟨Z591,Z4464,Z7651,Z591⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5445 u87 87) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2573 113),(R Z6151 u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3324,Z6959,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z730 15),Z4706,Z7746,(R u15 Z730 15)⟩,⟨Z1871,(R (R Z5691 u42 42) u106 106),Z1871,Z1871⟩,⟨(R Z2779 u22 22),Z6483,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3574,Z7058,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z152,Z3773,(R Z7327 u108 108),Z152⟩,⟨(R u26 Z1238 26),(R Z4964 u87 87),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2249,(R (R Z5818 u42 42) u106 106),Z2249,Z2249⟩,⟨Z3096,(R Z6727 u68 68),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z446 65),(R Z4034 u72 72),Z7580,(R u65 Z446 65)⟩,⟨(R u26 Z1410 26),Z5128,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6027 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3229,(R Z6846 u68 68),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4527 u42 42) u96 96) u106 106),(R Z7681 u108 108),(R u79 Z645 79)⟩,⟨Z1712,(R (R (R Z5490 u42 42) u87 87) u106 106),Z1712,Z1712⟩,⟨(R u113 Z2633 113),Z6278,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3380,Z6979,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4748 u72 72) u120 120),Z7774,(R u79 Z751 79)⟩,⟨(R Z1920 u102 102),(R (R Z5724 u96 96) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2880 u40 40),Z6534,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3618,Z7097,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,Z7119,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4856 u72 72) u96 96) u120 120),Z7815,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2009 104),(R Z5759 u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2956 113),Z6591,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3832,Z7362,(R u65 Z239 65)⟩,⟨(R u26 Z1294 26),(R (R Z5009 u96 96) u120 120),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2327,(R (R (R Z5850 u42 42) u106 106) u120 120),Z2327,Z2327⟩,⟨(R u63 Z3137 63),(R Z6768 u68 68),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4146 u96 96),Z7609,(R u15 Z517 15)⟩,⟨Z1491,(R (R (R Z5158 u42 42) u102 102) u106 106),Z1491,Z1491⟩,⟨(R u113 Z2526 113),(R Z6083 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),(R (R Z6877 u68 68) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z694,(R Z4604 u102 102),Z7706,Z694⟩,⟨Z1797,(R (R Z5610 u42 42) u106 106),Z1797,Z1797⟩,⟨(R u84 Z2689 84),Z6410,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3462,Z7001,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3721,(R Z7140 u108 108),(R u1 Z36 1)⟩,⟨Z1023,(R Z4878 u72 72),Z1023,Z1023⟩,⟨(R Z2105 u42 42),Z5778,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6663,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z302 15),Z3879,Z7420,(R u15 Z302 15)⟩,⟨Z1355,(R Z5027 u102 102),Z1355,Z1355⟩,⟨Z2357,(R Z5959 u68 68),Z2357,Z2357⟩,⟨Z3194,(R (R Z6813 u68 68) u108 108),Z3194,Z3194⟩⟩,⟨⟨Z565,(R Z4364 u87 87),Z7635,Z565⟩,⟨Z1516,(R (R Z5176 u42 42) u106 106),Z1516,Z1516⟩,⟨(R u49 Z2544 49),Z6122,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3274 63),(R Z6896 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z715,(R (R (R Z4664 u42 42) u106 106) u120 120),Z7731,Z715⟩,⟨Z1827,(R Z5659 u96 96),Z1827,Z1827⟩,⟨(R u113 Z2744 113),Z6447,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3517,(R Z7029 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3756,(R Z7165 u108 108),(R u1 Z90 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z4908,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2214,(R Z5802 u102 102),Z2214,Z2214⟩,⟨(R u127 Z3063 127),Z6707,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z406,(R Z3978 u72 72),Z7487,Z406⟩,⟨Z1390,(R Z5055 u120 120),Z1390,Z1390⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z5999 u68 68),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3216,(R Z6830 u68 68),Z3216,Z3216⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4482,Z7658,(R (R Z613 u68 68) u108 108)⟩,⟨(R Z1628 u24 24),(R (R (R (R Z5457 u42 42) u87 87) u96 96) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2595 49),Z6162,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3328,Z6965,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z735 15),(R Z4722 u120 120),Z7758,(R u15 Z735 15)⟩,⟨Z1885,(R (R (R Z5710 u42 42) u96 96) u106 106),Z1885,Z1885⟩,⟨Z2806,Z6494,Z2806,Z2806⟩,⟨Z3585,Z7064,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3797,Z7333,(R Z165 u20 20)⟩,⟨(R u26 Z1245 26),Z4981,(R u26 Z1245 26),(R u26 Z1245 26)⟩,⟨Z2259,(R (R Z5822 u42 42) u106 106),Z2259,Z2259⟩,⟨Z3106,(R Z6732 u68 68),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z452 65),(R Z4046 u72 72),Z7587,(R u65 Z452 65)⟩,⟨(R u84 Z1429 84),Z5137,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2477,Z6043,Z2477,Z2477⟩,⟨(R u63 Z3235 63),(R (R Z6851 u68 68) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4542 u96 96) u120 120),Z7685,(R u79 Z656 79)⟩,⟨(R Z1736 u42 42),(R Z5495 u87 87),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2645,Z6291,Z2645,Z2645⟩,⟨Z3397,Z6983,Z3397,Z3397⟩⟩,⟨⟨Z758,(R (R Z4757 u72 72) u96 96),(R Z7787 u108 108),Z758⟩,⟨Z1930,(R (R (R Z5734 u42 42) u96 96) u106 106),Z1930,Z1930⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6550 u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3633,(R Z7102 u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3682,Z7124,(R u65 Z23 65)⟩,⟨Z935,(R (R (R Z4861 u42 42) u72 72) u106 106),Z7840,Z935⟩,⟨Z2029,Z5763,Z2029,Z2029⟩,⟨(R u26 Z2972 26),Z6607,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z251,Z3858,Z7369,Z251⟩,⟨(R u26 Z1298 26),Z5013,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2338,(R Z5857 u120 120),Z2338,Z2338⟩,⟨(R u127 Z3152 127),(R Z6778 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4163 u42 42) u106 106),Z7620,(R u15 Z525 15)⟩,⟨Z1496,(R Z5163 u102 102),Z1496,Z1496⟩,⟨(R u113 Z2530 113),Z6091,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3261 127),(R Z6881 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z702,(R Z4618 u102 102),Z7710,Z702⟩,⟨Z1808,(R Z5621 u102 102),Z1808,Z1808⟩,⟨(R u49 Z2705 49),Z6415,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3467,Z7007,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3727,Z7144,(R u1 Z40 1)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R (R Z4884 u42 42) u72 72) u106 106),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2122,Z5785,Z2122,Z2122⟩,⟨(R u63 Z3025 63),(R Z6675 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3883,Z7433,(R u15 Z320 15)⟩,⟨Z1364,(R (R Z5038 u42 42) u106 106),Z1364,Z1364⟩,⟨Z2364,(R Z5971 u68 68),Z2364,Z2364⟩,⟨Z3198,(R Z6817 u68 68),Z3198,Z3198⟩⟩,⟨⟨Z581,(R Z4434 u102 102),Z7641,Z581⟩,⟨(R u86 Z1535 86),(R Z5187 u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6131,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6900,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z719,(R (R Z4672 u42 42) u106 106),Z7737,Z719⟩,⟨Z1834,Z5666,Z1834,Z1834⟩,⟨Z2755,Z6455,Z2755,Z2755⟩,⟨Z3536,Z7033,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,Z7170,(R u65 Z126 65)⟩,⟨Z1141,Z4919,Z1141,Z1141⟩,⟨Z2235,(R Z5807 u102 102),Z2235,Z2235⟩,⟨Z3085,(R Z6718 u68 68),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4006 u72 72) u96 96),Z7569,(R u1 Z421 1)⟩,⟨(R u26 Z1395 26),(R Z5094 u87 87),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z6011 u68 68) u108 108),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3221,(R Z6837 u68 68),Z3221,Z3221⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z4506,Z7664,(R (R Z617 u68 68) u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5466 u42 42) u87 87) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2606 49),Z6242,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3352,Z6969,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z742 79),(R Z4733 u72 72),(R Z7762 u108 108),(R u79 Z742 79)⟩,⟨Z1894,(R Z5715 u96 96),Z1894,Z1894⟩,⟨(R u63 Z2815 63),Z6503,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3595,Z7069,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3811,Z7343,(R u1 Z200 1)⟩,⟨Z1274,Z4987,Z1274,Z1274⟩,⟨(R Z2263 u42 42),(R (R Z5838 u42 42) u106 106),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3115,(R Z6737 u68 68),Z3115,Z3115⟩⟩,⟨⟨(R u26 Z471 26),(R Z4086 u102 102),(R Z7592 u108 108),(R u26 Z471 26)⟩,⟨Z1447,(R Z5144 u96 96),Z1447,Z1447⟩,⟨(R u104 Z2495 104),Z6058,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3241 63),(R Z6855 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4554 u102 102),Z7689,(R u79 Z660 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5589 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2658,Z6314,Z2658,Z2658⟩,⟨Z3418,Z6988,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z762 15),(R Z4764 u72 72),Z7791,(R u15 Z762 15)⟩,⟨Z1934,(R Z5739 u96 96),Z1934,Z1934⟩,⟨(R u49 Z2920 49),Z6558,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3641,Z7106,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,Z7112,(R u1 Z4 1)⟩,⟨(R u15 Z767 15),(R (R (R Z4831 u42 42) u72 72) u106 106),Z7806,(R u15 Z767 15)⟩,⟨(R Z1945 u40 40),(R Z5752 u96 96),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2940 113),Z6567,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3823,Z7353,(R u65 Z225 65)⟩,⟨(R Z1286 u90 90),(R (R Z4995 u42 42) u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2301,(R (R Z5843 u42 42) u106 106),Z2301,Z2301⟩,⟨(R Z3122 u108 108),(R (R Z6743 u68 68) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4110 u120 120),Z7597,(R Z507 u106 106)⟩,⟨Z1468,Z5149,Z1468,Z1468⟩,⟨(R u49 Z2512 49),Z6067,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3249 127),(R Z6862 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z681,(R Z4578 u120 120),Z7695,Z681⟩,⟨Z1770,(R (R (R Z5601 u42 42) u96 96) u106 106),Z1770,Z1770⟩,⟨(R Z2672 u20 20),Z6335,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3451,Z6993,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3699,Z7131,(R u65 Z28 65)⟩,⟨(R u84 Z952 84),(R (R Z4870 u72 72) u102 102),(R Z7847 u108 108),(R u84 Z952 84)⟩,⟨(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R (R Z5770 u42 42) u106 106),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120)⟩,⟨Z2992,Z6619,Z2992,Z2992⟩⟩,⟨⟨(R Z271 u22 22),Z3866,(R Z7391 u108 108),(R Z271 u22 22)⟩,⟨(R u26 (R u18 Z1305 18) 26),Z5019,(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨Z2345,Z5865,Z2345,Z2345⟩,⟨(R u127 Z3164 127),(R Z6792 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4182,(R Z7626 u108 108),(R u79 Z545 79)⟩,⟨Z1503,Z5168,Z1503,Z1503⟩,⟨(R u113 Z2536 113),Z6106,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3267 63),Z6888,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z707,Z4646,(R Z7724 u108 108),Z707⟩,⟨Z1815,(R (R (R Z5635 u42 42) u106 106) u120 120),Z1815,Z1815⟩,⟨(R u113 Z2727 113),(R Z6431 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3495,Z7013,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3735,Z7150,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4889 u72 72),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z2134 u106 106),(R Z5794 u102 102),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3049 127),(R Z6686 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z364,(R Z3931 u96 96),(R Z7448 u108 108),Z364⟩,⟨Z1376,(R Z5044 u120 120),Z1376,Z1376⟩,⟨Z2372,(R Z5986 u68 68),Z2372,Z2372⟩,⟨Z3209,(R Z6823 u68 68),Z3209,Z3209⟩⟩,⟨⟨Z588,(R Z4458 u120 120),Z7648,Z588⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5436 u42 42) u87 87) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2569 113),Z6146,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3321,Z6923,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z726 15),(R Z4698 u120 120),(R Z7743 u108 108),(R u15 Z726 15)⟩,⟨(R u104 Z1850 104),(R (R Z5688 u42 42) u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2776 u22 22),(R Z6475 u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3563,Z7055,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3767,Z7321,(R Z139 u68 68)⟩,⟨(R Z1154 u24 24),(R Z4960 u87 87),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2241,(R (R Z5814 u102 102) u120 120),Z2241,Z2241⟩,⟨Z3093,(R Z6723 u68 68),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4024 u42 42) u72 72) u106 106),Z7577,(R u65 Z437 65)⟩,⟨Z1404,(R (R Z5120 u42 42) u106 106),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6022 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3226,(R (R Z6843 u68 68) u108 108),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4520 u96 96) u102 102),(R Z7678 u108 108),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5481 u42 42) u87 87) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),Z6258,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3373,Z6974,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4742 u72 72) u102 102),Z7768,(R u79 Z748 79)⟩,⟨Z1913,(R (R Z5721 u96 96) u102 102),Z1913,Z1913⟩,⟨(R (R Z2855 u87 87) u120 120),Z6523,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3615,Z7079,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3663,Z7116,(R u1 Z11 1)⟩,⟨(R u79 Z791 79),(R (R (R Z4850 u72 72) u96 96) u102 102),(R Z7811 u108 108),(R u79 Z791 79)⟩,⟨(R u104 Z2004 104),(R Z5756 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2952 113),(R Z6583 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3829,Z7359,(R u65 Z233 65)⟩,⟨(R u26 Z1291 26),(R Z5006 u96 96),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2318,(R (R (R Z5847 u42 42) u106 106) u120 120),Z2318,Z2318⟩,⟨(R u63 Z3127 63),(R Z6747 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4118,Z7603,(R (R Z511 u90 90) u106 106)⟩,⟨Z1478,Z5153,Z1478,Z1478⟩,⟨(R u49 Z2518 49),Z6078,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3253 127),(R (R Z6874 u68 68) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z691,(R (R (R Z4595 u42 42) u102 102) u106 106),Z7701,Z691⟩,⟨Z1789,(R Z5606 u96 96),Z1789,Z1789⟩,⟨(R u84 Z2683 84),Z6406,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3456,Z6998,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3706,Z7135,(R u65 Z32 65)⟩,⟨(R u84 Z1005 84),(R (R Z4875 u72 72) u102 102),Z7851,(R u84 Z1005 84)⟩,⟨Z2099,Z5774,Z2099,Z2099⟩,⟨(R (R Z3014 u90 90) u106 106),Z6627,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u86 Z290 86),Z3875,Z7412,(R u86 Z290 86)⟩,⟨(R u26 Z1311 26),(R Z5023 u102 102),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2351,(R Z5954 u68 68),Z2351,Z2351⟩,⟨Z3177,(R Z6809 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4342 u42 42) u87 87) u106 106),Z7631,(R u79 Z556 79)⟩,⟨Z1510,(R (R Z5173 u42 42) u106 106),Z1510,Z1510⟩,⟨Z2541,Z6117,Z2541,Z2541⟩,⟨(R u63 Z3271 63),Z6892,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z712,(R (R Z4660 u42 42) u106 106),Z7728,Z712⟩,⟨Z1821,(R Z5650 u120 120),Z1821,Z1821⟩,⟨(R u113 Z2738 113),Z6443,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3501,Z7025,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3746,Z7161,(R (R Z87 u68 68) u82 82)⟩,⟨(R u86 Z1111 86),(R (R Z4898 u72 72) u120 120),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2198,(R (R (R (R Z5799 u42 42) u102 102) u106 106) u120 120),Z2198,Z2198⟩,⟨(R u127 Z3057 127),Z6702,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z3963 u120 120),(R Z7480 u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨Z1387,Z5052,Z1387,Z1387⟩,⟨Z2378,(R Z5994 u68 68),Z2378,Z2378⟩,⟨Z3213,(R Z6827 u68 68),Z3213,Z3213⟩⟩,⟨⟨Z594,Z4466,(R Z7655 u108 108),Z594⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5447 u42 42) u87 87) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2575 113),Z6155,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3325,Z6960,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z731 15),(R Z4710 u120 120),Z7747,(R u15 Z731 15)⟩,⟨Z1873,(R (R Z5692 u42 42) u106 106),Z1873,Z1873⟩,⟨(R u86 Z2788 86),Z6486,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3575,Z7059,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z154,Z3774,Z7329,Z154⟩,⟨(R u26 Z1239 26),(R Z4965 u87 87),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2250,(R (R Z5819 u42 42) u106 106),Z2250,Z2250⟩,⟨Z3097,(R Z6728 u68 68),Z3097,Z3097⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4038 u72 72) u120 120),(R Z7583 u108 108),(R u65 Z447 65)⟩,⟨Z1413,(R (R Z5131 u42 42) u106 106),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6030,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3232 63),(R Z6847 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4528 u42 42) u96 96) u106 106),Z7682,(R u79 Z646 79)⟩,⟨(R Z1733 u42 42),(R (R (R (R Z5491 u42 42) u87 87) u106 106) u120 120),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2634 113),Z6282,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3392,Z6980,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z752 79),(R Z4749 u72 72),Z7775,(R u79 Z752 79)⟩,⟨(R Z1922 u102 102),(R (R (R Z5725 u42 42) u96 96) u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2881 u24 24),Z6535,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3619,Z7098,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,Z7120,(R u65 Z20 65)⟩,⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R Z4857 u72 72) u96 96),Z7816,(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨(R u104 Z2010 104),(R Z5760 u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2958 113),Z6595,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z244,Z3842,(R Z7365 u108 108),Z244⟩,⟨(R u26 Z1295 26),(R Z5010 u96 96),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2328,(R (R (R Z5851 u42 42) u106 106) u120 120),Z2328,Z2328⟩,⟨(R u63 Z3139 63),(R Z6769 u68 68),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4154 u102 102),Z7611,(R u15 Z518 15)⟩,⟨Z1492,(R Z5159 u102 102),Z1492,Z1492⟩,⟨(R u113 Z2527 113),Z6086,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3258 127),(R Z6878 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z695,(R Z4606 u102 102),(R Z7707 u108 108),Z695⟩,⟨Z1798,Z5613,Z1798,Z1798⟩,⟨(R u84 Z2693 84),Z6411,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3463,Z7003,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,Z7141,(R u1 Z37 1)⟩,⟨Z1037,(R (R Z4880 u72 72) u120 120),Z1037,Z1037⟩,⟨(R Z2107 u42 42),Z5779,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3018,Z6667,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z305 15),Z3880,Z7422,(R u15 Z305 15)⟩,⟨Z1356,(R (R Z5029 u42 42) u106 106),Z1356,Z1356⟩,⟨Z2358,(R Z5966 u68 68),Z2358,Z2358⟩,⟨Z3195,(R Z6814 u68 68),Z3195,Z3195⟩⟩,⟨⟨Z574,Z4422,(R Z7638 u108 108),Z574⟩,⟨(R u26 Z1519 26),(R (R Z5177 u42 42) u106 106),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6123,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u127 Z3291 127),Z6897,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z716,(R (R Z4666 u42 42) u106 106),Z7732,Z716⟩,⟨Z1828,(R (R Z5660 u96 96) u120 120),Z1828,Z1828⟩,⟨(R u113 Z2745 113),Z6450,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3521,(R Z7030 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3758,(R Z7166 u108 108),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4910 u96 96),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2215,(R Z5803 u102 102),Z2215,Z2215⟩,⟨Z3068,Z6710,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3992 u72 72) u87 87),Z7488,(R u1 Z408 1)⟩,⟨Z1392,Z5056,Z1392,Z1392⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6006 u68 68),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3217,(R (R Z6834 u68 68) u108 108),Z3217,Z3217⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4486 u42 42) u106 106),Z7659,(R Z614 u108 108)⟩,⟨Z1629,(R (R Z5462 u87 87) u96 96),Z1629,Z1629⟩,⟨(R u49 Z2596 49),Z6163,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3335,(R Z6966 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z737 15),(R Z4724 u120 120),(R Z7759 u108 108),(R u15 Z737 15)⟩,⟨Z1886,(R Z5711 u96 96),Z1886,Z1886⟩,⟨(R u63 Z2808 63),Z6495,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3589,Z7065,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3799,(R Z7338 u108 108),(R Z167 u20 20)⟩,⟨Z1248,(R Z4982 u102 102),Z1248,Z1248⟩,⟨Z2260,Z5823,Z2260,Z2260⟩,⟨Z3108,(R Z6733 u68 68),Z3108,Z3108⟩⟩,⟨⟨Z455,Z4072,Z7588,Z455⟩,⟨Z1430,(R Z5138 u96 96),Z1430,Z1430⟩,⟨(R Z2478 u40 40),Z6050,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3237 63),(R Z6852 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4546 u96 96),Z7686,(R u79 Z657 79)⟩,⟨(R Z1737 u42 42),(R Z5497 u87 87),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2647,Z6298,Z2647,Z2647⟩,⟨Z3399,Z6984,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z759 15),(R Z4758 u72 72),(R Z7788 u108 108),(R u15 Z759 15)⟩,⟨Z1931,(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120),Z1931,Z1931⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6551 u108 108),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3635,Z7103,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,Z7125,(R u65 Z24 65)⟩,⟨Z936,(R Z4862 u72 72),(R Z7843 u108 108),Z936⟩,⟨(R u104 Z2061 104),Z5764,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u26 Z2978 26),(R Z6610 u108 108),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z258,Z3860,Z7374,Z258⟩,⟨(R u26 (R u18 Z1299 18) 26),(R (R Z5014 u42 42) u106 106),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨Z2339,Z5858,Z2339,Z2339⟩,⟨(R u127 Z3153 127),(R Z6781 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4164 u42 42) u106 106),Z7622,(R u15 Z531 15)⟩,⟨Z1497,(R Z5164 u102 102),Z1497,Z1497⟩,⟨(R u113 Z2531 113),Z6094,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3263 127),(R Z6882 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z703,(R (R Z4624 u42 42) u106 106),Z7711,Z703⟩,⟨Z1809,(R Z5623 u102 102),Z1809,Z1809⟩,⟨(R u49 Z2706 49),Z6418,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3488,Z7008,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3729,Z7146,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u86 Z1057 86),(R (R (R Z4885 u42 42) u72 72) u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2128,(R (R (R Z5789 u42 42) u102 102) u106 106),Z2128,Z2128⟩,⟨(R u63 Z3030 63),(R Z6678 u108 108),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3884,Z7441,(R u79 Z341 79)⟩,⟨Z1366,(R (R (R Z5039 u42 42) u106 106) u120 120),Z1366,Z1366⟩,⟨Z2368,(R Z5978 u68 68),Z2368,Z2368⟩,⟨Z3199,(R Z6818 u68 68),Z3199,Z3199⟩⟩,⟨⟨Z583,(R Z4436 u102 102),Z7642,Z583⟩,⟨Z1536,Z5188,Z1536,Z1536⟩,⟨(R u49 Z2549 49),Z6134,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3317,Z6919,Z3317,Z3317⟩⟩,⟨⟨Z720,Z4674,Z7738,Z720⟩,⟨Z1838,Z5668,Z1838,Z1838⟩,⟨Z2756,Z6462,Z2756,Z2756⟩,⟨Z3539,Z7034,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,Z7171,(R u65 Z127 65)⟩,⟨Z1142,(R Z4953 u87 87),Z1142,Z1142⟩,⟨(R Z2236 u108 108),(R Z5810 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3086,(R Z6719 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4014 u72 72) u102 102),(R Z7573 u108 108),(R u1 Z424 1)⟩,⟨(R u26 Z1397 26),(R (R (R Z5095 u42 42) u87 87) u106 106),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6014 u68 68),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3222,(R Z6838 u68 68),Z3222,Z3222⟩⟩,⟨⟨Z618,Z4510,Z7665,Z618⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R (R Z5474 u42 42) u87 87) u102 102) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2608 49),Z6246,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3353,Z6970,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4736 u72 72) u87 87),Z7763,(R u79 Z743 79)⟩,⟨Z1896,(R Z5716 u96 96),Z1896,Z1896⟩,⟨(R u63 Z2824 63),(R Z6514 u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3596,Z7072,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3813,(R Z7348 u108 108),(R u1 Z201 1)⟩,⟨Z1280,(R Z4988 u120 120),Z1280,Z1280⟩,⟨(R Z2264 u42 42),(R (R Z5839 u42 42) u106 106),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3118 u108 108),(R Z6738 u68 68),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4088 u102 102),Z7593,(R Z481 u42 42)⟩,⟨Z1452,(R (R Z5145 u96 96) u120 120),Z1452,Z1452⟩,⟨(R Z2503 u108 108),Z6059,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3242 63),(R (R Z6858 u68 68) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z669,Z4559,Z7691,Z669⟩,⟨(R Z1761 u102 102),(R (R Z5591 u42 42) u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2664,Z6315,Z2664,Z2664⟩,⟨Z3420,Z6989,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4765 u72 72) u120 120),Z7793,(R u15 Z763 15)⟩,⟨Z1941,(R Z5745 u96 96),Z1941,Z1941⟩,⟨(R u49 Z2926 49),Z6559,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3642,Z7107,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R Z7113 u108 108),(R u1 Z5 1)⟩,⟨(R u15 Z768 15),(R Z4836 u72 72),(R Z7808 u108 108),(R u15 Z768 15)⟩,⟨Z1977,(R Z5753 u102 102),Z1977,Z1977⟩,⟨(R u113 Z2943 113),Z6571,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3826,Z7354,(R u65 Z226 65)⟩,⟨Z1287,(R Z5002 u96 96),Z1287,Z1287⟩,⟨Z2303,(R (R (R Z5844 u42 42) u106 106) u120 120),Z2303,Z2303⟩,⟨(R Z3123 u108 108),(R Z6744 u68 68),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4112 u120 120),(R Z7600 u108 108),(R (R Z508 u90 90) u106 106)⟩,⟨Z1469,(R (R Z5150 u42 42) u106 106),Z1469,Z1469⟩,⟨(R u49 Z2514 49),Z6069,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3250 127),(R (R Z6869 u68 68) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z688,Z4582,Z7696,Z688⟩,⟨Z1786,(R Z5602 u96 96),Z1786,Z1786⟩,⟨(R Z2673 u20 20),Z6343,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3452,Z6995,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3701,(R Z7132 u108 108),(R u65 Z29 65)⟩,⟨(R Z969 u87 87),(R (R Z4871 u72 72) u102 102),(R Z7848 u108 108),(R Z969 u87 87)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R (R Z5771 u42 42) u106 106) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨Z3002,Z6622,Z3002,Z3002⟩⟩,⟨⟨(R Z272 u22 22),Z3868,Z7396,(R Z272 u22 22)⟩,⟨(R u26 (R u18 Z1306 18) 26),Z5020,(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2347,Z5868,Z2347,Z2347⟩,⟨(R u127 Z3165 127),(R Z6806 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4186,Z7627,(R u79 Z550 79)⟩,⟨Z1504,(R Z5169 u120 120),Z1504,Z1504⟩,⟨(R u113 Z2537 113),Z6107,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3268 63),Z6889,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z708,(R (R Z4652 u42 42) u106 106),(R Z7725 u108 108),Z708⟩,⟨Z1817,(R (R Z5636 u42 42) u106 106),Z1817,Z1817⟩,⟨(R u113 Z2731 113),Z6437,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3496,Z7014,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,Z7151,(R u65 Z66 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4890 u72 72),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2189,(R (R (R Z5796 u42 42) u102 102) u106 106),Z2189,Z2189⟩,⟨(R u127 Z3050 127),Z6691,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z3939 u102 102),Z7450,(R Z374 u24 24)⟩,⟨Z1377,Z5045,Z1377,Z1377⟩,⟨(R Z2373 u42 42),(R Z5987 u68 68),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3210,(R (R Z6824 u68 68) u108 108),Z3210,Z3210⟩⟩,⟨⟨Z589,(R Z4460 u120 120),Z7649,Z589⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5441 u87 87),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2570 113),Z6147,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3322,(R Z6927 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z727 15),Z4702,Z7744,(R u15 Z727 15)⟩,⟨(R u104 Z1856 104),(R (R Z5689 u42 42) u106 106),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2777 u22 22),Z6478,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3566,Z7056,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z146,Z3769,Z7322,Z146⟩,⟨Z1235,(R Z4962 u87 87),Z1235,Z1235⟩,⟨Z2247,(R Z5816 u102 102),Z2247,Z2247⟩,⟨Z3094,(R Z6725 u68 68),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z440 65),(R Z4026 u72 72),Z7578,(R u65 Z440 65)⟩,⟨(R u26 Z1406 26),Z5125,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6023 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3227,(R Z6844 u68 68),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z634 15),(R Z4522 u96 96),(R Z7679 u108 108),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5488 u42 42) u87 87) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),Z6262,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3375,(R Z6977 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4744 u42 42) u72 72) u106 106),(R Z7771 u108 108),(R u79 Z749 79)⟩,⟨(R Z1918 u102 102),(R (R (R Z5722 u96 96) u102 102) u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2860,Z6527,Z2860,Z2860⟩,⟨Z3616,Z7095,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3665,Z7117,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106),Z7812,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2006 104),(R Z5757 u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2953 113),Z6587,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3830,Z7360,(R u65 Z237 65)⟩,⟨(R u26 Z1292 26),(R Z5007 u96 96),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2319,(R (R Z5848 u42 42) u106 106),Z2319,Z2319⟩,⟨(R u63 Z3128 63),(R Z6766 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z512,Z4138,Z7604,Z512⟩,⟨Z1479,Z5155,Z1479,Z1479⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6079,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3254 127),(R (R Z6875 u68 68) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z692,(R (R (R Z4596 u42 42) u102 102) u106 106),Z7702,Z692⟩,⟨Z1791,(R Z5607 u96 96),Z1791,Z1791⟩,⟨Z2687,Z6407,Z2687,Z2687⟩,⟨Z3458,Z6999,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,Z7136,(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R (R Z4876 u42 42) u72 72) u106 106),Z7852,(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2102,Z5775,Z2102,Z2102⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6655 u108 108),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3877,Z7413,(R (R Z295 u72 72) u102 102)⟩,⟨Z1341,(R Z5025 u102 102),Z1341,Z1341⟩,⟨Z2352,(R Z5955 u68 68),Z2352,Z2352⟩,⟨Z3185,(R Z6810 u68 68),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4343 u42 42) u87 87) u106 106),Z7632,(R u79 Z557 79)⟩,⟨(R u26 Z1512 26),(R (R Z5174 u42 42) u106 106),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2542 49),Z6118,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3272 63),Z6893,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z713,(R (R (R Z4662 u42 42) u106 106) u120 120),Z7729,Z713⟩,⟨Z1822,(R Z5653 u96 96),Z1822,Z1822⟩,⟨(R u113 Z2739 113),Z6445,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3505,(R Z7027 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3747,(R Z7163 u108 108),Z88⟩,⟨(R u86 Z1112 86),(R Z4899 u72 72),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2203,(R (R (R Z5800 u42 42) u102 102) u106 106),Z2203,Z2203⟩,⟨(R u127 Z3061 127),Z6703,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3967,(R Z7482 u108 108),(R (R Z378 u24 24) u40 40)⟩,⟨Z1388,Z5053,Z1388,Z1388⟩,⟨Z2384,(R Z5995 u68 68),Z2384,Z2384⟩,⟨Z3214,(R Z6828 u68 68),Z3214,Z3214⟩⟩,⟨⟨Z603,(R Z4470 u96 96),Z7656,Z603⟩,⟨Z1619,(R (R Z5454 u87 87) u96 96),Z1619,Z1619⟩,⟨(R Z2593 u82 82),Z6158,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3326,Z6961,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z732 15),(R Z4712 u120 120),Z7756,(R u15 Z732 15)⟩,⟨Z1874,(R (R Z5708 u96 96) u102 102),Z1874,Z1874⟩,⟨(R u86 Z2797 86),Z6487,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3578,Z7062,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z159,Z3793,Z7330,Z159⟩,⟨(R u26 Z1241 26),Z4979,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2251,(R (R (R Z5820 u42 42) u106 106) u120 120),Z2251,Z2251⟩,⟨Z3099,(R Z6729 u68 68),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4040 u72 72) u120 120),Z7584,(R u65 Z449 65)⟩,⟨(R Z1419 u20 20),Z5134,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2454,Z6031,Z2454,Z2454⟩,⟨(R u63 Z3233 63),(R Z6848 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4534 u96 96),Z7683,(R u79 Z647 79)⟩,⟨(R Z1734 u42 42),(R (R (R Z5492 u42 42) u87 87) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2635 113),Z6286,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3394,Z6981,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z754 79),(R Z4750 u72 72),(R Z7782 u108 108),(R u79 Z754 79)⟩,⟨Z1923,(R (R (R Z5732 u42 42) u96 96) u106 106),Z1923,Z1923⟩,⟨(R (R Z2882 u24 24) u40 40),Z6539,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3620,Z7099,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,Z7122,(R u65 Z21 65)⟩,⟨Z917,(R (R Z4859 u72 72) u102 102),Z7817,Z917⟩,⟨(R u104 Z2013 104),(R (R Z5761 u42 42) u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2965,Z6598,Z2965,Z2965⟩⟩,⟨⟨Z247,Z3847,Z7367,Z247⟩,⟨(R u26 (R u18 Z1296 18) 26),(R Z5011 u96 96),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2329,(R (R Z5852 u42 42) u106 106),Z2329,Z2329⟩,⟨(R u63 Z3140 63),(R (R Z6774 u68 68) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4158,(R Z7618 u108 108),(R u15 Z519 15)⟩,⟨Z1494,(R Z5161 u102 102),Z1494,Z1494⟩,⟨(R u113 Z2528 113),Z6087,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3259 127),(R Z6879 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z696,(R Z4614 u102 102),Z7708,Z696⟩,⟨Z1799,Z5615,Z1799,Z1799⟩,⟨(R Z2694 u120 120),Z6412,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3464,(R Z7004 u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3725,Z7142,(R u18 (R u1 Z38 1) 18)⟩,⟨Z1038,(R Z4882 u72 72),Z1038,Z1038⟩,⟨(R Z2108 u42 42),Z5781,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3019 63),Z6670,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3881,Z7424,(R u15 Z308 15)⟩,⟨Z1361,(R (R Z5036 u42 42) u106 106),Z1361,Z1361⟩,⟨Z2362,(R Z5967 u68 68),Z2362,Z2362⟩,⟨Z3196,(R Z6815 u68 68),Z3196,Z3196⟩⟩,⟨⟨Z579,(R Z4426 u96 96),Z7639,Z579⟩,⟨(R Z1524 u22 22),Z5178,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u49 Z2546 49),Z6126,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3293 127),Z6898,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z717,(R (R Z4668 u42 42) u106 106),Z7733,Z717⟩,⟨Z1832,(R Z5663 u102 102),Z1832,Z1832⟩,⟨Z2750,Z6451,Z2750,Z2750⟩,⟨Z3524,Z7031,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3759,Z7167,(R u1 Z92 1)⟩,⟨(R u86 Z1122 86),(R (R Z4914 u42 42) u106 106),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2229,(R (R Z5804 u102 102) u120 120),Z2229,Z2229⟩,⟨Z3071,Z6711,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z414 1),(R Z3998 u72 72),Z7567,(R u1 Z414 1)⟩,⟨Z1393,(R (R Z5091 u87 87) u96 96),Z1393,Z1393⟩,⟨(R Z2397 u106 106),(R Z6007 u68 68),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3219,(R Z6835 u68 68),Z3219,Z3219⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R (R Z4488 u42 42) u106 106),(R Z7662 u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R Z1630 u24 24),(R (R Z5464 u87 87) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2597 49),Z6166,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3341,Z6967,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z739 15),(R Z4726 u120 120),(R Z7760 u108 108),(R u15 Z739 15)⟩,⟨Z1892,(R Z5712 u96 96),Z1892,Z1892⟩,⟨(R u63 Z2811 63),Z6498,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3591,Z7066,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z194,Z3800,Z7341,Z194⟩,⟨Z1254,(R (R Z4984 u42 42) u106 106),Z1254,Z1254⟩,⟨Z2261,(R Z5829 u120 120),Z2261,Z2261⟩,⟨Z3110,(R Z6735 u68 68),Z3110,Z3110⟩⟩,⟨⟨Z459,(R Z4078 u96 96),Z7589,Z459⟩,⟨(R u84 Z1440 84),(R (R Z5139 u96 96) u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2479 u40 40),Z6051,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3238 63),(R Z6853 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4548 u96 96),Z7687,(R u79 Z658 79)⟩,⟨Z1754,(R Z5504 u87 87),Z1754,Z1754⟩,⟨Z2652,Z6310,Z2652,Z2652⟩,⟨Z3403,Z6986,Z3403,Z3403⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4759 u72 72) u102 102),(R Z7789 u108 108),(R u15 Z760 15)⟩,⟨Z1932,(R (R (R Z5736 u42 42) u96 96) u106 106),Z1932,Z1932⟩,⟨Z2912,Z6554,Z2912,Z2912⟩,⟨Z3637,Z7104,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3686,Z7126,(R u65 Z25 65)⟩,⟨(R (R Z940 u17 17) u20 20),(R Z4863 u72 72),(R Z7844 u108 108),(R (R Z940 u17 17) u20 20)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),(R Z5765 u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,⟨(R u26 Z2980 26),(R Z6611 u108 108),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨Z260,Z3861,Z7376,Z260⟩,⟨(R u26 (R u18 Z1302 18) 26),Z5015,(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨Z2342,Z5859,Z2342,Z2342⟩,⟨(R u127 Z3154 127),(R Z6783 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4170,(R Z7623 u108 108),(R u79 Z539 79)⟩,⟨Z1499,(R (R Z5165 u42 42) u106 106),Z1499,Z1499⟩,⟨(R u113 Z2532 113),Z6095,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3264,(R Z6883 u68 68),Z3264,Z3264⟩⟩,⟨⟨Z704,Z4630,Z7720,Z704⟩,⟨Z1812,(R (R Z5632 u42 42) u106 106),Z1812,Z1812⟩,⟨(R u49 Z2707 49),Z6419,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3489,Z7010,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3730,(R Z7147 u108 108),(R u1 Z42 1)⟩,⟨(R u86 Z1058 86),(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2130 u106 106),(R Z5790 u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3031 63),(R Z6679 u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3885,Z7443,(R u79 Z344 79)⟩,⟨Z1369,(R (R Z5040 u42 42) u106 106),Z1369,Z1369⟩,⟨(R Z2369 u42 42),(R Z5979 u68 68),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3200,(R Z6819 u68 68),Z3200,Z3200⟩⟩,⟨⟨Z585,(R (R Z4444 u42 42) u106 106),Z7643,Z585⟩,⟨(R u86 Z1546 86),Z5189,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6135,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3318,Z6920,Z3318,Z3318⟩⟩,⟨⟨Z721,(R Z4682 u120 120),Z7739,Z721⟩,⟨(R Z1841 u40 40),Z5671,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨Z2764,Z6463,Z2764,Z2764⟩,⟨Z3540,Z7035,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,Z7172,(R u65 Z128 65)⟩,⟨(R Z1150 u24 24),(R (R Z4955 u87 87) u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2237 u108 108),(R (R Z5811 u102 102) u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3087,(R Z6720 u68 68),Z3087,Z3087⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4016 u72 72) u102 102),Z7574,(R u1 Z426 1)⟩,⟨(R u26 Z1398 26),(R Z5116 u96 96),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6015 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3223,(R Z6839 u68 68),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z619 15),(R Z4514 u96 96),Z7666,(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5477 u87 87) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2609 49),Z6250,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3357,Z6971,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z744 79),(R Z4738 u72 72),Z7764,(R u79 Z744 79)⟩,⟨Z1897,(R (R (R (R Z5718 u42 42) u96 96) u102 102) u106 106),Z1897,Z1897⟩,⟨(R u63 Z2826 63),(R Z6515 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3602,Z7074,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3814,Z7350,(R u1 Z211 1)⟩,⟨(R Z1282 u90 90),Z4989,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2268 u42 42),(R (R (R Z5840 u42 42) u106 106) u120 120),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3119,(R Z6739 u68 68),Z3119,Z3119⟩⟩,⟨⟨Z486,(R (R Z4096 u42 42) u106 106),Z7594,Z486⟩,⟨Z1464,(R Z5146 u96 96),Z1464,Z1464⟩,⟨(R u49 Z2509 49),Z6062,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3244 63),(R Z6859 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z671,(R (R Z4562 u42 42) u106 106),(R Z7692 u108 108),Z671⟩,⟨(R Z1762 u106 106),Z5593,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2668,Z6319,Z2668,Z2668⟩,⟨Z3434,Z6990,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z4802 u72 72) u87 87) u96 96),Z7794,(R u15 Z764 15)⟩,⟨Z1942,(R (R Z5747 u96 96) u120 120),Z1942,Z1942⟩,⟨(R u49 Z2927 49),Z6562,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3644,Z7108,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3654,Z7114,(R u1 Z8 1)⟩,⟨(R u79 Z785 79),(R (R (R Z4842 u42 42) u72 72) u106 106),(R Z7809 u108 108),(R u79 Z785 79)⟩,⟨(R Z2001 u40 40),(R (R (R Z5754 u42 42) u102 102) u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2946 113),Z6578,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3827,(R Z7357 u108 108),(R u65 Z227 65)⟩,⟨(R u26 Z1289 26),(R (R Z5003 u96 96) u102 102),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2304,(R (R Z5845 u42 42) u106 106),Z2304,Z2304⟩,⟨Z3124,(R Z6745 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4114,Z7601,(R (R Z509 u90 90) u106 106)⟩,⟨Z1470,Z5151,Z1470,Z1470⟩,⟨(R u49 Z2515 49),Z6070,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3251 127),(R Z6871 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z689,(R Z4590 u102 102),Z7697,Z689⟩,⟨Z1787,(R Z5604 u96 96),Z1787,Z1787⟩,⟨Z2681,Z6346,Z2681,Z2681⟩,⟨Z3454,(R Z6996 u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3703,Z7133,(R u65 Z30 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4872 u72 72) u102 102),Z7849,(R u88 (R u84 Z1001 84) 88)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R Z5772 u42 42) u106 106),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120)⟩,⟨(R Z3012 u106 106),Z6623,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z273 u22 22),Z3873,Z7397,(R Z273 u22 22)⟩,⟨(R u26 Z1307 26),(R Z5021 u102 102),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2348,(R Z5869 u120 120),Z2348,Z2348⟩,⟨(R u127 Z3166 127),(R Z6807 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4320 u87 87),Z7629,(R u79 Z551 79)⟩,⟨(R u26 Z1506 26),Z5171,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2538 113),Z6110,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3269 63),Z6890,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z709,(R (R Z4656 u42 42) u106 106),(R Z7726 u108 108),Z709⟩,⟨Z1818,(R (R Z5637 u42 42) u106 106),Z1818,Z1818⟩,⟨(R u113 Z2732 113),Z6438,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3498,Z7015,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3742,(R Z7158 u108 108),(R u65 Z68 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4894 u72 72),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2191,(R (R (R Z5797 u42 42) u102 102) u106 106),Z2191,Z2191⟩,⟨(R u127 Z3051 127),Z6694,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z375 u40 40),Z3943,Z7452,(R Z375 u40 40)⟩,⟨Z1381,Z5046,Z1381,Z1381⟩,⟨(R Z2374 u42 42),(R Z5990 u68 68),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3211,(R Z6825 u68 68),Z3211,Z3211⟩⟩,⟨⟨Z590,Z4462,Z7650,Z590⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5443 u87 87) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2572 113),(R Z6150 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3323,Z6931,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z728 15),Z4704,Z7745,(R u15 Z728 15)⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R (R Z5690 u42 42) u106 106) u120 120),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R Z2778 u22 22),Z6482,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3572,Z7057,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z148,Z3771,Z7323,Z148⟩,⟨(R u26 Z1236 26),(R (R Z4963 u87 87) u120 120),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2248,(R (R Z5817 u42 42) u106 106),Z2248,Z2248⟩,⟨Z3095,(R (R Z6726 u68 68) u108 108),Z3095,Z3095⟩⟩,⟨⟨(R u65 Z441 65),(R Z4030 u72 72),Z7579,(R u65 Z441 65)⟩,⟨(R u26 Z1407 26),(R Z5127 u96 96),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6026 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3228,(R Z6845 u68 68),Z3228,Z3228⟩⟩,⟨⟨Z643,(R (R (R Z4526 u42 42) u96 96) u106 106),(R Z7680 u108 108),Z643⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5489 u42 42) u87 87) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6274 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3378,Z6978,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z750 79),(R Z4747 u72 72),Z7773,(R u79 Z750 79)⟩,⟨(R Z1919 u102 102),(R (R Z5723 u96 96) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2870,Z6531,Z2870,Z2870⟩,⟨Z3617,Z7096,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3666,Z7118,(R (R u1 Z18 1) u17 17)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4855 u72 72) u96 96),Z7813,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2007 104),(R (R Z5758 u102 102) u120 120),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2955 113),Z6590,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3831,Z7361,(R u65 Z238 65)⟩,⟨(R u26 (R u18 Z1293 18) 26),(R Z5008 u96 96),(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2326,(R (R Z5849 u42 42) u106 106),Z2326,Z2326⟩,⟨(R u63 Z3136 63),(R Z6767 u68 68),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4144,(R Z7607 u108 108),(R u15 Z513 15)⟩,⟨Z1480,Z5156,Z1480,Z1480⟩,⟨(R u113 Z2525 113),(R Z6082 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3256 127),(R (R Z6876 u68 68) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z693,(R Z4602 u102 102),Z7704,Z693⟩,⟨Z1796,(R Z5608 u102 102),Z1796,Z1796⟩,⟨(R u84 Z2688 84),Z6409,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3460,Z7000,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z35,Z3719,Z7137,Z35⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R Z4877 u72 72),(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨(R Z2104 u42 42),Z5777,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6662,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z300,Z3878,(R Z7418 u108 108),Z300⟩,⟨Z1343,(R (R Z5026 u102 102) u120 120),Z1343,Z1343⟩,⟨Z2356,(R Z5958 u68 68),Z2356,Z2356⟩,⟨Z3186,(R Z6812 u68 68),Z3186,Z3186⟩⟩,⟨⟨Z562,(R (R (R Z4344 u42 42) u87 87) u106 106),Z7633,Z562⟩,⟨(R u26 Z1513 26),(R (R (R Z5175 u42 42) u106 106) u120 120),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2543 49),Z6119,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3273 63),Z6895,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z714,(R (R (R Z4663 u42 42) u106 106) u120 120),Z7730,Z714⟩,⟨Z1826,(R (R (R Z5656 u42 42) u96 96) u106 106),Z1826,Z1826⟩,⟨(R u113 Z2743 113),Z6446,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3506,(R Z7028 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3749,(R Z7164 u108 108),(R u1 Z89 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4900 u72 72),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2212,(R (R (R Z5801 u42 42) u102 102) u106 106),Z2212,Z2212⟩,⟨(R u127 Z3062 127),Z6706,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z3974 u72 72),Z7485,(R (R Z379 u24 24) u40 40)⟩,⟨Z1389,(R Z5054 u120 120),Z1389,Z1389⟩,⟨Z2390,(R Z5998 u68 68),Z2390,Z2390⟩,⟨Z3215,(R Z6829 u68 68),Z3215,Z3215⟩⟩,⟨⟨(R Z612 u68 68),(R Z4478 u102 102),Z7657,(R Z612 u68 68)⟩,⟨(R Z1627 u24 24),(R (R (R Z5455 u87 87) u96 96) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2594,Z6159,Z2594,Z2594⟩,⟨Z3327,Z6962,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z734 15),Z4718,Z7757,(R u15 Z734 15)⟩,⟨Z1879,(R Z5709 u96 96),Z1879,Z1879⟩,⟨(R (R Z2800 u102 102) u120 120),Z6490,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3579,(R Z7063 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3794,Z7331,(R Z164 u20 20)⟩,⟨(R u26 Z1242 26),(R Z4980 u96 96),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2252,(R (R Z5821 u42 42) u106 106),Z2252,Z2252⟩,⟨Z3101,(R Z6730 u68 68),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z450 65),(R Z4042 u72 72),Z7585,(R u65 Z450 65)⟩,⟨(R u84 Z1428 84),(R Z5135 u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2475 u40 40),Z6038,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3234 63),(R Z6850 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4538 u96 96),Z7684,(R u79 Z648 79)⟩,⟨Z1735,(R (R (R Z5493 u42 42) u87 87) u106 106),Z1735,Z1735⟩,⟨(R u113 Z2636 113),Z6290,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3395,Z6982,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z757 79),(R Z4756 u72 72),Z7784,(R u79 Z757 79)⟩,⟨Z1929,(R (R (R Z5733 u42 42) u96 96) u106 106),Z1929,Z1929⟩,⟨(R (R Z2883 u24 24) u40 40),Z6547,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3632,Z7101,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,(R Z7123 u108 108),(R u65 Z22 65)⟩,⟨Z934,(R Z4860 u72 72),(R Z7834 u108 108),Z934⟩,⟨Z2015,Z5762,Z2015,Z2015⟩,⟨(R u26 Z2969 26),Z6599,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨Z249,Z3854,Z7368,Z249⟩,⟨(R u26 (R u18 Z1297 18) 26),(R Z5012 u102 102),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2330,Z5853,Z2330,Z2330⟩,⟨(R u127 Z3151 127),(R Z6777 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4162 u42 42) u106 106),Z7619,(R u15 Z524 15)⟩,⟨Z1495,(R (R Z5162 u102 102) u120 120),Z1495,Z1495⟩,⟨(R u113 Z2529 113),Z6090,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3260 127),(R Z6880 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z697,(R Z4616 u102 102),Z7709,Z697⟩,⟨Z1800,(R (R (R Z5618 u42 42) u102 102) u106 106),Z1800,Z1800⟩,⟨Z2700,Z6414,Z2700,Z2700⟩,⟨Z3465,Z7006,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3726,Z7143,(R u1 Z39 1)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R (R Z4883 u42 42) u72 72) u106 106),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2109,Z5784,Z2109,Z2109⟩,⟨(R u63 Z3024 63),(R Z6674 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3882,(R Z7429 u108 108),(R u15 Z309 15)⟩,⟨Z1363,(R (R Z5037 u42 42) u106 106),Z1363,Z1363⟩,⟨Z2363,(R Z5970 u68 68),Z2363,Z2363⟩,⟨Z3197,(R Z6816 u68 68),Z3197,Z3197⟩⟩,⟨⟨Z580,(R Z4428 u96 96),Z7640,Z580⟩,⟨(R u86 Z1534 86),Z5179,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2547 49),Z6130,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3296 127),Z6899,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z718,(R (R Z4670 u42 42) u106 106),(R Z7736 u108 108),Z718⟩,⟨Z1833,(R (R Z5665 u42 42) u106 106),Z1833,Z1833⟩,⟨Z2753,Z6454,Z2753,Z2753⟩,⟨Z3525,Z7032,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,Z7168,(R u1 Z104 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z4917,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2230,(R Z5805 u102 102),Z2230,Z2230⟩,⟨Z3079,(R Z6713 u68 68),Z3079,Z3079⟩⟩,⟨⟨(R u1 Z415 1),(R Z4002 u72 72),Z7568,(R u1 Z415 1)⟩,⟨Z1394,(R (R Z5093 u87 87) u102 102),Z1394,Z1394⟩,⟨(R Z2398 u102 102),(R (R Z6010 u68 68) u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3220,(R Z6836 u68 68),Z3220,Z3220⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R Z4502 u120 120),Z7663,(R (R Z616 u68 68) u108 108)⟩,⟨(R Z1631 u24 24),(R Z5465 u87 87),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2598 49),Z6234,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3351,Z6968,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z741 15),Z4730,(R Z7761 u108 108),(R u15 Z741 15)⟩,⟨Z1893,(R Z5713 u96 96),Z1893,Z1893⟩,⟨(R u63 Z2814 63),Z6499,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3593,Z7067,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3810,Z7342,(R u1 Z199 1)⟩,⟨Z1273,Z4985,Z1273,Z1273⟩,⟨Z2262,Z5831,Z2262,Z2262⟩,⟨Z3112,(R Z6736 u68 68),Z3112,Z3112⟩⟩,⟨⟨(R u26 Z465 26),(R Z4080 u96 96),Z7591,(R u26 Z465 26)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R (R Z5141 u42 42) u96 96) u106 106),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u104 Z2494 104),Z6054,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3239 63),(R Z6854 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4550 u96 96),Z7688,(R u79 Z659 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5508 u87 87),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2653,Z6311,Z2653,Z2653⟩,⟨Z3413,(R Z6987 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4761 u42 42) u72 72) u106 106),(R Z7790 u108 108),(R u15 Z761 15)⟩,⟨Z1933,(R (R (R Z5737 u42 42) u96 96) u106 106),Z1933,Z1933⟩,⟨(R u49 Z2917 49),Z6555,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3639,Z7105,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3688,Z7127,(R u65 Z26 65)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z4867 u72 72),(R Z7845 u108 108),(R (R Z941 u17 17) u20 20)⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R (R Z5768 u42 42) u106 106),(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨(R u26 Z2983 26),Z6614,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨Z262,Z3863,(R Z7388 u108 108),Z262⟩,⟨(R u26 (R u18 Z1303 18) 26),Z5016,(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨Z2343,(R Z5860 u120 120),Z2343,Z2343⟩,⟨(R u127 Z3162 127),(R Z6785 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4174,(R Z7624 u108 108),(R u79 Z543 79)⟩,⟨Z1500,Z5166,Z1500,Z1500⟩,⟨(R u113 Z2534 113),Z6098,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3265 63),Z6885,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z705,(R Z4638 u120 120),Z7722,Z705⟩,⟨Z1813,(R (R Z5633 u42 42) u106 106),Z1813,Z1813⟩,⟨(R u49 Z2718 49),Z6426,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3491,(R Z7011 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3732,Z7148,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u86 Z1059 86),(R (R (R Z4887 u42 42) u72 72) u106 106),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2131 u106 106),(R Z5791 u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3037 63),(R Z6682 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3886,Z7444,(R (R Z349 u72 72) u87 87)⟩,⟨Z1370,(R (R Z5041 u42 42) u106 106),Z1370,Z1370⟩,⟨(R Z2370 u42 42),(R Z5982 u68 68),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3201,(R Z6820 u68 68),Z3201,Z3201⟩⟩,⟨⟨Z586,Z4446,Z7644,Z586⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5432 u87 87) u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6138,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3319,Z6921,Z3319,Z3319⟩⟩,⟨⟨Z722,Z4686,Z7740,Z722⟩,⟨(R u104 Z1845 104),(R (R (R Z5673 u42 42) u102 102) u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2765,(R Z6473 u108 108),Z2765,Z2765⟩,⟨Z3542,Z7036,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3764,Z7297,(R u65 Z129 65)⟩,⟨(R Z1151 u24 24),(R Z4956 u87 87),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2238 u108 108),(R Z5812 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3091,(R Z6721 u68 68),Z3091,Z3091⟩⟩,⟨⟨Z429,(R Z4018 u72 72),Z7575,Z429⟩,⟨Z1400,Z5117,Z1400,Z1400⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6018 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3224,(R Z6840 u68 68),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4518 u96 96) u102 102),(R Z7673 u108 108),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5479 u87 87) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),Z6254,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3359,Z6972,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4740 u72 72) u96 96),Z7766,(R u79 Z745 79)⟩,⟨Z1911,(R (R Z5719 u96 96) u102 102),Z1911,Z1911⟩,⟨(R u127 Z2846 127),Z6519,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3613,(R Z7077 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3816,Z7351,(R u1 Z213 1)⟩,⟨(R Z1283 u90 90),Z4990,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2295,(R (R Z5841 u42 42) u106 106),Z2295,Z2295⟩,⟨(R Z3120 u108 108),(R Z6740 u68 68),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z496,Z4102,Z7595,Z496⟩,⟨Z1465,(R Z5147 u96 96),Z1465,Z1465⟩,⟨(R u49 Z2510 49),Z6063,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3247 63),(R Z6860 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z679,(R (R Z4564 u42 42) u106 106),Z7693,Z679⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5598 u96 96),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2670 u20 20),Z6326,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3437,Z6991,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R (R Z4806 u42 42) u72 72) u87 87) u106 106),Z7795,(R u15 Z765 15)⟩,⟨Z1943,(R Z5748 u96 96),Z1943,Z1943⟩,⟨(R u49 Z2930 49),Z6563,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3645,Z7109,Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39031 ok39031)

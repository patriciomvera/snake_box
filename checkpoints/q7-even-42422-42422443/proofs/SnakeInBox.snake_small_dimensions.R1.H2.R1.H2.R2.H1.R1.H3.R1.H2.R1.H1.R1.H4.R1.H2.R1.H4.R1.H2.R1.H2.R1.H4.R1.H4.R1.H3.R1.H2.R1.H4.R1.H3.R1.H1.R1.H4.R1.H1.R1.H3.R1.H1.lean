import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s38271 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 9002758786880050085908) (lf 57349)) (node (lf 4362346521) (lf 7084387473004291375120) (lf 4362346521) (lf 4362346521)) (node (lf 11806208975238779568160) (lf 819754094670823476) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1076488969238724782) (lf 1004403883113906214) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7453250302387237781643) (lf 3309929) (lf 909828284765110308) (lf 7453250302387237781643)) (node (lf 12550791339) (lf 6862999526919656341528) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092016033906830) (lf 102261024456762) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528440393833) (lf 1044943972181205062) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10182836931262867980292) (lf 1116982327987077144) (lf 1062940778773020710) (lf 10182836931262867980292)) (node (lf 64325255864371) (lf 7084333436405832597532) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608357357895706) (lf 1117005965339525198) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224653533) (lf 747672307484622856) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10537361547) (lf 10939531340) (lf 8707854095871248138296) (lf 10537361547)) (node (lf 66524279119913) (lf 864791188308672552) (lf 66524279119913) (lf 66524279119913)) (node (lf 7047274567) (lf 945832893937762316) (lf 7047274567) (lf 7047274567)) (node (lf 3293453) (lf 76969840771084) (lf 3293453) (lf 3293453)))) (node (node (node (lf 89070240874630) (lf 3244369) (lf 8117396136133673811988) (lf 89070240874630)) (node (lf 417827) (lf 1116971880478769168) (lf 417827) (lf 417827)) (node (lf 12027664488512300269574) (lf 98963563315252) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846332147) (lf 1062972118746890278) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154255887) (lf 3277173) (lf 990902974870536228) (lf 3154255887)) (node (lf 61026049810447) (lf 837753098675372056) (lf 61026049810447) (lf 61026049810447)) (node (lf 50033618214931) (lf 963875879145537600) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905775554745) (lf 115455096979538) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3691192343) (lf 98966985670696) (lf 1044928579018129450) (lf 3691192343)) (node (lf 64324987297813) (lf 819740901605031964) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725987057741) (lf 136347495825504) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105567) (lf 747672310840082440) (lf 2105567) (lf 2105567))) (node (node (lf 85837127537679366701088780) (lf 1135026963804553306) (lf 134148203937852) (lf 85837127537679366701088780)) (node (lf 864792845495992472) (lf 105560632983592) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 66527500754985) (lf 1004400583371014164) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359007) (lf 801717703512834060) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3227993) (lf 9002956945263654748180) (lf 11208351879)) (node (lf 56628540203047) (lf 1116971880479064080) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 837769591349788726) (lf 1663051) (lf 1663051)) (node (lf 13724936103172250681396) (lf 1004423675128807474) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1140973577) (lf 3383707) (lf 8117333095634495160358) (lf 1140973577)) (node (lf 1581201) (lf 1116976278525280280) (lf 1581201) (lf 1581201)) (node (lf 14832787605) (lf 1135012667535917120) (lf 14832787605) (lf 14832787605)) (node (lf 8389615675) (lf 129757338239064) (lf 8389615675) (lf 8389615675))) (node (node (lf 48929945346057) (lf 864790095440904244) (lf 1098976173398622258) (lf 48929945346057)) (node (lf 65424633258007) (lf 981870486714155036) (lf 65424633258007) (lf 65424633258007)) (node (lf 778319) (lf 1004403881100640264) (lf 778319) (lf 778319)) (node (lf 8658067521) (lf 7748461248061741924360) (lf 8658067521) (lf 8658067521))) (node (node (lf 990878240020267148) (lf 684626315713904656) (lf 8707854105766852788298) (lf 990878240020267148)) (node (lf 138001260109995) (lf 1117010363385823272) (lf 138001260109995) (lf 138001260109995)) (node (lf 7449960491) (lf 1044957719029415956) (lf 7449960491) (lf 7449960491)) (node (lf 3260715) (lf 1098955282677465100) (lf 3260715) (lf 3260715)))) (node (node (node (lf 83572548509830) (lf 3440993) (lf 1044926379994693668) (lf 83572548509830)) (node (lf 57728185999399) (lf 864774695634141208) (lf 57728185999399) (lf 57728185999399)) (node (lf 7315497035) (lf 963870382258569270) (lf 7315497035) (lf 7315497035)) (node (lf 8121147479) (lf 14965997628) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 927831143100301328) (lf 8117396146029278461990) (lf 10403094675)) (node (lf 102816485367955) (lf 1116976278525444120) (lf 102816485367955) (lf 102816485367955)) (node (lf 999917328870719638) (lf 119854284357708) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727732019261) (lf 630578717038575624) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 101715631349897) (lf 102265520750650) (lf 8707755016679445807160) (lf 101715631349897)) (node (lf 9076653868811560468630) (lf 85769423945756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925351) (lf 1044957718224109576) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 1062924286098604040) (lf 3285391) (lf 3285391))) (node (node (lf 1269911) (lf 79172353720336) (lf 1269911) (lf 1269911)) (node (lf 68723839311901) (lf 837765195719196718) (lf 68723839311901) (lf 68723839311901)) (node (lf 13429734148749317144652) (lf 122609640030244) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3424567) (lf 828743699055018004) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548869) (lf 3211591) (lf 6789203541226405904404) (lf 548869)) (node (lf 6510092321) (lf 9297996761853464100880) (lf 6510092321) (lf 6510092321)) (node (lf 11806492703664705568800) (lf 837768491838160948) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 70926084186217) (lf 1004411579695415334) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9887580933094851559428) (lf 3244397) (lf 1044936275599491108) (lf 9887580933094851559428)) (node (lf 15772115115) (lf 7896017195049270280216) (lf 15772115115) (lf 15772115115)) (node (lf 7584096335) (lf 927843784262795322) (lf 7584096335) (lf 7584096335)) (node (lf 66528306077785) (lf 1098987168514957382) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10268876947) (lf 819744752848519196) (lf 8707908129171172032550) (lf 10268876947)) (node (lf 29140480991253) (lf 6862999529118679597084) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029675210) (lf 9150566962934502342742) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606975708) (lf 74770817515528) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698111123) (lf 138549404860492) (lf 9003074058645175894072) (lf 14698111123)) (node (lf 66524816023577) (lf 100063074762792) (lf 66524816023577) (lf 66524816023577)) (node (lf 16040927463) (lf 122604942458892) (lf 16040927463) (lf 16040927463)) (node (lf 3178773) (lf 990868890009763852) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409392645) (lf 3162451) (lf 891794094777925652) (lf 1409392645)) (node (lf 29139809902597) (lf 927820695592353808) (lf 29139809902597) (lf 29139809902597)) (node (lf 15503843527) (lf 927840486801653812) (lf 15503843527) (lf 15503843527)) (node (lf 16577880243) (lf 860288695306485802) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301985295) (lf 3375481) (lf 127550328864804) (lf 5301985295)) (node (lf 11745452199) (lf 9297996766251510611992) (lf 11745452199) (lf 11745452199)) (node (lf 12470512453668770955282) (lf 1116998268757835840) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 136905641238713) (lf 1044950569250971730) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5838921751) (lf 10939367464) (lf 7305739413381651562546) (lf 5838921751)) (node (lf 101716973740181) (lf 7600896313666168111132) (lf 101716973740181) (lf 101716973740181)) (node (lf 12839492374438441861196) (lf 105014501302310) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 2056415) (lf 9002758780282980319240) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736230924) (lf 138549404860512) (lf 1062977062656868412) (lf 85837127663781805736230924)) (node (lf 1116998273120764056) (lf 117653516156968) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 66528037642281) (lf 122605479100436) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178789) (lf 7305739392490930634764) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3359067) (lf 1098959680724205588) (lf 13356032135)) (node (lf 127005875364007) (lf 6862891440528599253016) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291179273090748661770) (lf 9150422830154240180278) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104933028083) (lf 105015708975160) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956873) (lf 3539327) (lf 6789203551122010554406) (lf 9731956873)) (node (lf 32439150206995) (lf 927825093638864920) (lf 32439150206995) (lf 32439150206995)) (node (lf 1810581) (lf 963883575726948428) (lf 1810581) (lf 1810581)) (node (lf 16980599019) (lf 1044957723861254236) (lf 16980599019) (lf 16980599019))) (node (node (lf 48932092846089) (lf 98966986162228) (lf 891813885987225656) (lf 48932092846089)) (node (lf 93696104730989123407757334) (lf 1134992876326453276) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321753) (lf 1004411577682149384) (lf 6510321753) (lf 6510321753)) (node (lf 8657969249) (lf 8707691939896383438856) (lf 8657969249) (lf 8657969249))) (node (node (lf 270351) (lf 7084252365015470014480) (lf 9003074072938827055186) (lf 270351)) (node (lf 1126004372998078634) (lf 1135026961187029032) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15906726091) (lf 1098983322371915796) (lf 15906726091) (lf 15906726091)) (node (lf 3440943) (lf 990868890010189836) (lf 3440943) (lf 3440943)))) (node (node (node (lf 5033287691) (lf 3539297) (lf 93462515236900) (lf 5033287691)) (node (lf 57727112224777) (lf 981868287690604568) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710733) (lf 1116992771199860790) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986667575) (lf 127558314950716) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 89619862257680) (lf 891803990382575654) (lf 14161207443)) (node (lf 133603213631667) (lf 9298275989428408090648) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526963769431) (lf 136347495694412) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727329366077) (lf 630578720528236552) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 828746454143238280) (lf 105564055633984) (lf 8560199078488010473528) (lf 828746454143238280)) (node (lf 31339772813337) (lf 1134992876326748188) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925283) (lf 1099000913752653832) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 9003074032256896827400) (lf 3350935) (lf 3350935))) (node (node (lf 1237135) (lf 6715425569931664982032) (lf 1237135) (lf 1237135)) (node (lf 11658900734477227950108) (lf 9298023799943902789678) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16980484331) (lf 120952655151140) (lf 16980484331) (lf 16980484331)) (node (lf 3359035) (lf 945837291111481364) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286739) (lf 3342663) (lf 8560090972305744085012) (lf 286739)) (node (lf 10805780625) (lf 864770300809052176) (lf 10805780625) (lf 10805780625)) (node (lf 581699) (lf 864790089602433076) (lf 581699) (lf 581699)) (node (lf 13577380161132323242088) (lf 1004418176765280294) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9887797112474236461060) (lf 3285391) (lf 111055640952868) (lf 9887797112474236461060)) (node (lf 1400973) (lf 6863008534118911098904) (lf 1400973) (lf 1400973)) (node (lf 6510190609) (lf 963872582355566650) (lf 6510190609) (lf 6510190609)) (node (lf 70926621024313) (lf 111057050468426) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 99516339658901) (lf 89620667269148) (lf 801734196187250730) (lf 99516339658901)) (node (lf 33538930286613) (lf 8043591149838238384156) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956382669815962) (lf 1135024762163822678) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056887) (lf 990866690986508296) (lf 1056887) (lf 1056887))) (node (node (lf 8043618171440365453450) (lf 1135020366734786638) (lf 111056580591676) (lf 8043618171440365453450)) (node (lf 136901614297269) (lf 102259682132008) (lf 136901614297269) (lf 136901614297269)) (node (lf 16040911047) (lf 1062972117002059788) (lf 16040911047) (lf 16040911047)) (node (lf 3293461) (lf 6789149493632830849036) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617319431) (lf 3293523) (lf 990873288056471572) (lf 2617319431)) (node (lf 10773348921001831055364) (lf 963849492611383312) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15503777927) (lf 981883681256456244) (lf 15503777927) (lf 15503777927)) (node (lf 9224480056519836713138) (lf 122606955724842) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892722831) (lf 3539321) (lf 1062970465587003428) (lf 13892722831)) (node (lf 16040452263) (lf 864774698855563288) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 963875879816708160) (lf 14430134419) (lf 14430134419)) (node (lf 1153058410315284664) (lf 1099000918718709842) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429659287) (lf 10939662376) (lf 9002839868166017318962) (lf 14429659287)) (node (lf 101167217918100) (lf 9297996768450533867548) (lf 101167217918100) (lf 101167217918100)) (node (lf 14832853149) (lf 1004379691844468744) (lf 14832853149) (lf 14832853149)) (node (lf 2023615) (lf 6789203534629336137736) (lf 2023615) (lf 2023615))) (node (node (lf 88521223348365) (lf 684626310882066448) (lf 1044943972181147718) (lf 88521223348365)) (node (lf 33539064422427) (lf 136347495530536) (lf 33539064422427) (lf 33539064422427)) (node (lf 13282196222757368004648) (lf 945837291984273428) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3309861) (lf 8117396131735627300876) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9739988966106397196292) (lf 3539291) (lf 9003074038853966594068) (lf 9739988966106397196292)) (node (lf 1035927981531652258) (lf 8043483061248158040088) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129206509461643) (lf 864791191529979958) (lf 129206509461643) (lf 129206509461643)) (node (lf 139104664576181) (lf 122607895248952) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 720655664502898824) (lf 734170311808974864) (lf 8560090982201348735014) (lf 720655664502898824)) (node (lf 92484965266054652776169490) (lf 963853889584152600) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1761367) (lf 1117005965339246668) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 1099000919389798492) (lf 16846315707) (lf 16846315707))) (node (node (lf 84628054252200188107210760) (lf 864791194952532022) (lf 990893079265771576) (lf 84628054252200188107210760)) (node (lf 101717107859607) (lf 9298086840443081441308) (lf 101717107859607) (lf 101717107859607)) (node (lf 942181) (lf 1004418174752014344) (lf 942181) (lf 942181)) (node (lf 17249050817) (lf 945830694041911304) (lf 17249050817) (lf 17249050817))) (node (node (lf 188431) (lf 702640713149677584) (lf 1099005860212703320) (lf 188431)) (node (lf 35738222026805) (lf 136347495825448) (lf 35738222026805) (lf 35738222026805)) (node (lf 16846250187) (lf 122606686879780) (lf 16846250187) (lf 16846250187)) (node (lf 3162419) (lf 8560280119092047478796) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10403029131) (lf 3260771) (lf 891810587452260388) (lf 10403029131)) (node (lf 10920940896786378440712) (lf 1134990677302902808) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 59929625468941) (lf 9298276005921082507318) (lf 59929625468941) (lf 59929625468941)) (node (lf 16712130743) (lf 909835982755938374) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 89620398538776) (lf 990883183661121574) (lf 7748434236364146507923)) (node (lf 8929061901273753084066) (lf 864776894657396764) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1549304248956297302) (lf 1135043453861691468) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 114852675792889672658288700) (lf 6124985639985762959368) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1946378259) (lf 105559559266368) (lf 8117513249515194957880) (lf 1946378259)) (node (lf 66524816023607) (lf 819754091852234792) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852597349) (lf 860278797688422412) (lf 7852597349) (lf 7852597349)) (node (lf 3227913) (lf 7305577262904345001996) (lf 3227913) (lf 3227913))) (node (node (lf 1826959) (lf 7600869285471334072336) (lf 1826959) (lf 1826959)) (node (lf 516155) (lf 927837187193028654) (lf 516155) (lf 516155)) (node (lf 7584210991) (lf 134148203995172) (lf 7584210991) (lf 7584210991)) (node (lf 3522875) (lf 1098959680723779604) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335431) (lf 3293515) (lf 7305739396888977145876) (lf 1335431)) (node (lf 1335331) (lf 963849490866470928) (lf 1335331) (lf 1335331)) (node (lf 56630687948871) (lf 927840484519936052) (lf 56630687948871) (lf 56630687948871)) (node (lf 8255332435) (lf 1004423674323501094) (lf 8255332435) (lf 8255332435))) (node (node (lf 10537279629) (lf 3539313) (lf 127550328635428) (lf 10537279629)) (node (lf 15839084684) (lf 819738702581776408) (lf 15839084684) (lf 15839084684)) (node (lf 1513262256589733904) (lf 1135009369001033786) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 113643491687329514818043960) (lf 1062972121162809418) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 810733705035423890) (lf 85768349966364) (lf 7453313361573549899818) (lf 810733705035423890)) (node (lf 64325255864341) (lf 6863008536317934354460) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332555816989) (lf 119854284406874) (lf 53332555816989) (lf 53332555816989)) (node (lf 115457138689183988937637950) (lf 6272640657369000624136) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51129237020685) (lf 1117010366271782998) (lf 1044950569250865212) (lf 51129237020685)) (node (lf 106115288703129) (lf 105558217064488) (lf 106115288703129) (lf 106115288703129)) (node (lf 15503777959) (lf 122605478903828) (lf 15503777959) (lf 15503777959)) (node (lf 3490073) (lf 8707610877302113878028) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9597689991) (lf 3490135) (lf 891794095985967124) (lf 9597689991)) (node (lf 30239724216359) (lf 9298140877041540218896) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630345) (lf 1135006070466150452) (lf 1630345) (lf 1630345)) (node (lf 68727597867061) (lf 891810589130145842) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892706439) (lf 3391869) (lf 1099008059235991588) (lf 13892706439)) (node (lf 8781505959233624260750) (lf 963853888912982040) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605361344659) (lf 981890279399964736) (lf 133605361344659) (lf 133605361344659)) (node (lf 2056315) (lf 127550328922200) (lf 2056315) (lf 2056315))) (node (node (lf 14429642887) (lf 95668451147822) (lf 1098976173398392882) (lf 14429642887)) (node (lf 134152768102548) (lf 9150449837458353291292) (lf 134152768102548) (lf 134152768102548)) (node (lf 1826911) (lf 122604673597448) (lf 1826911) (lf 1826911)) (node (lf 2105473) (lf 8707664918298619166728) (lf 2105473) (lf 2105473))) (node (node (lf 720662262378037388) (lf 7084234350616960499728) (lf 8560235117180634153034) (lf 720662262378037388)) (node (lf 94905178124558541550665770) (lf 113257214492712) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16644907238) (lf 122605479329812) (lf 16644907238) (lf 16644907238)) (node (lf 3326247) (lf 76971720015884) (lf 3326247) (lf 3326247)))) (node (node (node (lf 84122371432583) (lf 3277149) (lf 91263491948580) (lf 84122371432583)) (node (lf 31338833174565) (lf 9297861658262689251352) (lf 31338833174565) (lf 31338833174565)) (node (lf 128656686538890) (lf 100062001201206) (lf 128656686538890) (lf 128656686538890)) (node (lf 16712114357) (lf 122608834625596) (lf 16712114357) (lf 16712114357))) (node (node (lf 5570224147) (lf 819744752043212816) (lf 7305739406784581795878) (lf 5570224147)) (node (lf 92487031319406406267060242) (lf 981868288093667352) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 103366625961301253300994070) (lf 117655261069388) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9298289549712696230074) (lf 1099005867393450088) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 101715094462601) (lf 100066497790006) (lf 7453376419664914595896) (lf 101715094462601)) (node (lf 7010591510958326464662) (lf 9150548916650155622428) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 843811) (lf 990866691188293640) (lf 843811) (lf 843811)) (node (lf 3187075) (lf 1062924286098374664) (lf 3187075) (lf 3187075))) (node (node (lf 1319063) (lf 810727101253877776) (lf 1319063) (lf 1319063)) (node (lf 68723570860085) (lf 9297969756748374245422) (lf 68723570860085) (lf 68723570860085)) (node (lf 1941613) (lf 12818284580) (lf 1941613) (lf 1941613)) (node (lf 3375413) (lf 9003056020057410568204) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13624270987) (lf 3178857) (lf 1062947375842476068) (lf 13624270987)) (node (lf 10994520702000933650442) (lf 783709904489005080) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1071978770998051014) (lf 9150449853951027707962) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577781943) (lf 108858027212870) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004465157) (lf 89620398833688) (lf 891803991590617126) (lf 29139004465157)) (node (lf 1482805) (lf 85769423487004) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 981897974907617358) (lf 1794139) (lf 1794139)) (node (lf 139105067245789) (lf 8117233999950018412552) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3959644179) (lf 1135012667535679552) (lf 1044936275599753272) (lf 3959644179)) (node (lf 35737953542185) (lf 963869282075574312) (lf 35737953542185) (lf 35737953542185)) (node (lf 7852564517) (lf 891789698409218060) (lf 7852564517) (lf 7852564517)) (node (lf 3178765) (lf 8707529812508821061644) (lf 3178765) (lf 3178765))) (node (node (lf 2214830097) (lf 819734302119346192) (lf 2214830097) (lf 2214830097)) (node (lf 1564859) (lf 1116988373153349678) (lf 1564859) (lf 1564859)) (node (lf 16040943791) (lf 860285396503117862) (lf 16040943791) (lf 16040943791)) (node (lf 3375425) (lf 747678907909849108) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90117) (lf 3522881) (lf 6789167512429386874900) (lf 90117)) (node (lf 6509830169) (lf 837748700628860944) (lf 6509830169) (lf 6509830169)) (node (lf 11806492703664705601592) (lf 819754095744565300) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 62129856946281) (lf 105014501015590) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1155085) (lf 3342697) (lf 945857082320945188) (lf 1155085)) (node (lf 11745452171) (lf 7084360455804573614104) (lf 11745452171) (lf 11745452171)) (node (lf 6510207053) (lf 102262098198586) (lf 6510207053) (lf 6510207053)) (node (lf 66528440295513) (lf 1044957722384859206) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10182836931263069331460) (lf 1134996726496591896) (lf 8560280133385698639910) (lf 10182836931263069331460)) (node (lf 33538661834789) (lf 783712102170083356) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510733439179) (lf 1135020364117442638) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664527069) (lf 765686706262540296) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12550643867) (lf 7516815395) (lf 9003002001051137835064) (lf 12550643867)) (node (lf 66524279119897) (lf 100060658843688) (lf 66524279119897) (lf 66524279119897)) (node (lf 7047274535) (lf 1004418175020449804) (lf 7047274535) (lf 7047274535)) (node (lf 3326221) (lf 891789696731217932) (lf 3326221) (lf 3326221)))) (node (node (node (lf 872488965) (lf 3260753) (lf 8560117993903508357140) (lf 872488965)) (node (lf 1368227) (lf 1134986279256686608) (lf 1368227) (lf 1368227)) (node (lf 12027736546106338197510) (lf 1116991671688069172) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16443662547) (lf 1098983323579875366) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301739535) (lf 3309941) (lf 1044946171204288548) (lf 5301739535)) (node (lf 11142328850567594852390) (lf 837753100017549336) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12470512453668972421186) (lf 981890277923455040) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 136905775456441) (lf 122609640079442) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5838675991) (lf 100066497314856) (lf 1098971775351881770) (lf 5838675991)) (node (lf 93091568025198314593337380) (lf 9150404801462079504412) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332555702301) (lf 138546787516512) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105535) (lf 8117315064743311228936) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736280084) (lf 7516979235) (lf 1044956066809086012) (lf 85837127663781805736280084)) (node (lf 1116998273120780468) (lf 1116998268757737512) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 66528037642341) (lf 860288693830090772) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440927) (lf 8117369110137863028748) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3277145) (lf 990873288056700948) (lf 13355835527)) (node (lf 88859811084653856798556166) (lf 1134986279256981520) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50033081294923) (lf 7896044233139708969014) (lf 50033081294923) (lf 50033081294923)) (node (lf 13724918087124272316468) (lf 1044957721042681906) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1140957193) (lf 3441023) (lf 8560054953404329705510) (lf 1140957193)) (node (lf 12886327440) (lf 1134990677303197720) (lf 12886327440) (lf 12886327440)) (node (lf 2007251) (lf 1116998268758130752) (lf 2007251) (lf 2007251)) (node (lf 8255332411) (lf 134153237332056) (lf 8255332411) (lf 8255332411))) (node (node (lf 31337759285257) (lf 98966985867316) (lf 9003001997752602951730) (lf 31337759285257)) (node (lf 93694038668630720082395158) (lf 85768350040092) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827035) (lf 105012487749640) (lf 1827035) (lf 1827035)) (node (lf 8658034801) (lf 828737104132898824) (lf 8658034801) (lf 8658034801))) (node (node (lf 990879889489035404) (lf 9150269686876188377104) (lf 9003056054142271029322) (lf 990879889489035404)) (node (lf 138001260109979) (lf 1135024762163740712) (lf 138001260109979) (lf 138001260109979)) (node (lf 7181262891) (lf 1062930883168428052) (lf 7181262891) (lf 7181262891)) (node (lf 3309867) (lf 909804096448970764) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1138699) (lf 3473761) (lf 1062940778772611108) (lf 1138699)) (node (lf 57727112241161) (lf 83567984312344) (lf 57727112241161) (lf 57727112241161)) (node (lf 5167996941) (lf 963870383332311094) (lf 5167996941) (lf 5167996941)) (node (lf 8121147447) (lf 120952655151164) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 963859940119330832) (lf 8560118003799113007142) (lf 12013707411)) (node (lf 133603213615283) (lf 1134990677303361560) (lf 133603213615283) (lf 133603213615283)) (node (lf 1108007568553951382) (lf 1117012562409111628) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926889558077) (lf 6124949611188743929864) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 6789122479188201341064) (lf 102265520914490) (lf 9002902921859335503928) (lf 6789122479188201341064)) (node (lf 1515577) (lf 1116978477548699676) (lf 1515577) (lf 1515577)) (node (lf 1990887) (lf 1062954524547579912) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 8560280116893024223240) (lf 3293443) (lf 3293443))) (node (node (lf 1269903) (lf 783705505100316688) (lf 1269903) (lf 1269903)) (node (lf 68723570810909) (lf 864786791067549742) (lf 68723570810909) (lf 68723570810909)) (node (lf 13429788193594314408012) (lf 12818513956) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3473719) (lf 81367887282196) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 90119) (lf 3227975) (lf 801722101559345172) (lf 90119)) (node (lf 10805813401) (lf 864770298393133072) (lf 10805813401) (lf 10805813401)) (node (lf 12953526433) (lf 837768493180338228) (lf 12953526433) (lf 12953526433)) (node (lf 7584194665) (lf 909832139229970470) (lf 7584194665) (lf 7584194665))) (node (node (lf 9887797105876965343236) (lf 3260781) (lf 1062950674377408548) (lf 9887797105876965343236)) (node (lf 102816082649227) (lf 810731502253277208) (lf 102816082649227) (lf 102816082649227)) (node (lf 6510206993) (lf 9150512904345811009594) (lf 6510206993) (lf 6510206993)) (node (lf 66528306077753) (lf 1099000917913403462) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 99516339626131) (lf 837759151358033948) (lf 9003056034351061729318) (lf 99516339626131)) (node (lf 64324987412517) (lf 7084360458003596869660) (lf 64324987412517) (lf 64324987412517)) (node (lf 8191345281055680184474) (lf 9298140915524447191126) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606910172) (lf 909801896485879816) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12550627467) (lf 981897979403911246) (lf 108857557303356) (lf 12550627467)) (node (lf 66524279021593) (lf 1116992771199516712) (lf 66524279021593) (lf 66524279021593)) (node (lf 16577798375) (lf 990868890211549196) (lf 16577798375) (lf 16577798375)) (node (lf 3195157) (lf 1044912086343516172) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 3195219) (lf 909808493555843092) (lf 2483134469)) (node (lf 55528894308389) (lf 9150512881256066826256) (lf 55528894308389) (lf 55528894308389)) (node (lf 13893165191) (lf 963869282746941492) (lf 13893165191) (lf 13893165191)) (node (lf 16846315731) (lf 93464864194602) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956875) (lf 3424633) (lf 129749620555812) (lf 9731956875)) (node (lf 11745452175) (lf 864774696439644184) (lf 11745452175) (lf 11745452175)) (node (lf 102158438020456222074355730) (lf 1135012667535753280) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 141303956185273) (lf 1044957723190165586) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10268893331) (lf 117658683621416) (lf 828760193877082162) (lf 10268893331)) (node (lf 134702591025331) (lf 837755299040804892) (lf 134702591025331) (lf 134702591025331)) (node (lf 12839366271999406604316) (lf 12818571352) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2056383) (lf 6789167505832317108232) (lf 2056383) (lf 2056383))) (node (node (lf 86322065875085) (lf 136350381572208) (lf 1099005860212703292) (lf 86322065875085)) (node (lf 1531963) (lf 119852807847976) (lf 1531963) (lf 1531963)) (node (lf 13282196226605860044900) (lf 891794096455729172) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195173) (lf 7453313345080875483148) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7305658333200028598407) (lf 3391835) (lf 8707854076080038838292) (lf 7305658333200028598407)) (node (lf 127005338427527) (lf 7084252369413516525592) (lf 127005338427527) (lf 127005338427527)) (node (lf 99740291233316286277107722) (lf 9297996782744185028662) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16712114419) (lf 1004411580903374904) (lf 16712114419) (lf 16712114419))) (node (node (lf 9731940489) (lf 102265520676922) (lf 801731997163995174) (lf 9731940489)) (node (lf 63225878454323) (lf 9150512885654113337368) (lf 63225878454323) (lf 63225878454323)) (node (lf 16443482261) (lf 981897974504865868) (lf 16443482261) (lf 16443482261)) (node (lf 16980599003) (lf 1062970465587028060) (lf 16980599003) (lf 16980599003))) (node (node (lf 84626873552489231146975240) (lf 1135006073083625524) (lf 909828284765143096) (lf 84626873552489231146975240)) (node (lf 101717107957927) (lf 7896134290838605381660) (lf 101717107957927) (lf 101717107957927)) (node (lf 106390194929471084095537184) (lf 909832137216704520) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8657969217) (lf 9002839845076273135624) (lf 8657969217) (lf 8657969217))) (node (node (lf 221207) (lf 702640711807500304) (lf 1044956066809086040) (lf 221207)) (node (lf 1126004372998078618) (lf 7516979240) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15906726059) (lf 1098959680724262932) (lf 15906726059) (lf 15906726059)) (node (lf 3457327) (lf 1044912086343942156) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2885902347) (lf 3162467) (lf 1044928579017981988) (lf 2885902347)) (node (lf 57728185999369) (lf 83569326489624) (lf 57728185999369) (lf 57728185999369)) (node (lf 7315628109) (lf 1135007169977778230) (lf 7315628109) (lf 7315628109)) (node (lf 16712130803) (lf 134153237332028) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013756563) (lf 1116982327450206224) (lf 909818389160493094) (lf 12013756563)) (node (lf 133602945163411) (lf 810733698323644444) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332287348761) (lf 138546787385420) (lf 53332287348761) (lf 53332287348761)) (node (lf 68727329235005) (lf 8117197971152999383048) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 828750302635278472) (lf 927847087293972544) (lf 8707773031077955321912) (lf 828750302635278472)) (node (lf 66524279136309) (lf 9298275991627431346204) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990819) (lf 666609717040283660) (lf 1990819) (lf 1990819)) (node (lf 3457287) (lf 666609713080860684) (lf 3457287) (lf 3457287))) (node (node (lf 1564823) (lf 6862999522521609830416) (lf 1564823) (lf 1564823)) (node (lf 11658900736126696718364) (lf 963865983540887598) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 16913375466) (lf 122610311200804) (lf 16913375466) (lf 16913375466)) (node (lf 3391803) (lf 81369766330388) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 8707664924895688933396) (lf 77978150488493595035746308)) (node (lf 12953329817) (lf 9150449830861283524624) (lf 12953329817) (lf 12953329817)) (node (lf 614467) (lf 864790090944610356) (lf 614467) (lf 614467)) (node (lf 1990771) (lf 105014501244966) (lf 1990771) (lf 1990771))) (node (node (lf 86321394720907) (lf 3441009) (lf 115454224334884) (lf 86321394720907)) (node (lf 1941675) (lf 7084369463003828371480) (lf 1941675) (lf 1941675)) (node (lf 7583932433) (lf 9298140900131284402234) (lf 7583932433) (lf 7583932433)) (node (lf 66527500640313) (lf 122609103208522) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537345173) (lf 963859940924637212) (lf 9002812842170206535722) (lf 10537345173)) (node (lf 64325524332597) (lf 810733701276532764) (lf 64325524332597) (lf 64325524332597)) (node (lf 1810525) (lf 1117010363386036310) (lf 1810525) (lf 1810525)) (node (lf 1007735) (lf 1044909887320260616) (lf 1007735) (lf 1007735))) (node (node (lf 1286173) (lf 981902377450422358) (lf 990902974870536252) (lf 1286173)) (node (lf 106115288719513) (lf 102261024309288) (lf 106115288719513) (lf 106115288719513)) (node (lf 16040911015) (lf 1098955282677751820) (lf 16040911015) (lf 16040911015)) (node (lf 3326229) (lf 747674507984289804) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4764803079) (lf 3342675) (lf 1044916484390223892) (lf 4764803079)) (node (lf 88255274414891845003001860) (lf 9150548910053085855760) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023109831) (lf 9298140896832749518900) (lf 127008023109831) (lf 127008023109831)) (node (lf 2007157) (lf 1004423674591936554) (lf 2007157) (lf 2007157))) (node (node (lf 11745222795) (lf 3187075) (lf 1098999263142838308) (lf 11745222795)) (node (lf 16040452239) (lf 9150449835259330035736) (lf 16040452239) (lf 16040452239)) (node (lf 16309248211) (lf 963875880890449984) (lf 16309248211) (lf 16309248211)) (node (lf 1121531563521933496) (lf 120959097602136) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12282159251) (lf 136350381572136) (lf 97862440943666) (lf 12282159251)) (node (lf 134152768102578) (lf 864776895462899740) (lf 134152768102578) (lf 134152768102578)) (node (lf 139103053766813) (lf 860268901815189512) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958111) (lf 801715504489578504) (lf 1958111) (lf 1958111))) (node (node (lf 121506840682645) (lf 6641512492847125954576) (lf 1098987168514900038) (lf 121506840682645)) (node (lf 67624059232299) (lf 138546787221544) (lf 67624059232299) (lf 67624059232299)) (node (lf 13282196226605860044840) (lf 1004418175557320724) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3326245) (lf 8560117989505461846028) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740061023700435124228) (lf 3178845) (lf 765703198936973348) (lf 9740061023700435124228)) (node (lf 1035923583015338118) (lf 702645111196188696) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314768011) (lf 9150449851752004452406) (lf 129207314768011) (lf 129207314768011)) (node (lf 16443662517) (lf 1004423675531460664) (lf 16443662517) (lf 16443662517))) (node (node (lf 1204243) (lf 734172510832263184) (lf 8707664934791293583398) (lf 1204243)) (node (lf 92487031319406406334308386) (lf 963853890657894424) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 48934106587207) (lf 1135020364117164108) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846250203) (lf 1062977068226936936) (lf 16846250203) (lf 16846250203))) (node (node (lf 84628054252200188107194376) (lf 100066497495094) (lf 1044936275599523896) (lf 84628054252200188107194376)) (node (lf 135802102669479) (lf 8043744272225569259548) (lf 135802102669479) (lf 135802102669479)) (node (lf 876647) (lf 105012487979016) (lf 876647) (lf 876647)) (node (lf 17249018049) (lf 74772696760328) (lf 17249018049) (lf 17249018049))) (node (node (lf 778263) (lf 702640714223419408) (lf 1099008059235991640) (lf 778263)) (node (lf 35738222026781) (lf 138546787516456) (lf 35738222026781) (lf 35738222026781)) (node (lf 16846250155) (lf 122607492284452) (lf 16846250155) (lf 16846250155)) (node (lf 3227955) (lf 8707854071681992327180) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11476770955) (lf 3309923) (lf 97862440861732) (lf 11476770955)) (node (lf 1400875) (lf 6862972505321892069400) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 864793388137316410) (lf 1695823) (lf 1695823)) (node (lf 16577880279) (lf 1004413780866187334) (lf 16577880279) (lf 16577880279))) (node (node (lf 1220629) (lf 810737553325326360) (lf 1044926379994873894) (lf 1220629)) (node (lf 8929043885775664726162) (lf 85767007567900) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1549291054346977304) (lf 963883576398102606) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 114852675792889672121417788) (lf 6567707497755597504520) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1946378251) (lf 105564055928896) (lf 8560235107285029503032) (lf 1946378251)) (node (lf 31339772715033) (lf 837768490630152232) (lf 31339772715033) (lf 31339772715033)) (node (lf 7047258149) (lf 1004393985764278284) (lf 7047258149) (lf 7047258149)) (node (lf 3260681) (lf 7748299120674179547148) (lf 3260681) (lf 3260681))) (node (node (lf 8191210140627507527822) (lf 810727104206766096) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 516151) (lf 963865984212058158) (lf 516151) (lf 516151)) (node (lf 7449927727) (lf 134155384815652) (lf 7449927727) (lf 7449927727)) (node (lf 3277117) (lf 6567788569145960087572) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1204363) (lf 3342667) (lf 7453313349478921994260) (lf 1204363)) (node (lf 303139) (lf 981863889644388368) (lf 303139) (lf 303139)) (node (lf 47834057990151) (lf 963869282075770932) (lf 47834057990151) (lf 47834057990151)) (node (lf 7718199347) (lf 1044940128051331110) (lf 7718199347) (lf 7718199347))) (node (node (lf 85771571798154) (lf 3539315) (lf 129749620326436) (lf 85771571798154)) (node (lf 1433647) (lf 9150404799263056248856) (lf 1433647) (lf 1433647)) (node (lf 1513271052682756112) (lf 1135009369001164858) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 113643749955258445145505848) (lf 1098989367538212938) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1237015) (lf 89620667564060) (lf 828755795830571050) (lf 1237015)) (node (lf 33538661720085) (lf 7084369465202851627036) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725718605901) (lf 1117012562409160794) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105595) (lf 6567788562548890320904) (lf 2105595) (lf 2105595))) (node (node (lf 51131384569877) (lf 1135024764781297750) (lf 120952453791804) (lf 51131384569877)) (node (lf 136902151184565) (lf 927847081589604392) (lf 136902151184565) (lf 136902151184565)) (node (lf 9076870068535266164902) (lf 860278798225293332) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375389) (lf 6789167508031340363788) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10134560903) (lf 3539287) (lf 9002902902068126203924) (lf 10134560903)) (node (lf 25841275035655) (lf 79172354179088) (lf 25841275035655) (lf 25841275035655)) (node (lf 15637995657) (lf 1116991671688364084) (lf 15637995657) (lf 15637995657)) (node (lf 68727329300533) (lf 1004411580500721714) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 13892968591) (lf 3416479) (lf 6567806593440074252326) (lf 13892968591)) (node (lf 1581231) (lf 981868287690899480) (lf 1581231) (lf 1581231)) (node (lf 1089990970954113170) (lf 9298140903429819285568) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 8389615731) (lf 127558314950744) (lf 8389615731) (lf 8389615731))) (node (node (lf 14429905047) (lf 95668451278894) (lf 9002902918560800620594) (lf 14429905047)) (node (lf 1499191) (lf 9298023790048298139676) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 860278797419986952) (lf 794719) (lf 794719)) (node (lf 8658067577) (lf 9002812823478508863496) (lf 8658067577) (lf 8658067577))) (node (node (lf 8117288054694580748428) (lf 684626313297985552) (lf 1044946171204403274) (lf 8117288054694580748428)) (node (lf 94905178124558541550665754) (lf 1117005965339246632) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925227) (lf 990873288258060308) (lf 1925227) (lf 1925227)) (node (lf 3457321) (lf 990868890009960460) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9731907719) (lf 3318163) (lf 909818389160312868) (lf 9731907719)) (node (lf 22542605918217) (lf 810731499300388888) (lf 22542605918217) (lf 22542605918217)) (node (lf 128657491845258) (lf 100063074943030) (lf 128657491845258) (lf 128657491845258)) (node (lf 16980549813) (lf 115455096930364) (lf 16980549813) (lf 16980549813))) (node (node (lf 5570256915) (lf 837759150552727568) (lf 7453313359374526644262) (lf 5570256915)) (node (lf 102816619602099) (lf 9150566928849641881624) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038939215151126) (lf 1117010363385823308) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 1099008059235991647) (lf 2072701) (lf 2072701))) (node (node (lf 88520954912905) (lf 1116992774085738550) (lf 891813887195267128) (lf 88520954912905)) (node (lf 9076653869361651925158) (lf 981870487116922908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942187) (lf 1004423672310235144) (lf 942187) (lf 942187)) (node (lf 3195139) (lf 1098953083654209544) (lf 3195139) (lf 3195139))) (node (node (lf 1319055) (lf 79169937801232) (lf 1319055) (lf 1319055)) (node (lf 68723570860061) (lf 6863008546213539004462) (lf 68723570860061) (lf 68723570860061)) (node (lf 68727060930667) (lf 14965768228) (lf 68727060930667) (lf 68727060930667)) (node (lf 3424565) (lf 9003074034455920082956) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11476885643) (lf 3211625) (lf 1098976173398310948) (lf 11476885643)) (node (lf 10994736881380318601250) (lf 783709905562746904) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 999912930287337614) (lf 9298023806540972556346) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577650871) (lf 122608834773062) (lf 16577650871) (lf 16577650871))) (node (node (lf 83417800140907063963435012) (lf 963859940656201752) (lf 909818390100131878) (lf 83417800140907063963435012)) (node (lf 33538930286643) (lf 1116978477548240924) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398278219) (lf 113257214640206) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067180253) (lf 8559955857719852957704) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3959644171) (lf 113260637044812) (lf 1062950674377670712) (lf 3959644171)) (node (lf 35737953542169) (lf 98962489376808) (lf 35737953542169) (lf 35737953542169)) (node (lf 1892455) (lf 1004411577950584844) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 9002677717688710758412) (lf 3195149) (lf 3195149))) (node (node (lf 4362346525) (lf 819734303461523472) (lf 4362346525) (lf 4362346525)) (node (lf 1564855) (lf 1135002771931267118) (lf 1564855) (lf 1564855)) (node (lf 16040911055) (lf 801731999512805414) (lf 16040911055) (lf 16040911055)) (node (lf 3408193) (lf 8117315071340380995604) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 765693304540315668) (lf 155653)) (node (lf 4362346513) (lf 837748701971038224) (lf 4362346513) (lf 4362346513)) (node (lf 96718788228421268288241696) (lf 9297978767246163886132) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584211053) (lf 122606687060006) (lf 7584211053) (lf 7584211053))) (node (node (lf 15944059559947) (lf 3178861) (lf 101160975794212) (lf 15944059559947)) (node (lf 15772016811) (lf 810731500911099928) (lf 15772016811) (lf 15772016811)) (node (lf 7583948877) (lf 1116994970222952506) (lf 7583948877) (lf 7583948877)) (node (lf 66528440295481) (lf 1062958370959122502) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 86321931657363) (lf 89620666974236) (lf 8707854085975643488294) (lf 86321931657363)) (node (lf 33538661834773) (lf 783712103512260636) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510733373595) (lf 981902372954128470) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445872513900345131228) (lf 801715503818375176) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698127515) (lf 10939662412) (lf 8707908139066776682552) (lf 14698127515)) (node (lf 35737953443865) (lf 927841584031383592) (lf 35737953443865) (lf 35737953443865)) (node (lf 6912794663) (lf 105012756414476) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 945832893064970252) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409359877) (lf 3293521) (lf 8707691946493453205524) (lf 1409359877)) (node (lf 1400995) (lf 7896134284241535614992) (lf 1400995) (lf 1400995)) (node (lf 12027736550504384708614) (lf 1135006070465986612) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443662515) (lf 1098969576328912934) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154239499) (lf 3342709) (lf 1044950569250865188) (lf 3154239499)) (node (lf 11142328850567594852366) (lf 837753101091291160) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470404365078690807826) (lf 105559559340096) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 141303956283625) (lf 990907373118521426) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3691175955) (lf 102265520603176) (lf 1044928579018358826) (lf 3691175955)) (node (lf 93091568025198314593337364) (lf 7084387479601361141788) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725987057693) (lf 1135043453861691488) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056439) (lf 8560036922513145774088) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736280076) (lf 10939662432) (lf 1062970465587003452) (lf 85837127663781805736280076)) (node (lf 1116994424628740248) (lf 1135012667535654952) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 62129454227497) (lf 1004403881905946644) (lf 62129454227497) (lf 62129454227497)) (node (lf 3490079) (lf 9002812825677532119052) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208417415) (lf 3293529) (lf 1044916484390453268) (lf 11208417415)) (node (lf 88859811120682653817520134) (lf 702645107438092312) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233317385855918146) (lf 837769592691966006) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13724936101522781798452) (lf 1098983324385181746) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10035172900632860393480) (lf 3473791) (lf 8707628905994274553894) (lf 10035172900632860393480)) (node (lf 1466419) (lf 7896134288639582126104) (lf 1466419) (lf 1466419)) (node (lf 1728661) (lf 1135012667536048192) (lf 1728661) (lf 1728661)) (node (lf 8255135803) (lf 134148203995224) (lf 8255135803) (lf 8255135803))) (node (node (lf 48929945329673) (lf 981883685752750132) (lf 9003056040948131495986) (lf 48929945329673)) (node (lf 93696104730989123407855654) (lf 85769423781916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827031) (lf 122604673794056) (lf 1827031) (lf 1827031)) (node (lf 8658034785) (lf 8117396129536604045320) (lf 8658034785) (lf 8658034785))) (node (node (lf 270363) (lf 6641530507245635469328) (lf 9003074068540780544074) (lf 270363)) (node (lf 138001260044443) (lf 119853210615848) (lf 138001260044443) (lf 138001260044443)) (node (lf 16040960235) (lf 1062972117538930708) (lf 16040960235) (lf 16040960235)) (node (lf 3326251) (lf 8117477196528920117260) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2885787659) (lf 3490145) (lf 1098969576328445988) (lf 2885787659)) (node (lf 31338833158153) (lf 927825091356852248) (lf 31338833158153) (lf 31338833158153)) (node (lf 59929625469003) (lf 981884780768084022) (lf 59929625469003) (lf 59929625469003)) (node (lf 7986896951) (lf 122610311200828) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161191059) (lf 981874338628845584) (lf 8707691956389057855526) (lf 14161191059)) (node (lf 133602810945683) (lf 1116976278525575192) (lf 133602810945683) (lf 133602810945683)) (node (lf 1108007568553853078) (lf 1135026961187029068) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926889492541) (lf 6789032397843495747592) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 720660063086346376) (lf 102265521045562) (lf 909828285704781880) (lf 720660063086346376)) (node (lf 35737953558581) (lf 1134992876326617116) (lf 35737953558581) (lf 35737953558581)) (node (lf 1892515) (lf 1062924286098661384) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 8707908112678497615880) (lf 3318163) (lf 3318163))) (node (node (lf 1564827) (lf 783705506442493968) (lf 1564827) (lf 1564827)) (node (lf 11658630518499585720348) (lf 864786792409727022) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 13429788191944845590604) (lf 6376063012) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3506487) (lf 891794094777729044) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 155655) (lf 3260743) (lf 7305712375291212873748) (lf 155655)) (node (lf 10805813393) (lf 7600923328666862616592) (lf 10805813393) (lf 10805813393)) (node (lf 17248559289) (lf 837768494254080052) (lf 17248559289) (lf 17248559289)) (node (lf 8657969261) (lf 1004413778718703654) (lf 8657969261) (lf 8657969261))) (node (node (lf 9887797112474236461066) (lf 3309933) (lf 1098979471933243428) (lf 9887797112474236461066)) (node (lf 129205167055019) (lf 810731503327019032) (lf 129205167055019) (lf 129205167055019)) (node (lf 7583948817) (lf 9298086856935755857978) (lf 7583948817) (lf 7583948817)) (node (lf 66528305946681) (lf 1004418179181199434) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10537312403) (lf 864780749122306076) (lf 9003074048749571244070) (lf 10537312403)) (node (lf 64324987412501) (lf 810733699934355484) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956933029675162) (lf 117655261151318) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1139548161054703836) (lf 945830694041714696) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14698111115) (lf 113260637192270) (lf 1044943972181000252) (lf 14698111115)) (node (lf 106115288719541) (lf 1135007169977434152) (lf 106115288719541) (lf 106115288719541)) (node (lf 15638257863) (lf 1004423672578670604) (lf 15638257863) (lf 15638257863)) (node (lf 3227925) (lf 1062926485121433612) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483200005) (lf 3227987) (lf 945837291111677972) (lf 2483200005)) (node (lf 10773132748219717271556) (lf 9298086833846011674640) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15503909063) (lf 963869283820683316) (lf 15503909063) (lf 15503909063)) (node (lf 16846315699) (lf 1004411579963850794) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956871) (lf 3449251) (lf 134148203937828) (lf 9731956871)) (node (lf 16040452267) (lf 7896071238244798824472) (lf 16040452267) (lf 16040452267)) (node (lf 14698602707) (lf 927847082797678656) (lf 14698602707) (lf 14698602707)) (node (lf 1153058410315284712) (lf 1062964968028889170) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10268893319) (lf 119857706909736) (lf 8117396152626348228658) (lf 10268893319)) (node (lf 134702322573461) (lf 837755300114546716) (lf 134702322573461) (lf 134702322573461)) (node (lf 12839492372788972978204) (lf 129755190755423) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 2023663) (lf 765686707470549000) (lf 2023663) (lf 2023663))) (node (node (lf 121506572230805) (lf 138549404860528) (lf 1099008059235991612) (lf 121506572230805)) (node (lf 33539064487979) (lf 6443073576) (lf 33539064487979) (lf 33539064487979)) (node (lf 108807751488355205487820840) (lf 1004411578487455764) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3227941) (lf 7748461250260765179916) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3440987) (lf 9003001981259928535060) (lf 1122313)) (node (lf 127005875298439) (lf 702645109854011416) (lf 127005875298439) (lf 127005875298439)) (node (lf 129207314800843) (lf 864791189114060854) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905641320629) (lf 1004418177973239864) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10805715085) (lf 10939367491) (lf 7453286337776762372134) (lf 10805715085)) (node (lf 32439284424723) (lf 9298086838244058185752) (lf 32439284424723) (lf 32439284424723)) (node (lf 2007189) (lf 113256140750924) (lf 2007189) (lf 2007189)) (node (lf 16980598971) (lf 1062972122370768988) (lf 16980598971) (lf 16980598971))) (node (node (lf 84628054252200188107210772) (lf 1135006070465912884) (lf 945857082320977976) (lf 84628054252200188107210772)) (node (lf 101717107957911) (lf 927827291588378652) (lf 101717107957911) (lf 101717107957911)) (node (lf 843877) (lf 1004413776705437704) (lf 843877) (lf 843877)) (node (lf 8657838145) (lf 891787497708158984) (lf 8657838145) (lf 8657838145))) (node (node (lf 221199) (lf 7600761199080276983824) (lf 1098999263142838360) (lf 221199)) (node (lf 1126004372998013082) (lf 136347495694376) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16040943819) (lf 1099000914557960212) (lf 16040943819) (lf 16040943819)) (node (lf 3506479) (lf 1062926485121859596) (lf 3506479) (lf 3506479)))) (node (node (node (lf 5033517067) (lf 3195235) (lf 828760191729549348) (lf 5033517067)) (node (lf 10920724715757726105608) (lf 83570400231448) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 6241755149) (lf 1116992771199991862) (lf 6241755149) (lf 6241755149)) (node (lf 16712130791) (lf 134148203995196) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 1134996725959720976) (lf 945847186716327974) (lf 14161240211)) (node (lf 133603213598867) (lf 819740897712603164) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526426882073) (lf 136347495825484) (lf 66526426882073) (lf 66526426882073)) (node (lf 68726792364093) (lf 8559919828922833928200) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 828750302635262088) (lf 981890282822516800) (lf 9002920936257845018680) (lf 828750302635262088)) (node (lf 35737953558569) (lf 837765192095219752) (lf 35737953558569) (lf 35737953558569)) (node (lf 133056612319394) (lf 1004384090159480844) (lf 133056612319394) (lf 133056612319394)) (node (lf 3178761) (lf 6789068428839538032652) (lf 3178761) (lf 3178761))) (node (node (lf 1826967) (lf 7084360451406527102992) (lf 1826967) (lf 1826967)) (node (lf 1564735) (lf 95663954690094) (lf 1564735) (lf 1564735)) (node (lf 1957999) (lf 127556167467044) (lf 1957999) (lf 1957999)) (node (lf 3440955) (lf 1044916484390027284) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138823) (lf 3195211) (lf 9002812830075578630164) (lf 1138823)) (node (lf 12953329809) (lf 9298023783451228373008) (lf 12953329809) (lf 12953329809)) (node (lf 680003) (lf 864790092018352180) (lf 680003) (lf 680003)) (node (lf 7852679251) (lf 122606687289382) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731940491) (lf 3457393) (lf 5906071588) (lf 9731940491)) (node (lf 15906201741) (lf 819738700165857304) (lf 15906201741) (lf 15906201741)) (node (lf 7584096273) (lf 102262098362426) (lf 7584096273) (lf 7584096273)) (node (lf 113643749955258445950943288) (lf 1004423676739420234) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12147957909) (lf 981874339434151964) (lf 828755793951522858) (lf 12147957909)) (node (lf 31339638464533) (lf 810733702350274588) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332555817037) (lf 1135024762163953750) (lf 53332555817037) (lf 53332555817037)) (node (lf 1007727) (lf 1062924286098178056) (lf 1007727) (lf 1007727))) (node (node (lf 33537051025421) (lf 117658683703382) (lf 1044946171204288572) (lf 33537051025421)) (node (lf 136902151184567) (lf 102262098051112) (lf 136902151184567) (lf 136902151184567)) (node (lf 16577781959) (lf 1099000914021089292) (lf 16577781959) (lf 16577781959)) (node (lf 3375385) (lf 747674509863337996) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4765048839) (lf 3359063) (lf 1062930883168141332) (lf 4765048839)) (node (lf 10773348927598900822020) (lf 981863890047156240) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1035945575865442438) (lf 98963563479092) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 68727597867123) (lf 1044957720505810986) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892706443) (lf 3219847) (lf 1062977062656868388) (lf 13892706443)) (node (lf 96218744414351) (lf 9298023787849274884120) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698569875) (lf 9150548936441364922432) (lf 14698569875) (lf 14698569875)) (node (lf 1153058410315186360) (lf 120952655151192) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14429642899) (lf 138549404860456) (lf 990889780730888242) (lf 14429642899)) (node (lf 1098979476296319124) (lf 864776896805077020) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16980353181) (lf 1004384089891045384) (lf 16980353181) (lf 16980353181)) (node (lf 1958079) (lf 7453286321284087955464) (lf 1958079) (lf 1958079))) (node (node (lf 121506840682637) (lf 6715299469142098378768) (lf 9003056051943247773766) (lf 121506840682637)) (node (lf 32439015923739) (lf 963883575726948392) (lf 32439015923739) (lf 32439015923739)) (node (lf 13282196226605860028456) (lf 105013293285396) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3162407) (lf 8707691942095406694412) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740061028098481635332) (lf 3195229) (lf 801731996492808228) (lf 9740061028098481635332)) (node (lf 1035927981061849222) (lf 702645112269930520) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128657491869899) (lf 9298023804341949300790) (lf 128657491869899) (lf 128657491869899)) (node (lf 16980582645) (lf 1044940129259290680) (lf 16980582645) (lf 16980582645))) (node (node (lf 3422724115) (lf 89619861667856) (lf 9002812839971183280166) (lf 3422724115)) (node (lf 92487031301390908245950482) (lf 9150548914451132366872) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426915254355) (lf 981902372551442508) (lf 65426915254355) (lf 65426915254355)) (node (lf 16846250171) (lf 1062977070374420584) (lf 16846250171) (lf 16846250171))) (node (node (lf 84122774184073) (lf 981884785264377910) (lf 1062950674377441336) (lf 84122774184073)) (node (lf 100617327796375) (lf 963856088607408156) (lf 100617327796375) (lf 100617327796375)) (node (lf 942183) (lf 74773166751752) (lf 942183) (lf 942183)) (node (lf 141304157634752) (lf 990866690986704904) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 86441664369572614215221262) (lf 9150287701274697891856) (lf 9003056064037875679324) (lf 86441664369572614215221262)) (node (lf 68723839311931) (lf 1135043453861691432) (lf 68723839311931) (lf 68723839311931)) (node (lf 15772246187) (lf 105015708942372) (lf 15772246187) (lf 15772246187)) (node (lf 3277107) (lf 9003001976861882023948) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13624254603) (lf 3342691) (lf 990889780730806308) (lf 13624254603)) (node (lf 32438747488267) (lf 783709903146827800) (lf 32438747488267) (lf 32438747488267)) (node (lf 5302214727) (lf 864793389479493690) (lf 5302214727) (lf 5302214727)) (node (lf 16577880247) (lf 945864779774967878) (lf 16577880247) (lf 16577880247))) (node (node (lf 29138736029715) (lf 819744752580083736) (lf 1062940778772791334) (lf 29138736029715)) (node (lf 8929061900174174208146) (lf 981870486713860124) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1549304248486510616) (lf 963883577471844430) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 114852675792886373586534460) (lf 6789068426640514777096) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3959660571) (lf 1116998271643877440) (lf 8707809059874974351416) (lf 3959660571)) (node (lf 66524279136297) (lf 864790088797028392) (lf 66524279136297) (lf 66524279136297)) (node (lf 7852630117) (lf 801717705861644300) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 666609716570521612) (lf 3293449) (lf 3293449))) (node (node (lf 1318945) (lf 810727105280507920) (lf 1318945) (lf 1318945)) (node (lf 516143) (lf 9150548926545760272430) (lf 516143) (lf 516143)) (node (lf 7449731119) (lf 860280998456541222) (lf 7449731119) (lf 7449731119)) (node (lf 3326269) (lf 6789149498030877360148) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 1335435) (lf 3178833) (lf 7748461254658811691028) (lf 1335435)) (node (lf 319523) (lf 79171280273424) (lf 319523) (lf 319523)) (node (lf 56630687883271) (lf 981883680853688372) (lf 56630687883271) (lf 56630687883271)) (node (lf 111830139851395719213236274) (lf 1044926379995160614) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1171471) (lf 3178869) (lf 134148203708452) (lf 1171471)) (node (lf 25841409253391) (lf 9297978751853001097240) (lf 25841409253391) (lf 25841409253391)) (node (lf 1513271053890715664) (lf 9298276008120105762874) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 113643749955257345633878072) (lf 1099000918181838922) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1677910035) (lf 1116982328255512604) (lf 8117396148228301717546) (lf 1677910035)) (node (lf 64325524299813) (lf 819740899189112860) (lf 64325524299813) (lf 64325524299813)) (node (lf 51133398229021) (lf 1135026961187078234) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105591) (lf 6789149491433807593480) (lf 2105591) (lf 2105591))) (node (node (lf 51131384569869) (lf 119857706958938) (lf 127550328864828) (lf 51131384569869)) (node (lf 136901614280857) (lf 963875879145439272) (lf 136901614280857) (lf 136901614280857)) (node (lf 1908841) (lf 1004393986301149204) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 765688906493804556) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208302727) (lf 3178841) (lf 8560199058696801173524) (lf 11208302727)) (node (lf 56628003282983) (lf 1116971880478933008) (lf 56628003282983) (lf 56628003282983)) (node (lf 1908873) (lf 1135006070466281524) (lf 1908873) (lf 1908873)) (node (lf 13724936103172250681444) (lf 1004418177570586674) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 7600842263877932630150) (lf 3506557) (lf 6789167522324991524902) (lf 7600842263877932630150)) (node (lf 1433745) (lf 83569326784536) (lf 1433745) (lf 1433745)) (node (lf 1810643) (lf 105560633245760) (lf 1810643) (lf 1810643)) (node (lf 8389615723) (lf 129755190755416) (lf 8389615723) (lf 8389615723))) (node (node (lf 7896026202252887867526) (lf 819754099167117364) (lf 9002920932959310135346) (lf 7896026202252887867526)) (node (lf 31339772796967) (lf 927827290380402716) (lf 31339772796967) (lf 31339772796967)) (node (lf 778331) (lf 1004393985495842824) (lf 778331) (lf 778331)) (node (lf 8658067569) (lf 828737102253850632) (lf 8658067569) (lf 8658067569))) (node (node (lf 990879889489084564) (lf 7895891089861657165840) (lf 1062960569982320714) (lf 990879889489084564)) (node (lf 94905178124558541550600218) (lf 117654187327528) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315742795) (lf 1004423673115541524) (lf 7315742795) (lf 7315742795)) (node (lf 3162411) (lf 1044912086343712780) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10268778631) (lf 3375457) (lf 91265370996772) (lf 10268778631)) (node (lf 57727112241189) (lf 819738698689347608) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053962173398212746) (lf 1116992771199696950) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1135043461982863540) (lf 12818513980) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 5570453523) (lf 864780748316999696) (lf 7748461264554416341030) (lf 5570453523)) (node (lf 100617462112403) (lf 9298140881439586730008) (lf 100617462112403) (lf 100617462112403)) (node (lf 103367511432038939215052822) (lf 1135024762163740748) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727732084797) (lf 1099008066416705644) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 101715631349909) (lf 1135007172595253302) (lf 8117459206319666413624) (lf 101715631349909)) (node (lf 9076653869361651925142) (lf 9150566931048665137180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942115) (lf 1044940126038065160) (lf 942115) (lf 942115)) (node (lf 3219847) (lf 8560199052099731406856) (lf 3219847) (lf 3219847))) (node (node (lf 1564833) (lf 927820693310341136) (lf 1564833) (lf 1564833)) (node (lf 35738221977629) (lf 7084387489496965791790) (lf 35738221977629) (lf 35738221977629)) (node (lf 68727060930637) (lf 122608834625572) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359031) (lf 747678904554389524) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13624369291) (lf 3228009) (lf 101159096746020) (lf 13624369291)) (node (lf 10994736874783047434250) (lf 9150368770466037219352) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1071978770998050958) (lf 927843783054819386) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9150697582724241866934) (lf 990900776048754758) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182728842672787832836) (lf 89620398997528) (lf 8707773021182350671910) (lf 10182728842672787832836)) (node (lf 31339638579237) (lf 1134992876326158364) (lf 31339638579237) (lf 31339638579237)) (node (lf 67626206978131) (lf 1117005965339394126) (lf 67626206978131) (lf 67626206978131)) (node (lf 141304224719085) (lf 8707529810309797806088) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6107389979) (lf 117658683621452) (lf 1098979471933505592) (lf 6107389979)) (node (lf 66524816023605) (lf 98963563118632) (lf 66524816023605) (lf 66524816023605)) (node (lf 7449944167) (lf 909804096918732812) (lf 7449944167) (lf 7449944167)) (node (lf 3244301) (lf 747674506507878412) (lf 3244301) (lf 3244301))) (node (node (lf 6509830173) (lf 819734304535265296) (lf 6509830173) (lf 6509830173)) (node (lf 1564847) (lf 6863008549512073887796) (lf 1564847) (lf 1564847)) (node (lf 16040911023) (lf 1004400584578973734) (lf 16040911023) (lf 16040911023)) (node (lf 3440961) (lf 8560036929110215540756) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 9002776801278559600660) (lf 286725)) (node (lf 6509830161) (lf 837748703044780048) (lf 6509830161) (lf 6509830161)) (node (lf 11806492703664705601568) (lf 7084387492795500675124) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584211049) (lf 891817740720455718) (lf 7584211049) (lf 7584211049))) (node (node (lf 42333143965709) (lf 3195245) (lf 990893079265738788) (lf 42333143965709)) (node (lf 12550758539) (lf 7600869289869380583448) (lf 12550758539) (lf 12550758539)) (node (lf 5302231057) (lf 1135009369000869946) (lf 5302231057) (lf 5302231057)) (node (lf 70926621122665) (lf 1062972120894373958) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 99516071190675) (lf 810737553593761820) (lf 9003001991155533185062) (lf 99516071190675)) (node (lf 64325524299827) (lf 6715425576528734748700) (lf 64325524299827) (lf 64325524299827)) (node (lf 120410684874907) (lf 981902374027870294) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606975724) (lf 828737101985251336) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12550627475) (lf 136350381572172) (lf 9003056044246666379320) (lf 12550627475)) (node (lf 66524816023593) (lf 100062001020968) (lf 66524816023593) (lf 66524816023593)) (node (lf 108203214782563847118569510) (lf 76972190007308) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3490065) (lf 76971719819276) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483101701) (lf 3342673) (lf 9002839851673342902292) (lf 2483101701)) (node (lf 1466531) (lf 927820694518611984) (lf 1466531) (lf 1466531)) (node (lf 14430101703) (lf 927840485727911988) (lf 14430101703) (lf 14430101703)) (node (lf 16577880275) (lf 1099000915765919782) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154239495) (lf 3252619) (lf 1098993765584617508) (lf 3154239495)) (node (lf 11142328850567594819598) (lf 9150422813661565763608) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512451469747699730) (lf 105560633081920) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 141303956283577) (lf 1004423677276291154) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3691175943) (lf 105564055535656) (lf 828760191998033970) (lf 3691175943)) (node (lf 93091568025198314593222676) (lf 837755297698627612) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 68725718491165) (lf 122606687084582) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056431) (lf 8707610875103090622472) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663780156267462668) (lf 136350381572192) (lf 1098999263142838332) (lf 85837127663780156267462668)) (node (lf 1116998273120780440) (lf 113254932774952) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 66527500738601) (lf 105013293056020) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522847) (lf 828739301277106188) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355901063) (lf 3342681) (lf 1062930883168370708) (lf 13355901063)) (node (lf 100617059360903) (lf 6641530511643681980440) (lf 100617059360903) (lf 100617059360903)) (node (lf 99739700883462732043010058) (lf 837769593765707830) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13724936103172250566708) (lf 1098976173398679602) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 9731956877) (lf 3506559) (lf 9002776811174164250662) (lf 9731956877)) (node (lf 32439284441139) (lf 927825092565123096) (lf 32439284441139) (lf 32439284441139)) (node (lf 2007261) (lf 9298276011418640646208) (lf 2007261) (lf 2007261)) (node (lf 16980599027) (lf 134155384815704) (lf 16980599027) (lf 16980599027))) (node (node (lf 48932092846101) (lf 98966986031156) (lf 9003074055346641010738) (lf 48932092846101)) (node (lf 93696104730989123407855638) (lf 1116978477548535836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827023) (lf 891817738707189768) (lf 1827023) (lf 1827023)) (node (lf 8658034753) (lf 8560117987306438590472) (lf 8658034753) (lf 8658034753))) (node (node (lf 270359) (lf 6862891436130552741904) (lf 9003056058540317540434) (lf 270359)) (node (lf 855786745484361882) (lf 119854284357672) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16846266603) (lf 1098959680724000788) (lf 16846266603) (lf 16846266603)) (node (lf 3359023) (lf 8560235083095773691916) (lf 3359023) (lf 3359023)))) (node (node (node (lf 5033271307) (lf 3514795) (lf 828755793682972708) (lf 5033271307)) (node (lf 57728185999397) (lf 963853888912687128) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132458688525) (lf 100063075106870) (lf 51132458688525) (lf 51132458688525)) (node (lf 7986798647) (lf 127556167467068) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 89619862126608) (lf 9002839861568947552294) (lf 12013723795)) (node (lf 102816619585683) (lf 1134990677303492632) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798001593970114710) (lf 7516979276) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366109) (lf 630578718649188360) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 828750302635278484) (lf 1135009371618508858) (lf 8117477220718175928376) (lf 828750302635278484)) (node (lf 31339772813353) (lf 1116978477548830748) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990891) (lf 1098953083654496264) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 9003056017858387312648) (lf 3326211) (lf 3326211))) (node (node (lf 1826971) (lf 783705507516235792) (lf 1826971) (lf 1826971)) (node (lf 11658900736126696767540) (lf 864786793483468846) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 13429788193594314358860) (lf 14965997604) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3522871) (lf 909808493555646484) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 155659) (lf 3293511) (lf 801722103438393364) (lf 155659)) (node (lf 12953329821) (lf 864770299735310352) (lf 12953329821) (lf 12953329821)) (node (lf 1153027620231119008) (lf 9297996781644673400884) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8657969257) (lf 945860936248999974) (lf 8657969257) (lf 8657969257))) (node (node (lf 9887797112474035109892) (lf 3342701) (lf 108856349261860) (lf 9887797112474035109892)) (node (lf 8633913991695749628042) (lf 9297969744653746339864) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7584096333) (lf 963872581281824826) (lf 7584096333) (lf 7584096333)) (node (lf 70926621024345) (lf 111063492919370) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 12147925139) (lf 864776894858919964) (lf 6789203553321033809962) (lf 12147925139)) (node (lf 33538930286629) (lf 7896017197248293535772) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956933029609626) (lf 1117010363385905238) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609204256988) (lf 74772696563720) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 14698373275) (lf 113260637323342) (lf 1098987168514752572) (lf 14698373275)) (node (lf 101717107974297) (lf 864793387331960872) (lf 101717107974297) (lf 101717107974297)) (node (lf 15638257831) (lf 1044957718492545036) (lf 15638257831) (lf 15638257831)) (node (lf 3277077) (lf 1098955282677268492) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1105927) (lf 3277139) (lf 81369766526996) (lf 1105927)) (node (lf 10773348927599102173218) (lf 963849491537641488) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 14430036103) (lf 9298122882434240004148) (lf 14430036103) (lf 14430036103)) (node (lf 16309182643) (lf 105014769680426) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745239183) (lf 3506553) (lf 1044956066809085988) (lf 11745239183)) (node (lf 11745419407) (lf 864774697781821464) (lf 11745419407) (lf 11745419407)) (node (lf 16309215443) (lf 927847083871420480) (lf 16309215443) (lf 16309215443)) (node (lf 9445854497302812360888) (lf 1098993765584724050) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12282175639) (lf 10939531304) (lf 8560118010396182773810) (lf 12282175639)) (node (lf 134702591025301) (lf 9150422815860589019164) (lf 134702591025301) (lf 134702591025301)) (node (lf 16980353243) (lf 860264503768612872) (lf 16980353243) (lf 16980353243)) (node (lf 2023647) (lf 8560054936911655288840) (lf 2023647) (lf 2023647))) (node (node (lf 121506572230797) (lf 1135043456478969976) (lf 8560199086184591867974) (lf 121506572230797)) (node (lf 67624059232307) (lf 7516815400) (lf 67624059232307) (lf 67624059232307)) (node (lf 13282160193960349040680) (lf 1004413777510744084) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3260709) (lf 828739303156154380) (lf 3260709) (lf 3260709)))) (node (node (node (lf 22541666230281) (lf 3490139) (lf 9003056024455457079316) (lf 22541666230281)) (node (lf 819750800901554310) (lf 7895909108658213191704) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410416439435) (lf 864791190456238134) (lf 120410416439435) (lf 120410416439435)) (node (lf 16980549875) (lf 105015709204536) (lf 16980549875) (lf 16980549875))) (node (node (lf 10805715081) (lf 10939531331) (lf 8117369124431514189862) (lf 10805715081)) (node (lf 63225878470707) (lf 8043744270026546003992) (lf 63225878470707) (lf 63225878470707)) (node (lf 134155184259220) (lf 113257214492748) (lf 134155184259220) (lf 134155184259220)) (node (lf 16846315739) (lf 1098999263142862940) (lf 16846315739) (lf 16846315739))) (node (node (lf 84628054252196339615170568) (lf 837769597188259894) (lf 101160975827000) (lf 84628054252196339615170568)) (node (lf 135802102669491) (lf 927827292662120476) (lf 135802102669491) (lf 135802102669491)) (node (lf 876645) (lf 945830694914506760) (lf 876645) (lf 876645)) (node (lf 17249050873) (lf 909801896486076424) (lf 17249050873) (lf 17249050873))) (node (node (lf 778267) (lf 8043483056850111528976) (lf 1062977062656868440) (lf 778267)) (node (lf 9224227823600260169882) (lf 138546787385384) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040943787) (lf 105014500835364) (lf 16040943787) (lf 16040943787)) (node (lf 3522863) (lf 1098955282677694476) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9597722763) (lf 3228003) (lf 97860561813540) (lf 9597722763)) (node (lf 10920940896786378440740) (lf 1116976278524985368) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 7315496973) (lf 1135007169977909302) (lf 7315496973) (lf 7315496973)) (node (lf 16712130775) (lf 134155384815676) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161436819) (lf 734172511369134104) (lf 91265371176998) (lf 14161436819)) (node (lf 6863008549520194945170) (lf 837755296490520604) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526963769369) (lf 138546787516492) (lf 66526963769369) (lf 66526963769369)) (node (lf 114852675792889672658419772) (lf 666607514057605128) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1269787) (lf 105564055797824) (lf 945857082723811384) (lf 1269787)) (node (lf 35737953558553) (lf 864786790262095912) (lf 35737953558553) (lf 35737953558553)) (node (lf 7315726437) (lf 122604942032908) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 666609714691473420) (lf 3211529) (lf 3211529))) (node (node (lf 1564815) (lf 810727102864588816) (lf 1564815) (lf 1564815)) (node (lf 532543) (lf 95665028431918) (lf 532543) (lf 532543)) (node (lf 7584211023) (lf 129749620613156) (lf 7584211023) (lf 7584211023)) (node (lf 3506491) (lf 1062930883167944724) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 828743699323617300) (lf 1204359)) (node (lf 864779649611399312) (lf 927820693310636048) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1630279) (lf 9298023803242437673012) (lf 1630279) (lf 1630279)) (node (lf 7852679219) (lf 990896932522786854) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537246859) (lf 3482023) (lf 120952453562404) (lf 10537246859)) (node (lf 1941645) (lf 819738701508034584) (lf 1941645) (lf 1941645)) (node (lf 1513271053890732108) (lf 1116994970223116346) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 113643749955258445950812216) (lf 1044957722653294666) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12147990677) (lf 89620667432988) (lf 7305739408983605051434) (lf 12147990677)) (node (lf 64325255864357) (lf 9297969746852769595420) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725987057755) (lf 9298276023513268551766) (lf 68725987057755) (lf 68725987057755)) (node (lf 974959) (lf 1098953083654012936) (lf 974959) (lf 974959))) (node (node (lf 33537050976269) (lf 117658683834454) (lf 115454627168316) (lf 33537050976269)) (node (lf 136901614297241) (lf 1135009369000722472) (lf 136901614297241) (lf 136901614297241)) (node (lf 16577781927) (lf 105013292859412) (lf 16577781927) (lf 16577781927)) (node (lf 3424537) (lf 8560036924712169029644) (lf 3424537) (lf 3424537)))) (node (node (node (lf 79187223900077411688054791) (lf 3424599) (lf 1098959680723976212) (lf 79187223900077411688054791)) (node (lf 1368103) (lf 981863891120898064) (lf 1368103) (lf 1368103)) (node (lf 1908935) (lf 1116991671688233012) (lf 1908935) (lf 1908935)) (node (lf 66528306159669) (lf 1099000916034355242) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 11745222791) (lf 3375485) (lf 1099005860212703268) (lf 11745222791)) (node (lf 131403384971431) (lf 927825091357147160) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309182611) (lf 981890278326222912) (lf 16309182611) (lf 16309182611)) (node (lf 1153058410180968632) (lf 122610311200856) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12282159239) (lf 95668450983982) (lf 1044932977064640562) (lf 12282159239)) (node (lf 134152566751380) (lf 864776897878818844) (lf 134152566751380) (lf 134152566751380)) (node (lf 138553297944732) (lf 105012487553032) (lf 138553297944732) (lf 138553297944732)) (node (lf 9445859000902036996286) (lf 8560090965708674318344) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506572181645) (lf 6862873421732043227152) (lf 9003074066341757288518) (lf 121506572181645)) (node (lf 67623924949035) (lf 113256140750888) (lf 67623924949035) (lf 67623924949035)) (node (lf 16712016103) (lf 81370236518420) (lf 16712016103) (lf 16712016103)) (node (lf 3309863) (lf 9002839847275296391180) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740061028098951421956) (lf 3244381) (lf 828753594659684388) (lf 9740061028098951421956)) (node (lf 8486322024707295297670) (lf 9150287705672744402968) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119860593516682) (lf 963870381587398710) (lf 119860593516682) (lf 119860593516682)) (node (lf 139104933028021) (lf 1044936275599810616) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5570207763) (lf 810737552788455440) (lf 828753594928267302) (lf 5570207763)) (node (lf 92487031319405306755432466) (lf 9298122867041077215256) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 65426915254343) (lf 117654187327564) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846119099) (lf 1099005860212703327) (lf 16846119099) (lf 16846119099))) (node (node (lf 101715094462613) (lf 100066497658934) (lf 1098979471933276216) (lf 101715094462613)) (node (lf 135801968418983) (lf 963856089681149980) (lf 135801968418983) (lf 135801968418983)) (node (lf 843843) (lf 122604674023432) (lf 843843) (lf 843843)) (node (lf 3162371) (lf 1044909887320457224) (lf 3162371) (lf 3162371))) (node (node (lf 1319067) (lf 9297861653864642740240) (lf 9003074085033454960744) (lf 1319067)) (node (lf 33539064504349) (lf 6862999539014284247086) (lf 33539064504349) (lf 33539064504349)) (node (lf 9224444023324234301610) (lf 122607894986788) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309875) (lf 8707908114877520871436) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11476787339) (lf 3539303) (lf 1044932977064558628) (lf 11476787339)) (node (lf 58827831894059) (lf 7895990173451506008088) (lf 58827831894059) (lf 58827831894059)) (node (lf 131405532717255) (lf 864793390553235514) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577781975) (lf 1004418178912763974) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004497941) (lf 864780748853870616) (lf 1098969576328626214) (lf 29139004497941)) (node (lf 8929061901273685835922) (lf 85768349745180) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12691900407449987498008) (lf 9150548944137946316878) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 139105067245805) (lf 666607515668217864) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6107144219) (lf 1135012670153392192) (lf 990893079266000952) (lf 6107144219)) (node (lf 66524279136281) (lf 98961147199528) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315693605) (lf 860288693293219852) (lf 7315693605) (lf 7315693605)) (node (lf 3326217) (lf 8559955859918876213260) (lf 3326217) (lf 3326217))) (node (node (lf 2214830105) (lf 9297969740255699828752) (lf 2214830105) (lf 2214830105)) (node (lf 1581247) (lf 95665028595758) (lf 1581247) (lf 1581247)) (node (lf 16040943823) (lf 1004396186532397094) (lf 16040943823) (lf 16040943823)) (node (lf 3350935) (lf 747678906030800916) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335443) (lf 3211601) (lf 828743701202665492) (lf 1335443)) (node (lf 352291) (lf 79172354015248) (lf 352291) (lf 352291)) (node (lf 12027736550504854511682) (lf 98962489573428) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577896691) (lf 1062954526560845862) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140973575) (lf 3195253) (lf 1098987168514752548) (lf 1140973575)) (node (lf 61026049810471) (lf 7084387477402337886232) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728595) (lf 927847081589702720) (lf 1728595) (lf 1728595)) (node (lf 136905775554793) (lf 115461539430482) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1677910023) (lf 1134996726765027356) (lf 8560118005998136262698) (lf 1677910023)) (node (lf 64325524299797) (lf 819740900531290140) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725718605853) (lf 9298276025712291807322) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 747672308961034248) (lf 2105583) (lf 2105583))) (node (node (lf 85835946946058649289785356) (lf 119857707090010) (lf 129749620555836) (lf 85835946946058649289785356)) (node (lf 136902151184537) (lf 105559559241768) (lf 136902151184537) (lf 136902151184537)) (node (lf 62129454243881) (lf 1004396185324437524) (lf 62129454243881) (lf 62129454243881)) (node (lf 3490077) (lf 6789203536828359393292) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355786375) (lf 3211609) (lf 9002920916466635718676) (lf 13355786375)) (node (lf 30239724199943) (lf 1134986279256850448) (lf 30239724199943) (lf 30239724199943)) (node (lf 15570878600) (lf 7084387493895012302902) (lf 15570878600) (lf 15570878600)) (node (lf 112434676557187077582389300) (lf 105015306551346) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1187857) (lf 3359103) (lf 765703200144965670) (lf 1187857)) (node (lf 12953444497) (lf 83570400526360) (lf 12953444497) (lf 12953444497)) (node (lf 16443482323) (lf 1116998268757999680) (lf 16443482323) (lf 16443482323)) (node (lf 8389615707) (lf 129749620613208) (lf 8389615707) (lf 8389615707))) (node (node (lf 1253401) (lf 837768497676632116) (lf 9002956961756329164850) (lf 1253401)) (node (lf 65424633258023) (lf 963856087936237596) (lf 65424633258023) (lf 65424633258023)) (node (lf 778327) (lf 860288693024784392) (lf 778327) (lf 778327)) (node (lf 8658067553) (lf 7453313342881852227592) (lf 8658067553) (lf 8658067553))) (node (node (lf 990879889489084556) (lf 684626314640162832) (lf 8560280153176907939914) (lf 990879889489084556)) (node (lf 102816351084699) (lf 117655261069352) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315742763) (lf 1044916484390510612) (lf 7315742763) (lf 7315742763)) (node (lf 3244331) (lf 1062926485121630220) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10268844169) (lf 3408225) (lf 990883183660941348) (lf 10268844169)) (node (lf 31338833174537) (lf 837753097467265048) (lf 31338833174537) (lf 31338833174537)) (node (lf 6241755211) (lf 927841585239539766) (lf 6241755211) (lf 6241755211)) (node (lf 2023543) (lf 6376063036) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 89619861962768) (lf 828753596807315494) (lf 10134659219)) (node (lf 133602945179827) (lf 83570400690200) (lf 133602945179827) (lf 133602945179827)) (node (lf 1108007568553951430) (lf 119853210615884) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727732019293) (lf 5460866824533992112136) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 101715094446217) (lf 864793393975787578) (lf 8560181064089500958776) (lf 101715094446217)) (node (lf 9076653869361651826838) (lf 9298140883638609985564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106994141370981130044981282) (lf 1044909887320743944) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227907) (lf 1044909887320686600) (lf 3227907) (lf 3227907))) (node (node (lf 1826977) (lf 79171279978512) (lf 1826977) (lf 1826977)) (node (lf 68723839311925) (lf 837765193303277614) (lf 68723839311925) (lf 68723839311925)) (node (lf 13429788193594314408036) (lf 115455096930340) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3408183) (lf 801722100888141844) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13624500363) (lf 3260777) (lf 891813885987192868) (lf 13624500363)) (node (lf 10994736881380117200906) (lf 6715425574329711493144) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1071978770998018190) (lf 963872580610654266) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2039929) (lf 1004423676470984774) (lf 2039929) (lf 2039929))) (node (node (lf 10182836929063844724740) (lf 89620399128600) (lf 1044926379995103270) (lf 10182836929063844724740)) (node (lf 31339638579221) (lf 6862972507520915324956) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608357357961242) (lf 1135020364117311566) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719069) (lf 9002677715489687502856) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537361555) (lf 119857706909772) (lf 8560280143281303289912) (lf 10537361555)) (node (lf 31339638497305) (lf 1135006070465789992) (lf 31339638497305) (lf 31339638497305)) (node (lf 7986815079) (lf 1004413776973873164) (lf 7986815079) (lf 7986815079)) (node (lf 3260685) (lf 828739301008506892) (lf 3260685) (lf 3260685))) (node (node (lf 2214797329) (lf 9150404794865009737744) (lf 2214797329) (lf 2214797329)) (node (lf 1581121) (lf 7084369478396991160372) (lf 1581121) (lf 1581121)) (node (lf 16040714415) (lf 860288695038050342) (lf 16040714415) (lf 16040714415)) (node (lf 3473729) (lf 8707610881700160389140) (lf 3473729) (lf 3473729)))))))
set_option maxRecDepth 524288 in
private def p38271 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22b43cb533b82260592129c59904a54ce62dc93378ac6197241cc86710711f8645687e0a66b0a041e35333830606e2998c79111454cbe0c685e6a65b01242cc84348d8f089c36686c705ed4cae05b80b300414ca61fd8671025e0d72993c53b0e9a152a951c48f254547ae0c591eaa64b07ec1e9817503454c8e0c680ab03e54c461049310a6431b341e4531f9ff243bc0cb8f94a63b0fec0978358a6372184455c8ad11554c5e98b931b14c20dc452e531b87120ddc5c0531787160dd41c38a929df33d5c77681971df53bae98b8eeb0336067476f4eeb9df2065c77553198b1e16e298bcef71dce06647aa53098e3a1c943824c5398a64c2298ac181012e06e2989c5450cee10b427253118a761d342a59281080d4c3e2ea856c87970fe41e5530d83ae07840b1530b807a01823e2c7f70f89314e629838506de2e2a629cba306e6314a984ca9b14de0db45595307a5fe4c02982c01700c10a2e17b802105164c0e0c583cca60300f412a52ff8b2e164c39b52fd85020f2216ac22105a94bee1058162a5f31b341e54c8599522d1c1e98c84881f1d4420752f78b0200cc97ac5b100aa4bce440877590b61dd2978c74f25324aec2b685c50e0d4bbe111858f04a14bb61fb8213081d4bae05082a6879b0fe41e652e987f21b341e652e7830606fa972d2db25c14b8e2fe85f90ad913d626984f4a5c3087c032827ea5bf4b7c0a481451ed94b7e7d781431ee94b762df821f00ca4b0413f92db8f7a1de296cc7250e361ad296bcce119de145c67348198826170c40c92d2a5ab075c0f08164a5a7087c036827ea5a3075c0f0816aa59f035c0168321247248c407f479190b61e42966c227025a039c12a856305e51e4e3fb8792a59715842b186d8a3fb16648fe52c98b1e4a62963c7510e154b163a084048e1f026404b870f00820082961c02724994b06032925aa4af15d492b52bf8f7a1ea295ec61701aa03fc16a87d10f114aee94c874f0e6d4ae62a3854508694ade35186ab0e6d4ad60a280fea5670ae403c80bb08b14ac6036827c8fa322cc3e852af84224ab605880d082db15b432485ea82d305a40ec816ca55703bc25d434787e60d1a93ec3ef24f9094e11180490562094a954c34b23f94a9e03a8456a54b06140c08456a54712542448a16a5431fe43e3c8c10f8d4a7e0ee81ef01a11e7645d879ca53b13bc913529b8cc6074294cc6c90d8e15b294bc22304a54a5603a8458a3fb088c8fe52938ba2116422a801d0d9e15b2948c3f7081d4a3e32a85b8a51b1aa42dc528b8d9614cc385528982ee1402943c5f104720a9a23ec547017611f2942c07508b54a0e36784b30a194a06400886590ce219293fc3f306da49f6104840883a30fcc11c85f1054e07441a4527b825e084c1c9816aa4f31b140be83baa4ef150c1fc86d70e6d49d62db86aca4e7195438441c38c5e03bc17941c18382075c0e152538abe494c2f25271870a0dcc626526f8ae608ca936c585006a1092935c07b0aca15841479269830e0082933c25b24cb08c4931c0530edf1eac35bc8b50edd1ace35b871d0d65498644487aca4bf20d44608794a4bb09a4118525b804611bc92cc0c30115495e37485e4a4ab157c929c885116621aa928c6e70c8908be10d822ea49f086c0158234a49b086c925c31d046949262df85e0a48f082c0b34889914e2222922c31d24871ba432247618ec2228432252418cf604ec1ae523f82b605540f9523d8c5a1b5c17a523b81ae040291cc579064208d291bc67b0276138a91ac4150c2a035c2545233820248c63d7878f91221e3a917c08b091a1782409c81311661de2916c69f0d4a1cda915c1230cc2054434d92298f32219c457522787e6048433183490d361f7446088a88bcf1b2c28645e38b1e0d4402282548a9f179c2a785e2a44b48940ae8118a44b486c0f981570231488e2de84650bc948862ea807f08b1487e36a83c8a43b15b430086210e6d48662a985ae800f001c0029218a437038406f81f2a42b1f44459889c8f6b16c490a87b488fb17fc23e51df8a8e17fc240470f835606c404b81f301be477a386c70d0e361c3a8efc223013600840d581b123bd47de113832d23ed483e0048003241d486630b82d48f73151c23e47698ed21ee2407c85b101d201e45988128eb31d644035217800e00042c18242a42b22cc43c47bd91661ef2909c809102948362df920ca423001c00185bf04f920be3b0882e90f71604211475d8eba21ea3eac7610fa920263ae8808a41f16f4224520d910a179240cc4490ecb1f0c3b28818a41722cc3da52098fa61efe45387bea40f160c2d84785912e1e12902c13502720082901c13702660082900c12d025600828ffc6cb030a14328fec04904a9101e1f78406a3f701dc155828ea3f30ca407182f2a3ef038c31282f2a3eb07640f081bea3e72b0467484eb19b547c60c0818508b547be0ed81e3037d47968c1831d210d08c610d82308603479c18091e4a3db3e847c0830b1f810c06180909d05fa44e28f5c7230e360a1c1e651e7a3ce0c4c17d830f20f50c06180831720dd47968f391e4a3d3038c01051e7a3ce0c1c18e906ca3cf42341819130a3cb41f4893830b22ad478e8a9860b22a9478602091df808a07ca8eed1db23ba008c0138f6aa3bb476c777802b1dbd476e0128029005a3b828ecc2090809) (ReplayFast.packedGroup 6 0x42401053e1895a138a9efc76b27bb1e5c0a553d5a7aa062417753db806209129eac1c327aa0bc29ecc0f703ee068a9d9d3b303454f5e9eb8b630a4e33a29ebc5250a422d1a9eac62d0a194f4e392923d06b94f460998358a79f08dc1628360a78f04a49e353cd81c60bba9e5c13b09c94f2609884e4a563152c95886f0a78f14fc1f88669058e0d1c9e2c7e710e94f0e2758d08a783060c0de53bf8cd20d1a9dec01702314eee9d88150a7731c6c38f93b78a1e4ed60f187b8a7671e7c3f753b18f2e1daa9d7c1e30a1d4eb63ae886aa75713ac52b53a7a3de06fc9d380d0a7531cac38553a780b64e229b0d36108114e9636a828907994e8e94e8020a7434a74030539f9eaa43c412d9096a73b1e5c3fe8408a73710ac23d53999eb24e5e87a825b21354e569779393a3fa10fa9c8c12f02cd4e3e20381a5271b1e7c400538b85024ba29b5c17526d54e260bf818100414dae1ed936aa70f06140df538583064ba29c1c17f021a06f29c0c71d0e4a1c2a9bfc783111d4df633987368c5318a439b537b841e4b9a9bcc5b126ef1d743d553758ba60a3a9b9c6d507994dc63ab87a904694dbe0ba83d303494d2e1f0934aa6db1cb415c536b8d820ef29b4c741080e1bcc9b3c8910ff504160828020a6cb044c0b453638eba221a9b0d2c502a14d7e901835ea6bb1b5c288535b812a00829acc12f06b94d5e0be8500a6ab076c0f48164a6a704bc1af5351807a4a5a9a7c58f252d4d360918150a6971d042035349830a143a61dc1e301a130de35f8500984730ec61b8c22a68f017c95753458aee4d0499dd2610bc94cd60c786d70a1d4c8e213847aa62f109c23f872d09c94c1e0fd92fc986f123c61b52fd8e96101a975c74d080d4b3e0b4812f07454b36365850ea593200c44c52c58f32200295ec5f5054d13fe35f84fea56b07a40b552b19122217a94ec039007607ca94dc10d00414a263b187a290e70754439527f802a018293ac20b267549ce21384e4914f1afc453526f81de18bc17a428b844e0a2a933c223260d494611092bca49b0dd494d5245804e499a915c4ed245548e601292b4a44f0ddc91351e98aea49428ecc5792489314e1bb929c9193089c8f448c787f24cd2462c54326452066036881891870fd497548c187fa4bf245fd31718a522ee09792cc9173088c96448b587de4b12459c21b259d22b62e192b0914f14f4944487b882221ea450c02d2471226e2bc924c912f086c93748678e9a49fa42dc66d24e9213e3a7927285a30884168422d843608b2204c3ef08110a961fa82a484f7087c13d427f843e09fa13ec21f04f9107e208841e884b1044212434987e60d22122c21d0489090e10e8242854f0fd41534449882611221a2c3f306890d0e1f9834287730fc41dc42a387ea0a8a119c21b046509e610f8278846b086c11a42d984420b6216bc22105ad0b4e11082d2900b0fbc8ec440587de1012201c3ef080510061f78400894f1054253442188221082211c4110845128e20a84a28957105425544a5882a1292280c53d0a011e8640287a09007201440147f1900a1fc23f3c8050fcd1f3e40287ce83ab219c0ea479f90ce1e7a3fbc867109d1e1e43387868f33219c3cc40138fee004a3fac7f70fe91ece3fb87b28f071fdc3c147778fee1dda3b1c85b0ec5211642d8844904b216c412478190b61e02418c85b106100de44b8036912b225c44a47cb912e1f2a3ddc8970f751f6e45687da906f22b441b4891917622e2425c8bb10951fae45d87ea90df2304437476791821d9a424c8c1109120d646088348fd323043f447dd91821f7243bc8911141216644888589087224442147f391221fca42bc8a710ad20864538820902f229c40b477d914e1df241fc8b5107d207e45a881e8f4f22cc3d3475791661d5a414c8b310511c66462871890eb232438c4873918e1c62438c8c30e3121be45f87188c3b226c30e458790ee161a2afc8710abd21b6437855e90d721b42af47a790d6157a3d2c8750abd1e8e439855e83ab1e940ea47a18f4e07523b5c7a303a91d9e3d081d4806f1dac01b40138ece004a3b1c76300251d7e3af80128eb71d6c00947578eae004a925c21b0aea492a1ddc3f107750ef61f883bc89ff14f427f44db8a7e136a26cc53f09b1137629f84dc888f104c223444b8826112a222c413088912a620a84a88a9714ec2a5532f8a864cba993c209264d4c861fc93208bcf150c2f3440f87ee103a980c22326014c3e112930ea5f30fe497c534387324bb2954c599255149f63a6927ca5a7170c96952ab8c5e4aaa9a0c577249d48f6113923ca4f30fc493c526d882249b2941c5432505487e1fc921ea3ff14cc8ff42b987fa0ae2240c547090114262a18508a3f3089c8fc447b8a8e11ea23cc54708f111fe2a3847e86b70fec1ad435f87f60d7a1b0c3fb06c10f3e1fc83ce87930fe41e443c787f20f1a12ac22304a90946111825084af088c12b51fb844a47ea177c22705dd0bce11382f2849f088c12744e78a8a139a272c54509c9138e2a284e286b30fec1ac435d87f60d7217bc22705ed0bc611382f085eb089c17a428f844a0a3a26fc54509bd13862a284e08a23150c288450d8a861432285c5430a15143e2a1850ea6530e5c99452378a8a48da0e1c227038549061fd92408bc7088c2f1533fa60a046299ec8610f2f)) (q (ReplayFast.packedGroup 6 0xbe414882931ae2387c9a086e90c7f1ebc43b863e8d230bf41978e230d12384a342cdcf17d2386c2b982fd05f20fe41fd83fd07ee37fc133822f0f5a22245fe832d1c0637e4913867f0d221a145c78b6f117e0ebc1d6811115e20f6c6fa8dcf17d2386c2b98d2907da0a4ca388e1f28be177a913d2271b9e2fa470d8dff04ce0fe4a08c3f7171d489e17e8bfd065a37e46ff8dcf17d2386c1338e0307ee0eb49138657174a0f6c5788df503ba079414884c9037d489e6e78be91c3637fc13383f717452ff66e78be91c3637fc13387230e620fdc71186af0d162e8a5f4d4532902373c01680f305fa0be491385510af2388c5f481010f1220a426394110cb62ff2a08c1dd03ca06f25fece1707ee2cec2618e0f166a145c2544be99b9e489c2bc8e2317fa514a4bcc19b1c0502963c882fd05f2373c0169481020203fc0fb821b1a520fe41f683fb07fa0fdc32c865b198e25e463d8c5517d250440ba81210fca075405380a50ec5489e9138e231b9e0bf417c9453005a08d43d88791290204045fece0303362ff2a3fc61728fe37e2a40c0d701aa383ca438df8a44f373c17e82f928a600b411a87af10ee1ec43c89481244e37e406a86171b9e00b417e82f907f60fdc32180ff0cfe04fc1d352279b9e0bf417c9453005a08d43d788770f621e443d488290b3a0fe41fd83f728fe521c7018e0f247622cc06b86450c86129c37183db09da489c61f548787f20feca42c0ef0c5e0bdaa41c5c90bd5520617e863328a603cc19c547f87f20fec309861505ee03bc70754539b36373c17e82f907f20feca298df906520cb40718dff1c460bdc2bc8613290208d43d7887728fe190aa40cdcf004e10f469d547f8d1a384a3b0c7610f5d517e2df945f1be951f670f8e030e560fe439183f71c461c1c3748c7aa8f722242ef5479845a51dea2a808aa8a710f4a2952098006001413f920905ad51d636d85eaa8a7373c69d80271c060bf417c947505220a5c6fa8e1f075a15dc11a87af0fe60f9c37486ed28a6388aa3acd3b1ae251d41fc83f71ae234ec94f80c3140151d66e780271c060eb46fa9473017e51d41498e1ea8eb373c17e82f90aee4d04a2f87b10f5a1e04444947501220f6c2f2547588e2132470b547387fa0fdc16154718be251be151946d8f9e21d29e2c66328221d0c9e2546ba66203faa34c0ff2662190aa33c62505e151961e98c0ea8bf0fe41fe85bb0b7a0a3c03f8e0aa5c316fc97054558efa1eb2585c1b9032e2c265858b0907aa2c5aa28c6891845513e07f9231112d512e2c080330849511e016944581fe48c411954438c3603742535441828e03fa17ec3f907f60fdca218dcf05fa37e417881c3279a51043128e0f1b362ffc5b88e23116604fc1c2944a960f21dc3d742fd9b9e511c1fd83f7160e0c2417e8d9b1bfe0e841d1813f02be34ec013944504620ff41fb9450960f510c5838e0297fb131c70b4b0787f60fdc5ff83f917fa1cac39181dd03ca0eb41ea83d31bea3014583829305221c2c26481b8a8970e846ff5447a88e388c2bc8dcea88f373ca2384cd1b35511ea238d3b2886384c07981eb03ba0fec0a2816514ba08ac53f5447a88e10f470d54478ae6373aa21d44b1b9e513ca2385730af2510aa23c3fb07ee513c1d0945502be366ca2f8dcf005a04fca23946381fe1e3c3d78234a8c3185c321545f87f20fec06980d505de37e2a2ac3fb07ee513c1d08dcf289619fca2381eb07f2077469d8165004e4f346fc94551c361aa4711945d8af2185ca2dc64328b32294a2bc7b3046951566e7802707f60fdca2783a1027e511c1fe8269112e51463d8877500ae02fc161544fa8961c8c39886b11bfe511c1fb944f28a20db47098c130a92514e2658e16a8a337fca27944707ee51345bd944b288e044c32a84cb15d62dfc2928e16a89f511c1fb8dff289a07ac0ee8166a89b51341b683731505513652d836f16e9512ea2383fb07ee308c1d18dff06e20dd45ba54498e461cc43565447a88237e46e783031c0551061fc83fb28815116134830b2887386c3548e22a8830bc49e686251b36388c1908dcea87f0e7408a8166a87b0fec1fe943b807a093aa0cc4ed283150e61ef88b4a86f0fc4360886ea86b1f743fc46298c5a18a2a19c6c10de550c6016822ca85f193c971455f905e157aa16c13102c950ae01382650af20c5ca14c0550ede08caa13c18f0dae1432a12c74f0caa1ac2958c73f2561508e05580ad004150860ba86c10775507e33c8360a83b19a40948348a83714940d254198246198426d54178f661e92a0ac2c50c660cda68bc4ef09d6345aa09d20300420b741ae541186ee04843318348a81f503c8c2868d23ad503e3448693231150360cd819d1ee9502e09d84e6a813145c52c540784060542a02c6610d2d500e0bf81b8a80313bc8f953ff81da03a40f953fd89d2293a5afc5210a4614545af53fb895a137a9fcd3f90a42149452653f99586148c52c4c578242048c62b53f787f2060c0f953f583060f32515ca2b1a4229042458d00945728ac24a848d19f928ae51e848914554fce2ff80bb08fd4efe09493bea7e304f40f953ef85f24f3418053ed8fd61fea975c20925d54fae3629356a7d34fa451e8a41091e28829f4d3e90922125467653e99a42124c67453e783064e2a9f2c1290cd207543f28346a7c7) (q (ReplayFast.packedGroup 6 0x4c6c2a54a5194a250245294c3b83ae30ea519ce07146554762b883e4aa371e4441880ff09da129aa8cc0350485545e2c794f4aa2b0aa494b444b80ce119c22547eb8fd60eeaa89d51306160c3477755139de60c84782490f88d2019c2de890eaa2320c43eb550f8d1213c2a86c6cb0a1148ce18d8197246608d2a85c5c908b1542631e85dd0b55541e2ea845aaa0b15bca5f9503a6ee08c2a80c46f0c161782a7fc46f01860242a7ec06708d2022aa3fc5bd0c1651faa76c0670b7a53b2a7dc5810066108aa7cc31f2486065c4518791247553de2548e1b10f553d61a58254a9e71b3438354f18b064f6aa77c5810b6153b62348448a9d70d2c179540b8cf6502aa74c28703160f1a16bc0dd06060b5ca71d4e304690b46a748551045e1ea43de87d105a153a616992090faa1ebc11654e7805a0eb406a827f0f821ef43ea87a905ae154411a42d185a60b442ad800f04fd53961ed8644a9c71f443d4538f83f64e3a120c0dd0c3612a211fc0a5043a0fe41fe8241047e1e943ab85bb00c60a3aa70c14500a9537e00782d6a9bb200c45854db9926326428c8b30a9b30fec1fb83a0911721dc44554d78e8e1a5ca6ac8b110061022a69c7470811534658e8c4d07a63102a67c2970e0d53369058242a997006c04d54c987f20fec312832b05e101a630a80d7082a029410e83ed0f521ec43d788290f2221dc25384a9247603fc321864509da198409186bf0a3e05dc0fb873b0d3648ac45780310fee07543ab80690a01490e30a9242a98f1a2c321444b89f6112aa62c581006616bc029848d0845530e3d9822ea98308bc930d2610bc152fe2c094bd8c1616baa5dc05325e616baa5cc06d0b8611d422454b78f02496aa5ac5810b5d4d8e2b785810c1616bc9b185e0a427484c22454b387fa0fdc94f82c2a82300b4a088d32a963035c07f54af829250aaa56c6ed16dd52ae2b3828ea953203c3d1476b8fc21daaa53c5610bd5529607182f6a947048ca0294a1a4520532a4fc5c925295136a268b70a93b00cc02a549b805a050c1329428a933159c32e54978eae52563bc8088a9270fe41fd83fd049e005c17b856304a1524617882ef0ac6005c12b548f88e6108aa46c0650115522e1fc83fd2913175403f828ea903009c1858896a8ff11842f0547d8f4e1ea411753ada75a16c2a38d3770b5d51be2df87a6a8bf4bdc66b94011571514e2e18448a89f2b044bcc97918b9504601380251b2d4de617c83a0a5ef13448f984e909da2af24bcc36f06ee32a2052c0a5287a25e2917c0d5061a366c9989238a44f13bc6824d9b8ae20c346cd4e23884a15542534e1f884a129c70dc82f1019385e2b99379112d384e56d851515c11d8637587609c1f15c42d8887f10ee18f4290851b1a35382e2758d1a92f325e41fd83fd25de10fa703c4ed09de28ba519ca33138613ac51e4e038ae21a2497b4dff8a8202a40ea475b90121d6a6fcc0551beb1adc3d582309b9f0354184944e9b37185c1f24d718f521d6443d4d3b90621ec2694c7630f612ff639581e509862fa6263850c92f30fec1fe85990092095a17ec5c92509029639581e5014a366c4bc8e1705fa11ac236845f1c3e35c470580750b92116c262850c85fb02946cd84cd0e4625e470b82fd03d61cc408a84c51c26383c271854919ae2af426984ed1c0e47cc21b86ac96df15dc11a926124452c0600a809a92f302942648d9a921f1ea43d887ad100e1e04444922f08911b960a480548d23160420f468580da170c22544bf8be221c2052d4810d221ebc43b82fd05f2373c01687b10f22040437280a5097e388a052c0a505fa0be4a3f864507c2380a25fcdcf005a520417e82f90d0a385c34887b10f2203fc08087a90fa2029470981471bfe0cac7018df907a60b5c30d84bf1c1d1b966e786851c2e15e42638e228d23373c016821b05fa0be411a88a10ae6388c70d843d0dc91a166e7821b0d22388c4508dcf290200b417e82f90d091a46a408dcf005a0bf417c86910dca1a163d887910d091b9669d8dcf005a03cc17e82f903d607741fd83f70dca15cc70d943104ca37fc3548165074d1b966e782fd05f208d2348c2fd03d61cc432d84c31c26383c27189792902373c01682fd05f204043c488290872381c269854919ae129428d8d10814b0294701468592f204021f2c6890c85029634280f307f207740f283f7014a37e41f28d710372065c59283ad1bea0a4c0528df907ee1a1407981dd03ca0f940dc83f91ae2065c59283ad075e0fec58d82cf1b9e2fa470d857305fa0be401682350f5e1fcc1f5890f07fa2c043d4821b1a520fb470f945f0dca1e9c2be857f28dd0f960528df907ca0eb45fe43e58d0a0bf40528df90d22388c6e78be91c3615cc17c802d046a1ebc3f987a90fa2520416b83e50c36066c70784bf1c2d02960528b6e97fb0a446fa40a59b9e2fa470d857305fa0be4342802d046a1ec43c8948102021a447118dcf17d2386c2b982fd05f21a1401682350f620f6c0524b6f87f21a447118dcf17d2386c17e832b1bfe099ca0846919b9e2fa470d857305fa0be4342802d046a1ebc43b87b10f2203cc319947f066e521c707923b032e47646b882971c3d1a165f482fd1b361a141978e1b0d22388ca3f83291bf2380c6e7857305f22dbc6fa83ad28fa0a5c6b8802b28b52dbea3f8dcf05fa) (ReplayFast.packedGroup 6 0x36866d992ab1b41562e43c85aaa8df087c2b7946eab130bcc1e7558786f656160a692c50809560e28a8d1e8bb7176c2d555818b06160476c557f8dce18f2abec6150c8555c62a285470b061604ab8557b80360462922c0312489505ea0b925c9437286cab295672a4a286aabcd471046155de23a8ed4a9cb0f5ca7242d38fa20b4aabac475110a201ca7642438b0600c41318242a4bb15cc92e55738ae608c2ab8ce87265a3882ab7c115117d50e60af80609437286c2649438aadb160c2c08dd19ba24cb46ee556b84121d342049281264d50e650d8daf2872040c390872f098e37346dc86ad0d1212f467b84d31b65557627485aaaaa312f46d954399b5e020c0f881ed03be36b421c8d351b72059406880c308c626ec51284eb14393a0e3448db89437020c0ef81e71d06286c6de8daf037650e2aa2c5450a8e160c2c08d9d265a36b2a1cc4671b9a040c390872f1b721ab434495511a132d1c28c8ce894373a0c68494391436119c26287210e5e1ab4aa295578a8a55448f98ce9022614645a355518a86338aaa2c4670a863a8c27d8ce294373424741943908ce131408195450d123a8c27d85430a8e332c23a8e7b010607c40ef85430872355c06880c3143555162a18ec71d6213ec66f85450a8613a466a543982063a74aa294390d123a4aaa2c7210e5e1ab2a99cd4d087239caa1cce9308da152467453318a8a151c2c185811c1a4cb473944a18f2a054220dc4a108361d5a76cc5450a8e38549968e7a9d9315142a38e27265a3a2a70fc5450a8654ca705c0e305e9342674181031d2a3b440338e1f02063b442b887210e5e131475386ad1d6e1a2475d84130a8a150c2a38cf709a639fc99684391c32356c10e803104c616c443c88810eae1dd42508e0b00a933de2a285430a8e342467b844319b5387e75d8001000a008c6ad84c508723a9c75b8e7f0c2a134c70f4ebb8a8a151c2c185811d5738649968e7e9d0713346d784c31b7a020c0ef81e70376119c2a18db309f636a40ce8b409c8715cc9274dc1898636ca6c7c62501c60cb417a4d6189d61292438c8ab10e1040e72184c31d563aec08184cd1b8205146b084391d06134c2638ec90a8a152466b943908da363a76ac0350b0a108a74bc615266248ea721ced91c86363c231846f1d2e549476a4e439db2040c39085450e5e150c2a392a71d2e117c76484bd2a8a3aec3568e431d56358422184391d06134ca1c954f89de33da76cc103027e554475d872f0e421ab4081813f0a8a3b62aa2c103099237040a28ebaa44f205ca76520f84061d142a5931b0d353b66a008cd69c87040c39085450e5e150c75d86ad1c6a382c6844e358a8a150c27692268eff0e2c9154419807e4ae2081c4191d561dfc76c81030bb238d474b95450e521c8439785431d761ab472184c91d921c1427d86e71a3e13a468e4e4388325574755441982061dfc76c85751c6a3a5c2de84132aae55140f6854503be150c95584c51c863704110861701aa0c3425e8ec902ca11948f48439113a228c74188070f4e1e4420c920f01fd040e081954f1b1d554e22f854908ea3332734cc1f161a146460e410382061dfeaab954503da077c26184cd2aa63aaa081d56b1d9213247348dc11db21dfc0814e699c6a118c74b477f832e39a2081c0291c6a3a5c033808f0efe1e3c081556b9db238d474b806708ce55bcab68dc10332023c3bf878f2ad555be0148dc12adb38d474b8467098a3aac27d85431d76152466f556b80520664081c103063e39a271ace351d56557e2a285430a8e115c22a801b2a83159c25d54db8a86151c9534e358a86151c71a92a71b1d38d6ab295572abe3704a928ed52ad63b24aa08e350e521c840ef81e70a8604540898e69079a1bb40ce94db162e0eb41e88e4316764f341c99290aa835494aa0956baabe13246e0556989961c1aab3c083053155962a185472ac701fc2ea845caac3189417a555f81e65576aab954503da077caa9cebb02ca134c21c8e8295b3150caa9844315b1554e2a39552aab7131c3835557aaae556455e848515bd55662418489157d555e2a39555958e2b2655b848f1591554e56384e915955546390872f1d761ab497b554f852e3b52aa6c5450a864aaa56ccad909d22b6aaa5c7290e42552632d8708a6634cc432255418e521c84385553d83be079c2a18adb0a3254ec52b4add89122a32528ca512a7a2b642928adcaa7b146428f8ae2aa77045c0de54398a8a150c682854719e6335c9539438aa7315142a3953b2a7a33d4a9c9540944b15142a39549145e28642418a24aa9315142a395490916124466455498a8a151c679848719ad5516aa285450a8e5524679848519ad5526aa285450a8e12242478cc8aa8f1df43b855458a8a151c6868cf509063362aa1c4c902c955062458a30aa7307c40ef9538aa7f022c3be875eaa7b07c42a281df0a8e122424a9539144954ee0f8854503be151c6798d0d091a28bca9cc05f01a154de3a58402a873110c74b536784121d3435f851707be50e46fad3670de1015e6fa8056aa6b15142a186130c2a360ca99c0e5097554c62768c2aaa5f038c08c552d85820ea2a95c33b05a954a61908232aa4f35ec9968d72aa4b150c2a395238b92115237ac73f0de9548636b818f0799547e1f083db153d50261e8830d24f1381e27785210d2e)))) (q (q (ReplayFast.packedGroup 6 0x1e8420a841901b216746b78e2d1a62036ca6d8e730b8634f46b684cd1d921854a3e4d318ab220c46a2855704ce15ccaa687a10b3a286c0158d309adf156441884191c1200f4111859d1a7a286c6b680db01c601cc0104d3d8ab220c4aa687a11a8a155c01682670ae634c611987b10f223b64693c0d72881156620c8e09007a07b439782c50ab20d7412a45598832382498093510ab237723ebc3e51db115662ac802d061215cc14d8e091a4e036c1548e2d00ca08d43d487bd0fa209f42ad87d69a4f00b4184833b1c1200f40658061027e0e3c76c925129b63b2473984c71cfe152422f8c1e8ab338242ce8a1b1ada370406d40d98b3a15ec2c185810ab203642bf84191ade35b4aa28d311a4e20c2698c59d0af6160c2c080d90afe10646b78d6d1a8a155c6988d3c9adf160c2c080d90afe15642bd8e092a8a347e18483151062347c2ab40d981b209a4aa24d27861634f206cc5830b02036441885590b3a5514184830b0f4734f46b640d9ab0201342c0858303da1c840ef872f0a86167406c855702d61ad40a48d310d263b2456084c71c263aea06cd581009a16042c181ed0e42077c397859d01b203cc0a281650f463b24356868914dd1e8e06c85590c4a1e8c18d95448f47160c2c0855905f215ec2a285470f4638241a582f3002e53d206cc5810b0616746b680d91a4e34f62668ec89a4f1674aa280272ae235b4ac0854d0aaa1a2411887af10ee55fc69348318a8a151c4184d318ab20c5caa245598b02160c2ac8ed8960f09a41194ad9802e09523ebc33b069638ec06a82d48d0f2c1c119455995b216042c187d71d921a242ac872f0b3a1c8435686871ada04542648d6e8d0f2b642c085830fae3b2434485590e5e167439086ad0d0e15ec0798d311a7a12f46b7cae12a7a3aea69ec1ed03be05941c7843926023822698cad90b02160c3eb8ec90d1215342aa864311461e443d0954501ae34c256cc6870b02160c2bd8ad9028a34f42bf8d458872382468fc03d29e92b662c1858115b21e84397859d0e421f5c3568ec90d1215643948543143635b406d81170992536c75d8709266213ecaab8b5d0a4e347a56cc5450a8616749558ad91a7b16042c187d71d921a242a685550c8622743e8857b028a15fc21c8e091c764c0406a952a8faf16042c187d709861e823ebc6870b02160c2a685550af616743eb95451b8a035c01681450afe10e4704930106760d2c71d94e305a91f5e3eb95450b0616042bf854d0b3a009c13482330f621e443ba8055001a34f23ebc6870b02160c2aa857b0b3a10e47049301007a53d419d8e3b2a8a037416a87d70f2234f66e28d31805a03fa56dce590f474cb470246878b06160456d87a10aae16743d1954504ce35b450d80db0a9a1554a6d9331099a3b24343889d114a20a43d98233000a12a427d8d2789923aea56dc59d0f462b662628d6c8f47160c2c085450a86151c3d180d701aa1e8495588319c764cb46fe47a383da077c07981670b02160c76c8557028e1cbc2ce87210d6a1a4c570854515aa150c56d854d0aaa151c97b8ad90a2a4cc475d92a7098e036c764802928d60f923d0c5450a8e38449968e768d0f15342aa94c68aff15142a38d49265a34f22acc6330b02160c390872f0b3a1ab4a288ed88aaf15142a38e4b265a380206cc0d91b8a35b450d81030a8615ec2ac85570b061604aa28ec901b60bf4998857f1c1237f495c802f007e4bd469e802729021ea414a8df700da1d5c06e84c51c2115fe08185450a8e4cb414a85811c760c2c2a182fd266215542a98e2d00da39641d6827f24121ef43d4889a81b715142a3952681b3286c08185450a8e1e8c2c185812a4e040c3d185831b8a1604764857f0afa15542ab857b0aa635bc6b6854305fa4cc414a857304360ca4aa6872903ce14e41e693cd0696349c7088e091bee381495c806d063a00bc01f92f51a7a08bc01387a90f621ebc3b187bd0eea21dc06c80db25a609f402a8053076602840ff87a110ea1a1c32147a3820635bc2b98d6d0652038caa68dc51436150c6988d951d620bf474e8d451c4e0974a988119036e3b4427d82952a9a3ac420a821b0e52079c71b83cd0b860bd430987a70f461ea44188231000a12a2a98c25d0ae604fc0af8d69004e383e0188df89a8b0ca439481e706960a541e693cc9a6335bc6b68dc50e421cbc698834b23f2158c98086ad1ada0d2c19493cd0e52079c1e68d6d0652151c2a2932d01c6286c08181df03ce0a542648d7b037e046409f8d4504d2009c7018d889a6335bc6b68a1b0206383c09f815f052e34c28f9d20b0ed935166ab91f31a894bd612e82691a7934c62b98d731b1234c412e868925e947ce18e94509c1f35bc14b8dc51ada286c08187210a8a1cbc2a195312a6a35cc12e86ad1b121a2470791f29adf286c14b8d6eaa8b15142a3956caa6335b450d84c91b194bd6013803125e950a63bb88109d0700c4a144a89951254c45454a8989d213bc5444dc5899a35b26e0c15f1b5f032c9854d9f86960bc26b6ca1b1ada367c14b8dc49b3f286c6b68d9f29b636ba6cfcd990436370408185731b3e55146e6958d082621ac3ae860b1d0616aaac7c5430a8e01d422e4d9f8b7a16fc6d795651b3d37066e08a1b1ada040c2a184c71b7a536c6d784fb0c1634642a48db8ab1b15142a186150c2e) (ReplayFast.packedGroup 6 0xdbc5c45071a13e3f941869070ab6349bc1b055af94da2f442768bbeab5b33b42748cd8995f329c65e8483195d56ae0249296ab53544c78b55a7945228ec2418a1eab4b048c0908c62ab471cec31c8696ab43198cacfc12110e5567601e803b06c1203e7ee830d20a91ede3db880f24d9566e276934cab33200c202559781c60bca940d21b02312016993928110095656979805281231a2c8e9408d822a0ce2001c09100060232ac9c8710d35224e4558892aaff1f74abf559181ce0bcaac7d1f300a5563610681b8ab0303545a5557f91521a5a387c2230e1d53062bb94c085af186c16b54e7860a539aa51c4ed29454f9629f93e4a98f15c4a63547f8aee51faab8c02b2a0952f62b794bca4870c7c92154f98aea53e2a7fc02329fd54062b795009b9f00b46e7549b862a526aa0dc1fd2835499ea1e9266a4a30c3492852b387fa4acaab6c58928894ae607592b89cef07f473b4b078ae62c1aaabc02b046134c60168d30a97f15bca5f55538ade51fa6ffc3f51bfd4a1e1fa928698a71d1462954f184c653c2a10c3db28414d2e0fd934a915b087c45648a184362282402c74d10094d0e3a89342a3ff150c8ff5545aa8a554c4b383d3123d554e1ea83e1121555164af897707b62432a9ecba709162eb2a9ac0652a6316fc13e53a7841a4e9a9e5c67b279554ae2c4858b0e6d54562c79514aa4f198c1a354e385025482a40c1850a1951f618a83191e2d51ae0f081d9037551162e2856c8087010c0f95441a882403c1818feaa8830c6c1829072a853083405681f2a82f0e44128500da01a0c2c184903aa01b4034190913aa6df4dbc8a2832120214dbe1858309209d4cc6052825d04b2395295cc1e703ca497631482f4a467151c05881f2a41308040a64ebb8446166494c4e778a32152a47dc8fb0ad939ce33f92f719ae13bc55c4e0189d23802296c52d1cb3215c4164999933213ac4d34e4b87a20f4c5894b0f87a20f4c5874325858e0c9271dc5f70ad938de3a786ac9c6b05d41eb874503fa14642a5886110ba217c45587e90f3a1a7493c830d034538b610792909c4f19643594e2183fa068a70fc1fb26dd38063a294049a9b118423a8cce99ef12f475b4b53805a0c8474b4b4b8c2e0b5220dc0db0822077c0f385430a8e16742618cf7169636247518a1b005203cc26381bb1d6e06645a98d0b1d26559422b95251c62018c760821f08e2023c5a08b3d08361de2685c4fb08ce2d025a5c4c31a162d2c2638ea69697036c269859d19ee342c2a281df03ce151c26384cd1b1a35b40dd8d4d1c3e38042418b4a9c3f15142a38e0d9992122466c4e019b1a065c7324df7a85201426a6c5450a86151c66b8cf31a0a110c74a8d45aa4a11bc7664d0b81b633dc2a281df03ce150c2898d0b09a613340dd8b531a8a335c28e8d049a8b15142a185230a3233525a9c5450a862cfc5a9851516a9342e2898cf70986077c0f3859d1b06286c0798d4499ef130c06d85470b3a536c2638df71c1a33dcaa98e8c99ef130c26384cd1c1a35b4a6d84d31c0213340f6854503be150c0b28cf71a9a051455c8acf0a2a2b4267bc5450a8613ec6828cd5159e148471a8d0b0caa33da706cea709a6105c21f8e01819628926fbc0db098e3adca6d8e9309863a8c27d85430a8e11d422f8cca9ba316ec2de958f1d25371626994429b2b0cac1794d738726059a6b7c48b00a134f6312865c906b20d44544d31862a08ca56dc0cb00c1157e70a855f1c1a036c390872f0b3a34c456d8e189a63157c7068d3101b52b6e26386ad15b612f469e8cf68abf036c20880d90b3a55946fb821f29b635cc50d8d6f2a4a38842b785bf098e12f47138e1101ae134c30a855f094d35be2ce94db1ae6286c0798e1903be079ca6d8d731a8b06ec0cc854908da2d0a69ec4d31c2134c62a3955295b7389c3448e148f4712145db40db81b60f922acc3d302010f962a285471ba1036e2ce85591ada036c26287a081b716742ac8a1b01b60f942bf80270ae6086c06c841515b63b2430a8d31282e16ecac787a31ce534c62ac859d1436036c2a28547265a0a5c56d8ec90c2a10542ce85591436036c1f2857f004e15cc10d80d91c42505c2dd85bd2b1e383256dc5590b3a37122acc5591db120c6013925c8faf0d2c1d1455987ca15fc01382690ae615142a381451b9e20c4aa687a101ae511418d8ada8833009c44187b324b90f9621c8e5908720f9406d8ddd0832158c2ce85730fad0f961f284390832158406c958f1bba39cc2b982971d0e51fc44788870f661d742d78559005a0c6c11a43e588720f9420c859d0c163a1c6ee85731a611f5e50d87d71a3d34c672c8ddd0ac637143eb8d1f052e036a68fc02d24651f5e2a2854301a6035c25d87a087cb3b243eb843907c91f5e2a285430c2a185c3d092ab10610f966ee821b1d9215c420c85630ac203642ce87d707ca286c6b680db1c3e563c3d08e73082a1e9c3d1c5c30b7a38b414a8e8687cb3b246ee83210ae23b641f288a50f661e8a3ebc571113a347c19087d69a3f21e42ac857101b23b6434485b08f47086c70485710832158c2ce88a11ada1564117830b062e20c42ab834b23f115662ce8a1b01b635b470482671b82155a20cc4191bba15644188d450aae1064704859d1a62347c18b87a29a6315644188d450aae099c2b9821b2a9a)) (q (ReplayFast.packedGroup 6 0x5b3e797825d1e315b3630a8644ad975b2c7ab8f0904ba3c7ab65d6cb2132098c82c56cb84b609a487956bd84b65af2b64c11502c956162d49584ad8f2e541e98af8ad8b3d0c842825b21bd5ae61e996b8ad872e7c57b83d31725430e2fb92852c9541ae32b8e36a0a741ac131826920a541ae835825b21855b060189262ad7b00c4b5e56bf8e3e1cb4b5256bd8aee498ab5dcfeb02864212931c02724c608caa3cc06528f15a762bb8232ac1b5a74b0656b982ea4e3aafdc10b2bf558ee7da846322d55836b1d960cab0b1d1cac28408ad6f15ccae156198e4e1cb4b0c56b58e961022658ccb109da2abab59cb6107a63252b58c37107122a52aedc7270e3e576ab57c91712c626941e992fc9127224c30856ad83c20202b55c74b0c215aa60a29016ad4f195c35756a58cae1ac297ec74b0c224b2497e56a383b207a406856a18e4e1c7caa4569f90ca1e7c2a58aa3264a294ab4ed63b040207ec529569bad360f541f08b2aad3732641e98b64ad330a049fa56978e4e1cb401094450ca20b9419b80e50c61593e0c4964eac87590c6765695ad2a0f541f08b2ead2b2dac1e98c9c942b1fac50a569383c207a404092008fbf1f7ca9356918e6a1ccc2e7828f2c6e01dc0f947f187e2198c1b582c710ea1f9c3f8968faa4e5a360e583baad1714bc38256898a4e2872b3dc3d918e55616a6e8698848b00d41225229824648a4a024a01822e07024e4c4ed2b091faeb3d89c907b628023efc7eb0fbd5a1e3288336ad0b0f5c1ec8b3aad070f741e889c6ad031e4c441567f8f961f8ab3ec3e3193106a607b81a8acf70f541f089c6acf3121c67d5677a9ba5012b3ac5c50bd559ce80b9127061241f2509c65306652846508848f141527b64f6967314260e0c4dc567386f60df44e149ed984627b41c489b2ac430b6cb1083ca93ef12542488ca6938b27dc1ef83e1138927de4eb83dd13ed59c62de9252abef1cb4afb8e3a97eb13ac5fa566f89de13b45f94a33827e28cab36c01d013559ae215804aacd30b7c3185667821606e2b32d377045d4ece16393b2acc73fac0158f74abcf00acaf3566185b653a2b2fc65105be0ccab2ac287010158de03d9636ab07560cb2a565d8aca15a4300565b966a31d41ed8cc0acaf595c5a4965987aa2c9ab2bc80507a6321a646c3d3191959569eb8d24ab074f5c67893d72b05594e393871f0a5e5522689c12106852b4e689965315a62b7ab29c4ef09da3432569c4e915a559462c88434ac9f12d428850799fde0c3483c564d8c4a0bcab25c0b108f5589eb138c1518ee0f5c59b5649a29635348a456478e8a1d1c65e50138616404ab22c4851699590e247848919a15906056804aac7f009c932563d804e498c116563b841207f41018a4aac730f8c6634cc5998a0f8c59b56378b9e0a3aadbd5b7182958d60568137009558ce6628b3707b631da598c3d107ba0f7c59856318b0643e2b06caaf03ee2cd2ac2c1232b0906a61ee960d271a06a2657ccaf2c6232b42428ca4ac6312242478c9eac5f30f41f08b14ac5b32c4a0e8c4eac57149c28f8cdeac530f741ef8b6aac4f589c58a83d31819589e1ee83d1165958961ee83df16d1588e2e68458ab3301c403781f29077566441d562183c20d72b0fc13b2be20d828e6c68b2399587608d8360983b148428b8c1ca943198409194a10d35586e01d813cabe714c4af956198ca218c2b0bc65b0e0d58561138360ac2708e4a0e561184723c92b07c107284558360fd83dd080957b61c795ecac17158c2b38600ab7b03dc1ee81f7080a1ff440087970f3e56f2b04c37b1845581e0ba8dfeabb7196caed560586ba0d6c09b9296abff1cfc07b85252bfd580e430854a895f12bc271533da67a152ab00c223044e0d6aaffc1f70a96218442f87970f3a56f6ade814cabfb16242dc55fb8e6a1ccc0d6942303e54ecea1083db02ea4ecaafcc02724c620c2afbc4272bc938ee2fd8e3aabeb0b8c1e555f389665202ac2c20101ee0f74ac255f1844e18bc2b655ef85be0d7226dc66902521c9c39688370fc2136aaf6c2df26b157ae18f90acabd30c3483955e78aee08c2388c1451fb91a7690284e489b7136c9df849f058a18c234cc69d0e221a62af2c4af09bd578e2579236abc302f40f94e0783fa2722389c73b0a4213bc10192b10e26381a9a4c5332691577609d8360ab5304a426d536f8e3e1cb43565071a6de41c4aee90b6978313ac5e05513aa2656a2aefc03f08f55776186832120ed48ce1069232a4bf497c0a848058a4a0f8440255db8a6a1c22aecc1e106c13406090952699db3404690848319d9137633084dca0e34dbc7f6500da01a41c2ae4d5c90f29565601995952969575e90d813cabab1cd4399872d06c20efc0f94057804e015a9d8d3b10299574e07581f2a45348a40a855d18dda1ba48c155cf804e20c40199262ab9b13bc3a2815124521a5aae5c13b06bd5336a6687a8a8f751ec3d655198b0a5462ae4c7dd0691571e0fd83e11169212e42587faab8700acae1948cab8b00ac00195c3a8aa08c2ae0c483175d544ea898eff06123cea0d3c1a7038a06a2adfc02d0461054e3cb81210295053e0a981c7029d56f60e581a29a27348457284eb1a2556ee61489f5091630d24eec9e113ba56e624489deab6f2ac41c18cc2ab6b0e2c55855b3808a09525c4ca6d1742) (q (ReplayFast.packedGroup 6 0x5bde32d870ca4830ea492056ed8caa38dab5fc12f0751106e20d8102ad6715842e392b70b7134a610d825b006234a411656af87aa2bbab50c38506da2a5ab4fcaf1174a0f6c5c7569b87aa2da2b2dd69b2cb55a5e15b931eacbf3464691851f16c159765e7851f15ed2d4e2bc8b52a48715d492154f9805253e2981c287260512be33984aeac8f1d0cb2355ef8cea57ba680c3771a01579633995e4960f009c58355ed8cea57b2af9c6cf2be54d263659348ab9719ecae555ab8b3256aaa8dc0d72a3558b632d8338ac3f45e4842825d21bd58663818338ac2f585c133826120b9585e854825921fd428e23784611f5523ee851961711f632a2b0bc38707162aaab07c7450a9502be32d80af0e4e1c7cb8255fb89920ce2a3cc02b04ba51e2aedc26104ce417a684d0e704ba4232671cd0919c52666870917f04ba421a47dc3851581136e26d89991201136e26d88fd09da265226dc4ef09d223ea057c0af09b55706247848513192e465c88af2a99f329c64183d316892e465c883d317314fc687a909b04ba46a2835d61f246d1cce0ac81f2815f0b04057443b979a2ef42768a6a8343162430040af815e0684afe8391087616242e282bd0c021cccb254bc18f8e4a1a399c5c50e660074b29845a8e6702c4057805b00be1cd43999697003601f4afb80cf27e10686b5080af00be1cb483583a703422f02a22c4272795068638185c5034217ec26484bd066e533c113944483431cb483580af00be06849e58cfd95a6517c242848f19e62b1c2768cfc978302bc02f872d20d60e9cb5087030a2617641b185ed0992576c19b960d044e0d2c16f82db1c765bfc5e090eea99f0b7cb0c41a18b220682877d19d21de097484a415182a250d69628400a63f00f4b6d52f183c21432957c07d0a0e0642791c615205932268d590f704ba4272627d1d5216609748834bc1995e55ac6448bc107a6313c64a4d13ab821e8eafd848f0f45341e264958c99730e1c5704cb79dd632dc0ce82692ddd32deb658ef92de6065c7f68c8b84b63ff2627ccb30b5232142428c8a815f533c05782bd04225a8c95780d102ca5974b074be587a6320244acf232dda09a412d9102815f02bc26dc7270e3e585a138c59304a1068615e8600815f1cb4b2f84db20d616242ce96bf07220d8c393871f0cae1c2428985c50bb25bf416094cf0bda5a8c61d82bd015e0a4c1e686012c1a49cc44a8cb9194a313c5578c75166a2f940ba82392c5a594c3f287e3196e1e7c3fb87bb0d8a09c4280814508c6068265cccb318ce2fdc64a8d0d16c208e41e9941d286a1002659d6f72d69225644a8a7b091e2ac463bc4eb196529ee55584eb194122562f6927d0ffa20043ff87e10f3e1fdc44a96ab2ca631dc2758a992c2629ea63bccd91a0e2d5c64881770d8a5a7c70f44dbacbe136c1b196be98a3313c1b98aae97e731441b98ab089b70af414987270e3e597c32b87090a261714b7e82c1299e1cb4b5f906b072216249778601255a5a8c61d80af03ea49cc1e684db17ce2fcc6278b3517ca08e4264931e97e716742ec85ed2d5e2fccab64be7a1de3d4c12d909489b71cb483585892d7e0e44393871f0cae1c2428987350e6655acb2984db25e22cde4b9884d891e25a226dcd1317ce314463b8ca719662cdc65c823902ea1b1426d8f95109a5a7e23185009a27123c3a48ca1189a152c26d8860988b435c79e825b20f92fce62296b32d6a1d2c3fe88010f2e1f84b4f80f3066e0b1426d8bf315a208e46894c45963e0f4c622569fad3e0534b6cc12102463182b2fd5fd2dfa0af4b6c8f010446164ca22965f04a132c66588cbeadb357f416083a70e4e1c7c32d870909920cdc11382df2e065112644cb4d07a632225e0d6d91685299e5e08a6f09d2299a5e0c4ef17815bf632d871f0e4e5bf4b82c33909921c22b80c2db26415bf61b182c1299e1c9c38f85ed0e5a5bf42ce8589251a1c1c38485d90b8a16e4289839d05260af430096a3187602bc93983cd2c1a5c1cb80970514da13ac5df5707973e2f2cb6192fcae0b123cb7356fd8e4e1c7cb0b872d20d65bf2b80d56b1742123c5cc56fd857a171416094cf2dfa5c0430097038b2210fab80d6a30e5a17ec95783a706c20b7c113856cadff570465795fb2ad61e8ab7ec253087d5b1eb638ba0adf7298c5cc836f17055be608a81688edf05143b756e59ebe3c8412e8f0eab832ee4ae08bcaabf72eb42448ba69f8711bc2308fc2a5b7121467e4f65a5824b6ca9a4f279e4e442485a825b1ec93c9eafd8f1504ba3c9aafdc2692dc902be10696a318760344956958d037e02bcb2e95faadef4b24b55545380da514ab7ad32f2a153c8e7918f1104ba3d8ab79cf8b04b63e5ab78c26504b6439aac7c0312b1d3bb612f90649dc73b8c12e8eecaddf3e2c1318f7caddb42bc131905eadd7091c1d356e1adc20e9ab74c4eb19e95b9e5d484eb14c5428e5318bb107122e6282dd0a304c6416ab72d06304c642d2a67c65b0e4e1c7ca6756e386725b861a583368edf009c028876f04695b7e2b991d69e035b7cb6a8f131e02098478356d5adaa099c12c8f24adab5b547a356dfadbe09ac12f826520c15b7eb6e905704c64222b6ec26904b6438ab6dc593252d5b662428b60adaf164c1589296adab097478e56d38b06097470b56c184b65b02b68c6170c89) (ReplayFast.packedGroup 6 0x12d4256842b132a0082416cea110b220cc3d988311bc910ce6b28841048210e4219882d0a5612f46f7cd59107a364c73c8ec51d4135663ac88290d22216473a452b9cfa14ac75a482d8a7a14ec289846d099e337c29f853b095a335a219c439048213242628dbb08da10cc6f4882d10b239d4750852b8d2214ac6c948419aca09042a0853b1ab213242628dbb08da10cc6f4882d10b2353c75080c31b261264410c821108137a62e385c90a1136ee75a8ea51b26214c42c4d599bde090475f8529108e364c75a8de51b6e12f46988e251d41211e41e884710521ecc42c8d59097a36ec6988de89ab336c46988dde8a5335546ac8d93097a20f42948d4e9d7f144c2368e858a7e14ec2678e8519ad3ab62e4856c9d0b150429e8427095a332a6f7c59d087d370e410880a9acb3afc120853f0a761a24278883d0eb21a447428dc3087235926e1c2410a7e14ec34484f1107a20a442c8ead108e1ecc2628dc31a6237ba76bc02b11353b3e2a0853d0a7e14ec682842719f13b16348880d105e2162757c81f1029153e30585410a7611ac3738497103e221c2a74823892e208c4218d929d374dbcb944e898b021a443448e6d8eb2562a72cc4c91b7d391e44292229c4b14a43d44df1a40a13826c9c53f0a76543a6b3c2971b0d34c61908b0690b3185429e853f0945215e29e853f0c2a12ac72c84a2895714f429d84aa8a53185429e853f0a51207603a80208a5320a425144ab8dce14a2120c2411b9612ac21e8d670a8214fc29d8ec5086e051474484f3006620f43ac8420895720746b382411b9612ac7578ec5088b14fc29d814509e61114429c829107912ae76b84ab10a621646c984bd1d9e11ac22f8edb1d360bf4256885690b312ac236885890a7182c76d885310b312f47674853895611b4429481d9dae12ac1208dcb103a3abc25e8ecf08da11acb9d48578a7e14ec686481d88723a243488e1b088914ae421880c89ef01bc03a87b8895709046e584ab1ace13dc41188430a7e14ec762814509e513de27b8ed70956359c2a0853b092e1264305885689ef09046e584ab1ace00942958811101a1ddc42184f7263210dc7128ec51d1237c40a2825b293914ae2558d670a8214fc29544f78a7e14ec33f8ec5028a13da255c859095620743ac869108723a22348c5410a7e1a42255c4ab10b310f476b44ab8a76150424b82411b9614fc21c8df11d8a3a242c0841f102220343d98843095616a427844ab8ae656fa223c2671a61111629e853f01ae1292120c4471dae5cf41208e9b088a20742a0853b093212ac21e8d66895712ac42bcedb0186214e14b8d928957090474d973d095514ae21b852a895714f422288530a76132476785290dda39b2223d73d04823a6c222883d103a1ea42a0853f0a763b1427884970b4616a43058edb1be20a5caab8d92888b150429e853f100e20a422284470ab6003c25584c51d5d09062648240904f1d64a254241898a0904a13973d086714f429d8cde848310cc2628eaf1db65cf429e853f104e20ac25186130481209eb9e85410a7e14ec404881f092e182c76b843d086e359c295ce8900661082120ceaf1db63b3c29e853f094a09040698e4705ee39b438692370dda3372219cecf2e7a14f429f85c9098a3abc2958d93105a128c12086131c8e089c2b68433284e215c08b8826886714f429f845519aa10cc33b84de90af14f475782411c8e14fc2518613094a034c17b8e6d246e067459f482d8a7a14ec416885728ea14a2413c53d0a7e1294251824101a6184c17a8e468a57131475785c92e7a150429e853f0a7601d417e8df12e7e026c05f8e6d09322074413882310521ecc42c84a5094614ac29480050aa20f8c11a573fa3fe17aab9ed73f2e7a364ab9fc46d09923b3ab9ec4c9052e3b3c2358edaae77364c14b8eda80d71ef4035827f02f21d5a16ac61b05a94996011805285a7009c04d80bf24c90b4637485750bbd08b612c833d045a0b443d4855b05a55ce624a848d184d5cdea4487b8acef192471d550787f619c439b477f83fe013c3bf51e180fe541a12bd1e104ad3e8e7c4830b1f45342e0cc8d0aa8b719dc272462b8af2516a313c62b0c4e1cda310c58f04a9187e310861f0e6d53de10287472cee1022962c10d26554af6085932a9ca302a495e4e4f9ca2393c0f946078e9a082420487fd1156198434d8123258a0e24330874d041214ec1f784890c0e55ac20487fd0ff21e5c41b886f24121374a0c861909fa035c01994f6a58b0e2496257358cda19ac2b657338bd215b2b98c753073638b2b97c66109da1a6ab96c39726a55cae33786acae5319bc939c42724e65c9e0f4847ea9fb53f440994eca58b501c962927c89bb048c27684dcae4b16dc94c54d58e8a0df4a6a8e00ae471d3c3825721884e4fcab8fc38924f94dfe2a7937f00055c7600e845aae37192471b57198cde1392b8bc3e1271d12e625c8510ae2b0d949e357138b2a1cdab88c5a920e15c3e11182b8a6db4db41b0546d8a820fd42fa946d054d48c6097816281f748c407d570d822606f2b85c62505ed56161c39584ae13076c0f180992cce508ab83c5d108a95a362728a328fbf0e6471641c5838e07143ef43478ffa1fe43f087e92d1a0d1ab82c71b0e4a1ac2b81c5350e1956c609d93cb246e56acad856ff8cfe0e92b7ec213081d))))) (q (q (q (ReplayFast.packedGroup 6 0x1942618ea7082a0c921a3cd8d0826019c192c347038a0c921a3c02b04361d7c3be9258864b13346de41d38af21a1cb6641c581ae03540e241cb8206099c134825d1ca6356c20d855f1da2072c0e783210c561a2475b41cf9b7a286c6e08d8c8397185c30a81c59c825534753417b8ae609a4418937729dd05e6a668230806f0dac16386630d821cec31c834717d207143ec88a9116e22d419283232b461a5437886ef01e600b410d856f0a26074c3f6942124f20eec1dc81cd0396073c0b7817902f616fca9387f10fc61f9c301857d17fa09a412e87a501fa1e243c6878b111220fc2f0852109e61f143d387570c3a134c01b47a589de13b43e287a5101a20244178c2b10d51f1648c8971041e06f23d2c7c510661e94615c4a50c391f163e2801304fa00dc2fa841e97fb00b4abc41d38c721b0439d82c706d62fa445b86ef0de2198c45486950ade1f641928323005a1f841a28d012a4e09742c181d3024a1fc43018bcb0a4a03f4b4085ae838b0dac16381c497d31f743f4968e90ab14940fe92b08a8319bc26f44e78c9615b2222c20d013206fa120c4450a8214f429d8cf9131a14fc67984e7085a21042178241095a131c2cac50d0a7306346ba44e78a7611142a0898d0a7e33cc29e845319f112be1058164888b14e438e84af088a1c6c12084ad27c207845f444af8a7e14ec4ca8445095e14e469893b9089a15b46b38d0c888b14e429e853f0a76111468244af895e090431185390e3e1c7429e853f0a76341421384e6895f090431185390e3634c4286948103c2090432786530a7e14ec2578d1119ae2d54615852707c6398a273c4e708fd14e629c84270a7209042618d648a73090429e85390a7e14ec68289951a622154688864f0d9638ec9db844d0ada34b423f859517fa1cda696c53b0a7e090442a8d110a7a341469886cb03c6130c28648558a7e14ec698853d1a0a090442a853b0a7e34c46be8d0d19ae17746b386db132a14f468282410a72113423b85eb1a5a187c2b64d7d8a7614fc6868cd7092628bc05885dd0db614f468282412c9611fc22687270bd63b2c261852729022d526b3c53b0a7e17ec66b8493145e10a44104d5f872a38b26aac8410ada11342874855898621526a7c4271ac934c6263824093bf063c36b83ca90b30e7c97641a986f606a242bd4dd0d291a464ef84931795111638f871d24e510ce1cf82c28483359c698853f0a76090421984270856265425a84b3004238ec22780b50f7110ce29f853b095a265425a84b3097a38ec42b847f089e20b2120cd671a6210cc12085410a7e35f4222843710b2355475086911cf121666b38433048235f46af882b0f5621646a78ddf1cb615e49614d5f8a7e14ec6b384331a6209046be8445086e359466b883f09e213cc33f8d5f0bf6162c23f8d0d03d202c4249968c9abf19fc2dc44458a7e14ec75c843f1abe3aa42228427085610a46df89951082132442a850d089e35d26bec5410a7e10e421e93f31d023aa442c882b1012107c936857b26a238726bcc71f08f1359e69884330a8214fc29d8cf3131a359c6bc84ad08a610b421b88411d72357c7548509088a39626bccd670a8214ec4c6853f19e634c421984ad08a610bc216843710823ae46af8ea9088a36fc264850d00fa35d60c480209ad70e740b44d679a62150429d898d0a7e33cc21c8453895a57949fd84e10e4a19dc0f092050ada114c2884d6589c2137c0f4872d08fd34c629d853d133a150467c853f1a0a34c476795f72e4e1382202d38d08093566b8e856c9a6314ec29e899d0a8233e429f8d051d9e262e25895f7113f11e423f80791059139e0f484e690ff078c288485788f211ec39393ae90ab142428587272769211e48793409087063c9ae48418d9e1b4c2b648238af21bac18e96cc904302c423f4691806621642a7ce1b084114ae3d995e68a53162c339856c89ef0aa4ad544ab857a56aa219c2410866182c25584f70a9e12f42b88eb51d1239f227bc4ab1bde0902255c2410866182c2a0853f0a7612ac27b8dbb08d6215c7508689092e208427844f7895610cc12084f71d4213246db8859105222749218e5e89ef090434484330c1615c46c9883d108620fc414887f113e21642d585550992190c6d883211bbd12ae12084330c16150429d84ab104610cc2358241095610e42628529108e364a255c433095611ac27b44ab89ee0904219860b0a8214ec2558855103e125a27bc4bd1d6910ce6b28433048213dc28984c9097a37bc2958d930872211c294452b9bde36dc7508859087220cc29487b31a62379227bcd67048213dc21c852b0a8214f46c9883d107e1d646ac889f0d2213146bc8dab1b3638e411380ef0c5e21046c384ad05fa332c22f8e70908338ec23c847f00ea20b605c802089ef09044168d93107a20a442c84f7099e36046ac8ecf1bd2262c2158427085221042b686cf25061424070807d0041262e6c392950a12142c39281e109c513de120882d1b2620f43ac8691107e227c2ce84c509ee362c6b58d791b363a146ba845f044e18bc6be85c90ada10b42148d8689ef10fc4c58ecf096a12cc2568d87085638ec27b80209b0f150429f853b19e5262e2a0853d1082109c256898a908314fc29d8994905b1674120853f0a763ad46c38d55087e20b42628e8508be3a4417e80752a16) (ReplayFast.packedGroup 6 0xd82281c5030a6d3616b2785369aa7019c0454d2b9fda0c1483b4cad890e32b262ac42d2bc615b2625cca509d23282607c0b101561162602d0df0d12439a5ecd0890d124232592c29b2b552c2e1d694df04fd114622887b896131c0c2f54aff89da048c92f84dc929b0a0415c486b8cf657723ecc42710411b9610992308c7b0a2436a83ce8bb70524a4e4555806215522aec7d92659155612f86e48023134c2c084110d1218542aa8011001a10944068759101221dc43c886b0bb618f22aac6150b0215d42698689094e20ac414875d113a5422042c14501ae1054014803309a625342ae8555084a20443c98777002603f40428050929b051406b80290066134c253894d1065153e20a803309a6004c41984a6894b00cc269854f094925363c9877701fa021c028485986160c74190900a9047208c184831b2271208e81b830320291dae338972c8ec304843b58d008dc70f4c983423f8ea62162116c2692b9d01a672e81dd03ca08b46da823f0d2a01a40cd84c71d651a5626381bc80d31a5403483f907ee2c4c58686dd891e589a34ac22d1b6a0c6c6f143ed96122cc4b428b24847f08b46da806907f20fec1fe8ec3063e378c016857907da08d43d487af0f6621dc34a8ebd0dd2490c607894d180a2f6474f94871c7e035430b83ad047d1a561168db51d860c7c1f682970d290fb66f1822d1b6a3b0c18f872b0e461b6c38483ed097a3a7a34ac22d1b6a01a41fc81dd03ca0fdc5858d84845b08b46f144bf8b064eb2116c4cd045a370211fc23f1c5d08b676183f900d20fec9e68e3f06060294395872307fa08b42648eb2845b15e428986eb10461c246028bd9114a08e4a614069814a07ac0f781dd03ca0be41168e3f290e3a7c0348eb31cba12fc6da8329065a378c7278ec304b2208c2bc8681a986229225fcde3045a38fca438e9f00d23acc72e819b01ae0be405281eb03de07740f2802d02021e3c3c887af1146208c76194c91c9e0964a18406980d239721f6c6150ec101a62638695045a38fca438e9f1d86185417c8d2b014a0fe41f683fd07ee13246da80d71bc60ce42bc802d0ec2226c1b186e30dba1ec43d787ab00d218ac459879110ee1d742c1825d0d02340408094e50b5e1f841f084bf17b91a5626386951d8608b471f94871d3e13246da86150db60be46f187618af200b4a2c86448d2b08b471f94871d3e105417c80a5043a34ac0f581ef03ba079434a87611c9e53241948ec31bc636d430a86e90af200b475e82350f5201a42c187a70b7617aa3b0c363098e57ea34ac1eb07f207bc0ee81e507f60fdc62a8c4b07a61d84727869517191d861168e3f290e3a7ca6483291d86378c5a98db48d2b0fdc1fd8c5503d607741c28387153a50fc638422d9bc60b146f2822d1d66077472e8deb1c5e0eb41fc81e507fa36d40de819b0d2a2bfa116c4cd045a009c6a980f31d661c8c72e8deb1c5e0eb4162872b07f20fdc76183330e121bac1b1815f18f63264554874d19e908b675981dd1cba37ac71783ad05f202940f581ef03ca08b4727832f1d86185c44d85790ec137ae6f5802b052236126f5c3fd07f2522474782931d7a397416282f9295a3acc6f2c4c71bbf132419b4dc1898a3a7a6dfc2c7224d36f62a2937c9b7718a417b4db78c2a035ca344db1831212d42854dab855e4a5a6cdc5bd08c21792563cac915be2af42428ac6959355645644d9383ba07ac0b24d8d83c20f2a6c5c74102ee147c9c74d878cea0d7c1b082df0751360636895f49acf1b3496342a38be208e46b382a291331f9c44c403787b200da6afc7531abd35f60c28533251635d614b81be9acf59fc1a24d5b871a572a6a2c3950ce21ad2423c577108d34c62b0856705ea5812696c8f9004133e667c9609158133e61be8389150933d60a7820127390b5606e82d499871cb498f835e9857172422d4bfdabae07ca5f4c02b046a51540444b19916e17aa50dc3872b6925c657283851985211e015884692333f0c7e68463237922de2b085b89107462c23a91908fe315942dc47ed8ad217aa3f1c2252e1d1f6691b91fc8f8b4f2cad595ca8f4b0fec09995d30f1b19c41ae475f85ba0d62377d38903711a5605283f907f62bbc11c8b188d0f15dc93095e68c3b0f6c63946038b0616ba2bec3f907f60ca4177441b840208144df43478b7e17920e2c1c51bd5073e0a280508397087c0328756838b0d1c0818573039607140e7860b052e3b321a3c347009a0714a6d8e9503da077c2a384371cfe3adc23a841b09a63a9c2628dbd02ca0514aaa441b8a8a151c6798cc9091e33d20e7c0d90b5e21e444187590f6608c44188001005a356c6de8439098a39fc753842509a63ada0e5c103039609a412e8267005a356c70c81cf1ca50d1e21e8d5a864b12545db41c5864a356c0e28573087a040a0e2cd8d064a356c0e2843d143507160e28d1f1cc90c966c683251da215e41a38e95083600ac11887b10f025594719952525823b322afc0c32b85106e01581cb04b638642c795651c66150c2a3952508ae3b3400a929705363d921a3c3251da215e46c685450a8e0d1c12d8e19265a39fc0268d8d03e2077c2a380c301a2118c23a8a16868f0d1c1dcc02b04621ec43ba80c300a50c9619283478a8a151c01880331d550c966c683251a8a118c74a43259b1a0d1c74a95651c66)) (q (ReplayFast.packedGroup 6 0x488e16390ca9e4b089c11195cc9e3b089c111822507920f1c39295d892730d6c1ac871d10470764948414d9e4a23b4ada88231e4a088caee88e9040e24e44cf86d712ca3c743f89509029a1bb41ed85131e4e246c14b93869e3b089c11f893711fe2524027837f07b23cccaac82c712b124e610387e3014214ec11382230aca145c0a685b9047e24dc47f8949009e0dfc49c8f1d201e08e44ac4939929223fc2b285b90fc60fd4113801f251a0e54a89895901e6046409093df127205f44b2414d8e7e089c11182252a123c040a6894907b20f8c4b28fd5123505361b1893724460e344d588ff12b213bc0a6960298a708e42d48c52abbb3c94aebc495091e237a9c3c20f270d56d679295a391aa125449855678a4224a2490c5d92acd208e792856b044e0064030823f244639d43f8865d2b6a24d449989210c72568c180815f104556d62b5865d044e574c18095b502be26bcb8889acaba7574c46b55b58fc6089c111830102be3a04644863910b256d44ad55d3892a2522ae6c395201d4cf6091873f07161984ae694070dd64cf273ac227044639d2ae7c223044a42fc12d9068ab6b08e482c55a3844e08941ec83e3124a3f5448255a18bd60a628f3c7e30446246c48e91e712113cde11382251e6d479e2d496109e4b26a4473892f2b42568c4a3922311fa013c4d495a12b46251c49b89a7125e239c00c89a50e7a479c03088fd03fe1fc479255a3844e08941ec83e312c63f5448b4f2584463c041b187e3044e16a49158f25132a08e44358956a3cf269449789a90ad6089c11f9223134e1fc432e89470b5218e474091e702be3d9aad0c92f11ce006411189a52b46562c78f8061047e269c3f885a921e5562e47395a3125e1f8c1138019044608e4ad089572b163c22ad1c92f0aca0134027950911fa08fc2dc55a1925e1f8c1138019044608e412c825b12ae5564ac5ce7500c155662b295091e7a0e542dc555586da4c744ab5527ac2e587aa87c25f20b9542611196caa447089c9114937844e0e6c49b54f38ad6089c2b482230aca21aca77838f0722136aa77c227044621ac2b585690aca4c7480784daa9cb006411185652e620e642dc949ca9bf1954359498d8906269249bc6590665238648b83d312c51f8ea6f89370fc65394470898d091a239aa72c9370fc623a44c7848b1349238624a848911c1537e15e8936a9bb43948c2825d21154b26b5592c92a6d533625d84ce9dc7437c12e91789dc30814b5a4ec59d8a3b8c77054c99f223dfc12d8ee48fc702ec2ff87e2a98707fc3a195a0829f013c0a754ada34e425c1859134927703cc18688229273089c1128fd4926f24ec49b848f1271527603096caa90f089c2b285b9226d3cde79783ad1e6d51d60af96ca9047089c411909ca8d343dc84e825b1eb51b5e0c786d6a8cb17e415c5459871a38b2761c7250e3a3b0c1e5469785ce0f3a0a6c66302421e5c3f088ab029a340434b80f3282933466748cd1091233b2a1fc6550e4a5c9471b483584c609a482e44ddae5e20d426e52b189d64ac2a18c1b727db01d404d53b98b0615cc12e85b0a76f0c84450802d01f519b6336859a9beb1d046fa8402a76b0f7c5a44c1787b6305a9d7d0eb08c63e4a9d6c1fd03f607e450746d7844e089436b83ce91bb07ec0fc88dca73b1494379539192d2124446e48ed93121244476538d8e9e5a9a9bec7270e114dde3a98e2ca6e319c41af535d8e7e152a983c29127e94bb63928708a5870804b5a4e7787ae146473b52b182464822945c37f0716308a939c5252621497e16d8330a4b3075c1e6485386ce584a30dc20b037207840b344f589ea134c06e861b10a6129a918c23f0585488e08a83990661477e33886b0a1cf1afc3a086f0a0e74fb4a10506b83ce1cda807c67106b53f560c183c69f87086c015806726e13a3e18e831b20913a267478e889f4748f42844edb804e15dc93082309b1b0b6c1ad83590e4a3632768c74f2d4909162c282449d9f1c943834ecd90b2208a765c35304a93b16b7782692de53b0e0eb92909d7f3c9c44a86ed2d953af6107840e9d731d0c75bc5a90efd3ad67d18fd49d670b6c1994eab87b650ca754c1e103b206f2753c0bb23bd3a9616d878c9d430c748394e9f872a19c41fd835d06b607b409b96d70e6d39de0ba81fd0e8a13a473b886110ba217c45587e90f3a49e40d182ff061a501274ac397272139f673e8bac9d23082c9fb4e8f87c20fb2744c3ed16625192742d03521360c848d64e819d020c744114e819d023fc41838fde9d030c1418f907a9cff1c0437d87369cfb2bcc4028bb29cf30b6c1d44e7587264c72738c18b2ca939961ea943297030dec1b48b8082a7054c3fe4e638b8a171c39b4e5f89de04841bb94069cbb5664af04e5baa4214da72cc38316e9394e216867b20d539068248feb0616403a71fc317061e468271cc32f075138ce33894249c5f1d3c35a455d88fa157264dc48f092612145134c77ac6631dc59683e1193531de1e9969a95632ac463b8cbc97732ee42458bca9c4b1cb438f86b488a302d42284e1d8c9215b24facc35092227d270cd0a90d1642b2048c091239d35163a98d449bdf2ad41ec8a9e81670ff4059807d03e531ee1f18c7a94cf2bdc57d84ef148910ee533843a9bd72eb453184ef1761378e3a894f29b831d743014db58ce2) (q (ReplayFast.packedGroup 6 0x8fc9a18e750fe2574c3b18239058e42ea3b1c22512b61d8c4ac85a922411c563f182230aca089438a876b1e323c0c796823904ba096479b8f2b0b720e5449b87628ed71f8c11382230aca0894ae790530b7224dc7928763047242ec16388d7009e23ca3b1c90907ae24f238ac0f90446089411f93431cea1fc4ae990532a120f5c8f343bd834e1bcc1de83d30c76245a1dec6f30fc60a6c1118225217e41a43b18917125e05d40fd95cf04b2097479684010ff21fa41de82c3134a1c54065898125fa11bc7ce4763844a41a41139111044642fc3f1829b0aca0b0c37a95cf04b2097479691152242032c2dc928d1f3a19fc891802b0e7f0c2ca2e46f59262123c49446f3844e089407c93210daf258c35ec227044a03e499086bb92ca123c4b046b98cb60cca280c661024621ca193c53f0a7a264a0a6c0271a5103e607c814d034f25a44b9848f12dd03e607c8501029a1f8c14d8569044a0b0c2f58299013255140d38935124a24a4482845f0dad069e0a687e305360b0c11285690bd60a6404c95450196069c230814d2a8a26244b089811222149436b41a78d7a3d620b9c65f2c3903e628080f9029a1f8c14d82c3029a55142b482250132568207cc0f90a0205340b98977121a257c4b781a70a4225a20d3c14d12ee1cfc36087e3053608940d382990bb250cc45e87f726ae25b40c28531088a0b0a0d3c099272105ce07c8173123e26a40d38209126a1f8c1128299135a17c42ec8223135a520c97e90eb04ba42420d3c09911d905ce07c8741034e20043fd8787112205cc1938c3701061ae404c86bb052e1f8c473898101420814062846b0d7b088c9cb46bb8a261f8c00f8019003a145c104852112fe237c0c280a1018a013c696820b2e191ae648b85211221100e3f1829b05850c9eab3892e834f089c111840708064bac1008363125e555447e41738e8203e4280814d0fc60a6c11281730de6176414c8327034e245a193c3270c77246c2478910864f08942ec82990fc60a6c0d3c099058505ce11286c112c6242c869809902e3258424888da81f314040a687e30432064caa286b90dea07340ba817302e2257c49288cb12c64d2c29293110ffa20043fc87fb0fb61e7c3e38891034e1c5435e86bb054e0a9411c823d047609fc4a787c30f7e53bca79876310da0d8c49f82290c7603e419341a78e82089c11288dd0de2176431982990106069c07988588deb053428081932a8a1ae400f82230dea1fbc40088bd2696249c4af896f0f361b04a10873f03fa14943ce86f110be18cc2a5885110ce25049d98639061625443b5897490cf1f8c1138223066e53cc4a88239099243c2428c633044e03cc186833712811e6e112895f12de1b0439f941b12424e7237ac79f029a14040c995450d721bd44b7879b28351bd63cf8227044a4d2c3fd889110a2258c292941b1c42020c07982990bb21bd43198859866e24fc42c893b20dd214636b85250a4e26023b5cfe30ed604623cdc2250106434a36bd34b0ff622443a08175044a3994490938e8d73053428081932a8a259c36b8175029a25dc0fd89350fc60a6c11286b913521d349759311271e2004041879f0532176416189ad0be24bf42ce85a9268e26bc48184eb27b2266c4a586591d351ae64c886b913511b5e4d4852313111ae624489ac8a03053411382250dae0f241e38f1d0d7205bc0c1879b12ee24d44ae89a1123e0db44338851114e1402428c851100649f44d448678fc61e6c49a8f1d12ba08e40a6897706da089c11283c70306247c36b89a102de0eac11187ed0532020c43383dd1296229c4838de520bd241e7ff8227044a0eac1118907218225ac6fa49078aee4b4c3de88851b35229e28c89a890cf07ec1118225080242fc82c90f510024b4c2bb879f0f7a391c0d2479b844e08941e3818302de3c740a687e30f3625546c58239218a24341b68c3710ce0a5c1138225078e060c0a6890d07be241c36b88a70a6e089c1118225219e430482f90e11ffe16fc03686e929ce441c1978ffa90cf1b5c4338914986f08948694867922e145c433884b186d229e4538914a18b1f8c0a68227044a0f1c0c1879b12aa3c746c582390dae0f844b6851f218e4314869c7ed0531431614b8fff8dae089c111822520c6434c86291051bbe43f42e1806d29ce13247ff50c7829a0f844b985dd12d137d611182252182131c8634ddf8ad615a42b28d589b1725441f0890892ab249c1f089048f3705343f189550f3608e46ef4955844e08941e3818307921ae478e86d712a225546c589088f37088c82c822721963c740a68ddf0f360be41b3830b0612435c87b8ff707420e8c35494749bbf089c11283c703060f2435c86d7124e24b44828d8b83f6147c6c5892126d11e6e0a686d7044e08941e486b9078e060c111879b121a241c48a836d114e43c46fa896b8c66377a453c517122d1e6e1118225044e0f1c0f183c90e4e1ae436b814d0ad615a42b2879b114e23744b689691ab243ac22187b912d523760fd9368914f1b5c453479b8dae1e6c453c5250a3e26723cdc14d0dae089c11283c70bb20a64041816f0f3625b4424c7412e2d1e6e0a68227044a0f241e385d90532020c0f187270fc6362c46e879b0f8e212472888a712d611043dc48dd810605bc0d281a703ee237407988f701964b520a6c2c10299) (ReplayFast.packedGroup 6 0x9040be86c503fe567a150c7e30be20fd411c82a111ca2344475853d0d8a4f12150c7e3047217c446187cb059e1f8c2f883f50e86198c12082a3075e1c620b8c01900c21f8c1fa88e91262267c47f89591356028429e817d03fe1d841d68170824b03e405384031d7a0d8c3a8820f1afa1f8c1fa822704460a8409288e91262267c050853d02fa0d044ac886b1abe39d44cb89ab11fe13b409181ff009e4eea1a0c7e3044e00641118565058e08e482a831d063643547f9928d21a209a4a1c8f1a824b100c07c80a71d7a1d441078d7d05421f8c11380190446159409288d511ca1b1411588d9058e08e482a831d21aa4a3486885a904d223ac78d823f00c108ae05380f90ea2083c6be88e50a7a1f8c2f88ebd06c60fd4113822310d6357c73a88e311d6234427686610e8616a4ac94125814e03e4201820f0ea235f41508125045619fc3f882290e861f8c05085f107ea089c00c822310d639d41938061068207fc0d1892d125605f43628500868339d400f8019003a124c696422b84560b3e24989868457029c07c8751041e35f40928d5f0453254c2478956838f029c4998d5f124504963f180a10ad615942b48d5901f2029c75e8363058e0a8c0e38125024f24a4247892e824b0b1c3f183f5044e0864111822504724a1c6fd90bb20aa43343e487cd04ee09d41d8822b0452104c3f081d5068a049c09286670cca4a220e3c7e3014203e40538ebd06c6071c0ff82cf04724a1cb3f8342859f24cc11f88f08547198c1518241059d0a8e3f186c507660a8c49642cf8cc61d0c3f185f107ea21d43f387cf249a0b3624989288543235c4a481c98926250a0d1c04f0b523cda0b8c7e30446089411c804f1e31029e113822501f24c843f183f5044605c405381c903460b041508963122e24bc47383b1075a07e41eb82390142251c6fd89372686269c3b088fc8543068c16095d70b0e14ec0d182c10392029c0b88227044a03e499087e307ea259448d88e907620eb41eb80a1129224dc9a189ab0ec223fa0d1c1a3034d07260e481a3014e089c11280f92642258c48b895712de0f5c16689468393068c0538227044a03e499081c9054225944ac897307ae2524166c38d07790a860d1884d034607240538227044a03e499082c10542125446c42a18032088c73a8f2500c21fc424a88db11aa0f5c780838d11ad07261138223121a242448d8e751e4a0b044358749120a23bc48e88d31d6e244a0d1c0a7044e089407c932111c218ec113822501f24c8405388e107a61aea053c1a30392029c4ac848f12a5029e0e486bd0392161c29d81710fc60fd411382230be6432c1da82c7014e17b42f885f505420b341ff92eb1002075409487e30536263c4cb87d905850b3607c801912e625241608937268624c43f880612a11029e11382230be6432c1638171076e0ed43f181c90b0e14ec1fa80a7059a0a9c29f87cd0f9607541a08718859b07243f180a1059a0b3c24788e8859f0b0459b42cd92d20b0446f40a7844e088c2f990cb058e0b341678171076e0ed43f1827504ee072429d83f5044a1d3497586b90ff20284053886f0cbe199c371829921ea020c37a846b091e4e3c48d46f5844641642bb80f90db6086446692528dc7088c82c8219052e18ec7c9802b0dc62334a9f46e38446381405280f90a46123c87888e9129202bc73f46b9a5d64a8415345f383921f8c11c86f48b0f082410381fd121a0b04469453f8e9a1d143a48973135624dc4a441c98346255c0b887e3044e089407c932112c609d40e4853f04ee233c36d8223052e24bc11c90cb20b243d416782cd058e161c78f80cb2cd9161e2bb87e3047208641348027046a1ea43d687570f4e222405380330be6199c2ef92870f9e161a29fc7e304463e4c11c892e839303e43f1822301062604497823908da4ebc878852f1bbd068e0b88227044a03e499087e30d72068c4b78963122e07ec4d285f10e961b8c40088030392020c14c85d9125e4bf42ce85a9134e19c4b7641c99302089c111886b132a14fc0fd822501f24c844b181750fc60fd4b5c85130a3a2674365884f134e198443a83b721963e8414e829701f21f8c1fa822704461e7c0ea81a502361c520d1c1a3044e089407c9321039225840ba891083931dac0ba879a83471ae459b863b0fc605c43b192eb10021e7c3fc874d04460a7482c82272196072429d879d0a46123c98881a329e60c244a4479d844605c43f1829d1c0a089c86582a1013a21ac1fd822501f24c841fa829b003e15944b0897d076e21bc32f866106c258144c381e1025e0e4491288f9128603dc7fb476b844e089407c9321091e25923b1c6b90fc60a6c37a82c30a761ae4113822310d603e43f183f5166e082497587fd100222ac0ea811b06b20d841b1871d0e4a19c43f896cb0ec6144c38486330ed6148c3cdc48f12351dae4be8e01130d1d8e98894f300be0ea238ac3610a264e0235cc0191cea3c9416080610fe25424ad1892e877b03e411386b882e714ec3f183f5044e088c3a692eb10021fe40ea817310dd05c61de8171125e24c4160849511a905c61de8227044a03e49908019058205c44b18917134a1c541eb8947268624dc030876b134e1fc42d48f2e8e2b088c112958b217d05c61de8227044a03e499082c102e203e43f182270032088c112871500c2)))) (q (q (ReplayFast.packedGroup 6 0x22f6aa68dd290db275c4e7851713a121467278d57028636e23f3c145028e35023efc23725ea098c69c46d784021b5a153c5430fbe0a9c43688510fcd21b643687290e42144c38581df03ce35d2436c2a70fbe144c0f385430a8e219c22292a325ad17be2448cd2854f1f7c289872903be079c1538c810bde21b498381be8bdf1ca439081e725d20a4c38542a78fbe22f460f82a7119a2872153c54319be1b142a38ccd0a8a335c0f6872f057a0b046738bed194a2eb42f780a907a21d2c1bc97152a6e31643fc87c70fd20a9c9e79278919b1f7c2a388cb999a123467348bd8a26077c0f3954b2a7621b2453ccf919522aac1c18c109103328c28b8caa90df2ecc28b8baa90db1f7c2a1886719d6337c28f8b4290cf217c5a485171681217e28c852519c9216637a8c2490a312245a2851919c11f9e3ef85430a8e332c666851916791f7e3ef845f0fcd1f7ea9287de909b07b40ef854701e6212e0a28165158d1f9e3f3846d052e35fa06dc0310066036a41ec6f318711fc601987628fdf15c42b98df28fcf11ac22f8e988fbf150c2a392a708d611b46c847cf8e5a1c7c2fd85f70f3a1ac21dad33107691f36a8f8a4907aa292a3e5c6692b511f261c68ec32c420d7438d88228f8741e419090128e67005403d806102c21cca3dbc1151ad51e76326856c8f3756ac9e5476b8ed62b2c2748ac48ed713acaa7476389a6051406b84f3107a1d644148e228ec3185c2ba86e90b7e191444e87bd0fa22c2a3afc0b501724f8a2dac5b5026a138238cc6a91a791c560e188428deb307460f851b18611bce589851f18611b96b5f83608dc719bc35846d78246561a27fc51f09fd1a163428807241914f609081230a791af690081648087011c02146bb8b6e15b235cc7512a911a5e9c481ba8d034b3c93a42fd85fa116c2e8870a8ce7082c98681b88ccf0bd4180466586a619f232fd09d061a41ba31dd43f109d17d65df8489176913fe0bb84ff1096571a2f9c48d2b7116d626f93cb0ce60bca2d9c579062e099c34094c68b2316042d5887911021d64422841f090613c22c3c001001a03fa2bed4a9084515962b2858f0b1a012c010456b8682064229fc30f045d14f63db82448a77163c111844a8a6716d42a685b28a030094a7044db8b225c4a25cc6712b6111465448c22889748b42e984e6888f00b4a31441b8ad615a42b284da8807048c276815087e7089c1118391201d0ef6811825d1fc10ede82996cf1e0505461008150876b02946f682611ba90ece7c8825d1f650ec60f2906a875f089c1118db4868b0ffc74443438ea63a7a1a0c6cb2d1505c60b896d484331d1c10c433f830e1a5a19ec3911d490c9e1c986e4859f15cc22342cd8412106a163c1330ebd06260c484b884ef19acb8d42758bee114211dc0e30af908ae14d87e3265508a6861882084330e244e441a9840206a20e4c37b2b79071e1f195fe834f09a4afc417d87e64f920b9c13f280105c613296dc824b0f44b4240f982fe599a053c0b92cd5022611480f9014e05f40b893490132072405f86f3024a064c3f1856b044e007c111822502e642fc86590591f2643ac13b8275005602243bc87d1100e069c435822b09761fc487682d508960c2418590f11fee132c64441a782fa05c4092822302e6029c04c81c9275e254a0b9c0a702fa05c404c81c9024a08647c0909102e6118c4a94173844a049410c90690de6089c83783b7076a1f8c14e829f02fa05c484880a701323e040e381a708c62604104817284331f8c11d80a702fa026411282990bb203e40b893490392071c05f86f3024a064c2b58227003e0864111825904ba0b1c435822b09761fc4a43919922423ef420a80dd04ea00aca4b42c78fc625444ac82a38be24b22115c0a701f2089c111867106c214d48fa41c98de61f8c0e4827502fa02fc09280a7032603e411382230aca02641148239219641647c982c717d215cc2bc90f3251e43da114c127126107260e3817d0de6049405380f90fc60fd41138223044a42fc8888e2b04720cfc19e8927126254dc0b885f10e961fe49a4886f0d8a24b20e3c2c102fb05f407c80a708063af437981250fc6089c111893129ca25240e382a312b1071e0be89310806049405380190446357c73a87f1293905f63f1822b0142029c07c8403041e1d446be86f3024a0fd41138019044617c40e4833b10d6357c73a83270fe20184a84892d038e24ac478817d0d8a1d0c091866103fe21ca0e4c229014e03e420187510fc617c411580a11d7a1bcc09283f5059e14f40be86c50392539449b87df1266530c47841c983921bcc09287e3044e088c16390cb04720b32167c0a701f2100c10787511afa3af437981250fc6089c111892d29ca08e4911894484571bcc05380f90806083c3a88d7d11ca1b144748ebd024a1f8c113822311aa539411588d711b20a8e11c9222824b04940b880f9044a0b041139321034e1b5c1e881a3015e0a84151898f131a2612151d5c1130212244bd42a181621ee20d1c949128e123c4a1417181f2029c2b585690aca47c46ac85330889031602780c4824b0494113822501f24c8446d896509262582092c0f9014e100c75e83630ea2083c6be8019024a1f7ca2c893700c21fc40b882a111b223d449181a312b50a863f185f107ea0a8446a8933125a23c405087430cc6) (q (ReplayFast.packedGroup 6 0x71615381c501b213cc2a2872111d21cbc06d843d0d5a079c02f945f0aaa12f42a385432a4610e414a84631b06134c6bd41e789e61c84474872f01b610f435681030a8e28940f386891455079e15381c501b612f421c88e903ce3a2a279c4f30aab0a5c06c44f3854e071406d843d099235b425e8ea301ae040c4748ec70ae236246f38d1f1cc10f96344857109a6004466d40d981b2036c21e872111d21cbc35681030a8e0f943058edd0d12334420ed64325b50f9606c80db087a1c84474872f0d5a040c21c85450a8e2b4c67686891d163b746a68e9d29b6557ca9c81e789a63ac206cc0db087a040c06c843911d20a9c2a1854719ee3b1c73d8ea31d82104430a860b1a9a3a4cab294db08aa38c46c485bb03cd0a5606d804d2a66134c74641f1a8ee390a0f6c19717d1079ea3788852a01077e9a0802b28ed05362a285470ed503feabb8475244e202a06dc2a7038a131c06d8d570afe35a206dc72f029a0d8c39088e90d6207b40ef816b054e07142a2854703e20524a2f80db099203fc3d08ad081b705340f3826509e60a9c0e285792856003406d8033288e040c21b84c91b5907c6474814d03ce0994013836309e60a9c0e28ec70af208cc3d884c90f2221446dc85872855079e47e8d39004a379c0a6814909e6244c6f08d270f121e2c3ac86b7107e15541f2414d8aae13cc15381c503e215140ef854703ce379c6ab814d017e0344a6d84c71d263b1c2bc96c11c2a3b649968475087e0a5423082971d810a5627982a70a8e3064666956b193e0e6c98c414d9aae379c01384f30a86151c14a814d1b12030c20e8e932a4a115c7608063011651549a0441d81860a5427982a7038a151c2638a171d8e11d42bc96c11db105366ab8de7004e086c27982a7038a536c2638a2519ee3a4c2648ec71d46104c6dc85790c2a035c0a68ec11ba2107476c8e7b04b610dc11981030f5203643d3441d83da077c15381c509920594a6d8e931bce355c14a854708ea2adc50b804f2a7905362bc8413004e086c279814c852b009c10d84f3054e071451284c719ee3b1c7518579082a18543b18d8929b63a4c26484611b723b0406b814d852a398471885c300da226c3d4814d0f4e1d5c20e8ed88ec7150c2a3846f08c63b04a918e92851b1eac3ae94b483cf079c146857f9a7215e427982a7038a132425e8d351aa200b430a80d70ec6129c2698d490afe10dc08180d90d121f7c70b476389e60a9c0e28543106620a43c9889d24765b340c986db0a6d0a3615381c5098e35a20f3c557051a0a9c0e287e70992079c3b1878f054e07142a280ff15aa051442240ff89e60a9c0e284bd098e3ac46f98dcd01ae134c013814501fd1f9e2ab828d09e60a9c0e287e709da239c25e84c71d6237cc6e680d709a6009c07fc0ff1d921e2c35b88ea8fcf079c3b1878f054e07142a287e715a2051426482a7038a21162638dcc8fcf079c3b1878f0a8a151c2778ac50906517a3c7c1ed03be5b223b1c4f3054e07140f6854503be1d8a146c55703ce13cc15381c503da15140ef828d0ec7308caa18a88851b155c473828c8e530aa414c428d8e52244c0f3854503da077c0b2878f282a517c2a3843b04d2096c081828d263210dc7048d9d0066134c3b181450f43120c562478f89e636646f08025028a035c47187890f2220a445184a72a3a134c4868ddc8e53079c27982a7038a154445e86170c2a21344788145122a12f4146c84d11e205140138e110f424c6408182691c05079e27987290e42079c397878f0722211431987e70d5a154430988bd0c2e18542db884d11e2051448a891b1c7a384411394f5282e1aec00b828d05ed246e2a285432a9a12ec56c8dfc91e315142a18da0909b0a9c0e284c1065238f2422c2a7038a21342648d6d0d5237323f3c7e711ce21346cc47e78cfe13cc013862a8f1f19fc3c786a90fce10dc42288e7109a3732422c2a7038a211430a88e7097a21346d948458af2009c27982a7038a07b40ef8643113a228c3ac87910eea2114473816511e2554427981450b0e2a2c546849500a123c627988f1122f05146db48f189e615146d6803309a61084278848918591f9e47e84f303da077c2a380f3028a05945438add15151e3e390872f11d21ab23b9c0271c2d155e4788d411bae155c3f381e703e207b40ef8e4e8aaf009c27985570ee61e3c48994b11c99155e01382a7038a07c40f681df03ce23ac2ab803300a202fc7278a25097a134c7264915804e096c7414913854e12f40e2490d886e040a428c14910a1242e1c3969492131854a374907a6320d82482c4132ce1240e12d823091ff009c12d8e0e89e723a42798df31cde0c6c4738dcc89e723fc27948eb804e00c412d805489e7376c19088e71b510f961f288eb006610846b784f291ff0c7418f88fd91ce3662479c13f2dfd23c615381c509923692476c9bf137a13a44e1428d851a0f32475cde109a60f92474c2a7098e0712473c2a709920712472d5332a4a3a1a379c6f30a4a145c58848e39bc252c46cc48e189a6235470d944291bf1964358485183e207b40ef81e710a12376aa0845c91b715849a848d98a2e2bd246bc2b905852356269926c8a5714ac40848d3805618aa468c57906165b4245ec6150c2e22f46f048cfa8ae223a117c31d045e1ebc3d6887711122336322855b24ad) (ReplayFast.packedGroup 6 0xb6c6a84da9978a147457b4435802a10d2293c52715ed2eee9458bbb06f20e045594bbb9776308a09ac1351b51383e12c910a97770e2c1c38a82976b0ecc7bf440394ca2e6c5dd84031769382673e8b989c0b0fe40f94aed8caa5c8a1b8cafb15da0dc457849898ae62622701c35f1cf20d826fac5731be937f60f083511bf937d60138df49c03480c90083a69313098c4c44dfd874e08446ba4dfba0b63c2a24dc463093537d6134959488bb01f429c845c893711d424d8eaf28a537ce1c583851671379e21780209bc313bc90749a5aaee11d44d245c38b8601b423a92132aed377e04480209bbb11d4a768eaf093532e665c8aae9bb7428cb1d4dd798462a142778c1e9ba708940ab854303e6012c6e8c07b0041373652d8a6106fa29ba6e1d0a904d63c3a6dfcb8d174a0dc45ea4dbd85b60d826ddc7cd14b136e630f8629066d25e63168332924f513c49396b11555249e49389789b6f19e41ae4db58cf24d62682c1e903b6059a67ccd0519f136ce33c83609b5b175c2b64da9896213825ceca6109d62e726d2c6d50da21aea5fcc763251929e653c966f17f1347e3a1869a879f0f3c3688d1e9b431cb438f86b09b3b1634a2d4d99821e00826c8d5112885360e3928d829b175cd43564d898e6e12ea6c1c5d70cf135fe56f80f716c135f62cd856c983b005460e4d7b9f961a2c7e74bfb838a597a582c1c5160a2fb42938bfa9aeb24741274d6f841a06ea6b6c1451e9135ae33c84f29ad336140104d598ce20e449c64d578e9e1e3a6a9c12d009535461c793589a9b1c3c12a4d4986a613ca6a0d07f08ea420269dc5430e5d16d60e185b49a7303c40104d358b8e1b442b64d2d9b7a19dc2b649319c8224c4af490ac9a53122c64f4d27a3e601524dcc2031371347e36a856c8287050c77e81471ec10246a0780909a0b4b7c76f81471dd133e696f8ee499ef3ebc3448fb2924f249c1bb8c4c8cf319e433a856c946748040f948ed946623b2672c8410a72143a665d2a31995336e273936e99a717442794ccb8922569a62ec4c70d6530de35086a709e5307600d813c97fb18a48fc4be981124a6450b4acf959e2b2e0a48aca96bf01dc05e4b17962e2d7c8d5868d23392d7e345869323412d0610581b8966f5cd43574b17a2ae454c344914e95ab285c392938c95a3165c76541438292050c8234acf9dee051c7a94acb828640ba562cf3d2d52453a544c237014a18a41ab88510ad929261c48cae944b12f47a84257846e02940f9920304ad285e32b89cf8e9e1c1a4e4c2552712480c0f949bd8e9a06a24d7c1e303b606f24d6c7250e361aba4d5c1b5035e07ca4d4d6e10751269e1708020934b370c24d49a18d564c624cfc315288d267609e81f29337455c1909016932f0bb42b64995ae6a155a4c9cd87074d26460b081590f41263e0b0815903e526361908fc0931300c42c194ba930f582cab64319863242724c2d38903e525fe06680c703e525f601c95de92f725ec7c6856f1f1525ee2b985771fad25de972948c92eb078c0f480f092e70fe417087a1004125be900924692db4e240de496b898613824b4c07d03e5259eb9a8965815e155a4b1c2890bad25864208508926b24d4a42495f83361bb458b495d81ce04f24adc579005a54a24acc8891015255e4ab901d097a40824abc4c9098a45c24aac5770af241424a9d427291125460158d52929f139c153494b80fa01e43c54949a91a072c3bc4947a68234ec6e24945864246824a1c62905e5250639187310d6124fe420850e878b0f14147493d8d96064249dc06703bd24de9378935a66a4aaa499c47529f924c6720832106124502496c18b24d124ae3ae8532924305540ad87a11242026c0d58720925301f422d492786de0e2462e4925a84603420c6c01b031a48f4288465f9d9a197c7f1487f86d236fa369c44d0da621fc24047c985b61f22491c4e909de2b3a490c0890f42041404d491f84560ae248ec045008207ca48dc1e3254a47c42fb847e922703bc31794ea921b15c4903430d861a560247ec6cd0e1123c603d81f291d716a41c5869890ab1b041ed885491d3083c99948e788b2115c2e8850c917322e42f548e583e64e2445e40d981b223940a481451fc1239678381471ddd0366b5d8f0e8087036402148e381b24e8229dc0d90a75136e06c84da8e670364399444b81b2112a45ec0d9250102ce06c80b290cf036472e485181b2398a426c0d91d21211606c8e7e8fdf03645fe47e781b236ea3d2c0d90f491f7e06c925c8f430364acc462781b2189a30fc0d90c3d095e06c82568f270364b59478f81b2541a3c5c0d9247d1e2606c94288ec70364a95462981b218a23abc0d927ed1cde06c93fe8e5f03649d1472181b24a72387c0d925fd181e06c92668b0f0364387457f81b24ada2abc0d92575155606c922c8a8f0364912454581b248722a1c0d9243513ce06c873683e703640f9440583f60f4c2029324854f5cd4358429581b206ac94041e7801e001404541c596be219a0a6c60b2491040e1c4860681b700f49a740d98e4223a439780db01b210f435685d9087201342a2854309e6079c02f945f038a05342418d050206110c472410381b213cc2a2872111d21cbc06d843d0d5a079c02f945f038a053424281030fde151c2a1952308ea16443448e9c829b15142a3814d19e5))) (q (ReplayFast.packedGroup 6 0xde41b38a928b2717ac0b685931d814bfe190845095bb17342e8857f116d2a1e56e8a86a5fb0dfc1bc8aaa9d3b1d4474e4e37a9064bac71b4cdb8caa17aa669c5cd19a530862e685fb19b527664ec8b7d092a2dea465cc211195499eb119266a5eb38ec41052eb8caa520a951c5bf12ed333ea4c85ea98434a8c50f848b199d1a463488491091e278260ccc191842122460f49f1ab765ce44f8848913e54b961069332a5bf4ee42b99502985330d42418c289b9b2eec6e68ba3974639661c49608974739645d14d4d8f1e35325f5cbeb09d62fb296dc5f119654b4e23d847927e6076c0f49690a59f5b9c5d652bbab3a0e8295bc5d30b9e30da955c37514fd4a864dd8abf092a2af294ec3fb0ce221424f7cc2113de125460f50d38d4e434a7e2c46f08c23f12947c47b251e11fa64dcac71936569c9449678a52723b42498ad2a51f520cb298c2aa513120cb7444679f7a465423391a2966f1d3c59b52878e9e1c22940c679108935ae1fd8d6aa4e317ac29b85c70a7135a613b97328a7314e428780811ad1499e94984f2a0871d3c6c54fc99f92065c821525d815e59d2929c5e90cf2491e0578844a47f0efca5582f6a3e31bb40ce937e943749fc34e497192e229b48f88ba092e3286c4b8523d95c20dcc634479d8f3a368291dd3f32441232e4658a1ca45b060c76c471b8e4a1c6c3564b9b97365222913d1e113be5222912c47f24471cb490ec7270c6238ea5cdc9df2ac52e162b185b894cb29945c2836f1735486e2b995c4a4273cbcb7d4e9381120184749856c9d831d3c7604bb9844a03bca42828700411dae244876a93bb2d3c4e9848b16c10c964ee8bb913ba17cc192520f9c7611fa906cbaf13b612545d652078e4a1c9c2cd51f3968a2cf42448b42a3e30e245e84805968a329c673880519dd479e5a285a9168d45c616d83cb1c071c947015137a5961c3a0f8c02903e1448e5d88a6309da2ea2888c6791f9d441e5a28cef07c2329a882c5670bd5220e2d48b2e88073c644418402a1fb3214a6785a9172143c662a93caa02343c418d8303202143c689b8309206543b6b3180291f0d434e350885109cd43460ec81b8829b15bc0a641ed863607b23b9c2690ee51d8618387608ddf022437746078e3a181a45cc5c711713cde2bb834690bf148c42f4e478da23cda369c5f70da536563128d9491fb1d4447e471986561c62367c62d1c8d062636781888e1f08dc38750cf8b2e13ca7e1c4e92679104e2098fc2802315c4008406b843e01aa729ce532795040e27681028cf719ecad850cd841253523c9c5c50f25431e04493a6a18b5804a094d29941634a46524c4d97c62e6411c8c4c96ab2d8c5aa84ed14a5430e2768cf2a1833ebc231916496774fe459d85230a420e1457e50bf86360c7481350bb817a07ca4cbc187132d428e105931512dd32a6a9092aa9897312c654473380ee1cca809c07700f61e2a10cca6317322ec45d48af304322dda797d2711e5d3ffe7ff901307be0f845895075863a0c1c83a509186fe304a83cd06b155e304c1bf8b9ea0d741ac1bd837914d541ae545838516f5414e1ae9601240532e665c90529b6f36dc1118358a0d358e459c505f87122bc282dc45508ae158400a9296997332e41c2838b197d414e5cf8bcd071229aa809cc1307c62cd27ffcb6519820f7461c4ffb8a22130449f4fd786b20d7c11386789f9f58049af4fc18a2212f449f4fa18c4e138a7cec9951c3a25024cbc089132e0f327b0c0eb03e53b261c287cd1d913b2e765965a9e6f0b8c1e44f2f95560db454a4f258112508a790c01b0316562258dcb3906ea2c6a78dc10702cd3b2eb2b8eca9e333c6c78c4f1d9f62118c8b34ec9870a3b245544e4b9e3a392c60983d718e9392e72583dd18153c7659a8e4b16553c6eb4f83e107a62e5a78ccafd2d5e2bc2785c2e1078d31eea20902f212a0c2489949978512265c1e54c17982e301a092c12518f53bf6a448d81261d3ba690284e29dbf083429881be927711a449d4edd84062aaa76cc07b051d3b2e6398b3307b632aa764c3d31b752cee2908523167534b669684f29d8f01a47604ec3ae6a5bb2303c2230e4a19e43034ec1ae6a362c37b84f29d6f089c16e80209d6307ec2044eaf8472437a752d5ab10693a8e2148d549d3f196c1d44e9d8d9613ca74dc7270e1520d6b72883521fe096c8544e998e8e080409193609d2700f43364e919d223a4c84c82651ead3a4e133826b1e113a468a9907d04d23cf2737ce6f20fa416413090989cdf39bc133825921e53a3677b8ff704b63f8a745c10700413a260528d4304b637624aec1e112ba1fbc19b425f814a3a2412f82591a6d3a260528d3f04b63752743d08522f209a47a14e83805607c273fd47b046939f613282591e4139ee11b82510e1f02943874e79815602b49f1479b8f3621aa73ac2e305d20e82737d0d704ba454a732c089271206fa731c6791c05398629c850a9cbb425c7aa82692345393e0f080812405393603e899c95eb14542918af48a4f14842934e47878603ac17b4e41879a061c4a183c89c7b0fec901802103e603ac1b04e319f0211b484b4e2b8a7224a2054c0a928d9388e19b933305ed38867a2917f04d2421a70dca6b173e0dbc5c34e1594f632925cecb9d173d2f0e5e18a7109d62f3a4cec7211339384611c8e509aa3) (q (ReplayFast.packedGroup 6 0x28d26fed23723fa137c27085972b6504e63e2824f2b56094409c945a9ba3543c7874d7d81d60f3267ece3f212a0c4c856499b933641f2663d085229e0c748be42f59ec20bd2660d4270386277a64ed28b07023b0264dc9430386038c2674c878926123c4f94c7587ae0f8c64e4c279c7611e22c9cf1918ee164c2d4866c96935ad420496471a412ce628384ce94f759ec655486b98160f5461c473187a20f7c64346ad9b4a0f22336cb3918f20f6c6634545a7e60b0a08ec11d07f60e841d38659023a0fec1d387230e6210f435641f18cae1c6c50b4151990e32ac1e98b48823f31d41ec8cc0823b047464d8151074e0ea408f80cb019e016c9d7832b1c7210e41b182bd0a8a07c22c9cf1918ee16a4b4a41f190d60af4044829305f20324065843d0ca6196c9078b9b03e233f448c41f1a8be20140f890a9239e3f2c42391ba83e302fc30591bd1f9a411c855806703e1151606780c906a637f461381f28547467c305919c823f326c06582990872326c06580cf00b605441d383a9023a022415193af06560d8c15e93cb0a8a10f432d94830bd6487c67e804d14f6047a2a2c05b2dae4d442b093690bd50a8e92e882082a3326c02d80cf0192032c08e843906c61aa435086a71afa164c1128293256e4ebc32c83a1117a4f2c6e88c2703e60d4490184c300fe0a1cb2585450cda1c9c288865502a2344c6578ac7068a4fc41518c191c6e33920a8c11b0196013448c8ecb02a138de3059396927746547de893b2131164e64d80cb0532047435486a70d42326c02d80cf0192032c42892eb011219641d08e4f0b264ccc71e4d7d857a326e08e8439011249fc1618c9b074e38dc15582a9087a35f47008d869c6f022493f930505860ea419583a700c23804115803d26d9326e35080611936193431292ba9937018401e930504561aa404492e3186e0ae42e98e92823b10e464d811d27960e9a706cdaf123d32b62499678823b326c08e927f011210e4337869c941b32b42488483141932b66568a0e993710f421c811d0586326c1d3930524fe02240309203045600f46c38d7da5c60ae414286791af9326e08e8439193533fe42885ea99370b0c9f99305087a4dbc030822b007a0ae414982912442232c64d8918945b4d1c5168a3f091a33fa516c489092a28b26c4c1b3035a238a672c41319cd315e7388020960b123c944441389d63832151c537195e344c20982a308da11bc23191c0854714dc62b8bfb160a11ac7cc82a298af3f147e944138a6e104c7c4939117f5104e236846f2161047602d80cf01920224672841307520e843388dd1184e07cc901807f08260e8404480cf0192016c67283a90ce2374461380cb18ae0472613c1e106c20aa49359350823b016c67280c9019e022420983a11ba222f432f843908f6047406581f30276306448c8c2d1773123c2428c268c4f1ab431386ba92bb15e48eb4413819e0324672805b01124e8c010807b03e610e41b1895d074e374409d833700fe03cc064847b009a104a4aec0892746008403d81f3072225742a08bb9098a0cda672c11d1993032c14c4c8d8ac24c04a32411d80b6033c065811d18af1bbc568c4c9218d100e3ac8ed4823b0a4c21c811d074e4f2c2014a7b9d023b2a201c43d080514e67b784632055119e1f08c8c8807032421c811d0752497423f805b0112033c9d18021074e01342018467066e4e341a6834f118a2114a66446786c603cc209d37f195e591c3a58cec880703241d4925d08fe022406793a300420e9c0658363009a1d542f59483294e49c4428966119ca2b441a7833701e629ec67e811fa1de100a08ec0890192032c21c843d023a19bcb8c869d1c6e5ab208ec43d26de1c6c044805b019e0324065811d074222f43388d571c6e17ac93885390ace3624267411d8192016c21c843d057a022406780cb06c60be41c893a31c9a586c0108e71118a03249b7847f0112016c065943b0cda35a42f592710ace12ec26780f314f6315c2338e310ae6032c0268ac71a264ecc12e811f023a3e4c20990ea98af01345638c57276529ee63b965b038a32bc247956b2cb631dcb068a7b2d6a12243fe8ac719921e5c9584e4d81120e449d18e4d00414e769ce8c11161a0f8461253b3995e2b1c100943502954ebe37784cb218d4e9e4dd8a1d09d628627ccc25d0c163e629c8d3911f154e8e2a18f61066d4cce00d933303e54e8630b88d29d03596c2478c768cbf3a0432f539da73a32ac1f18b32a73b0f749da5397a02242629c8c60b1f192ce6b4a8b38a71b0b7cb43537f99fa32bc67a8ac6a6d31bf437b8d6aa6c317fcb28535f8bd61d544285359a3c211f20a8ccaf02a22b1a6e8c34d1ec237440f94aad955a13a455950d183c243429abc8410a19299670d8b890912299264dcc9b119515762ae95aaa5570fec7b093d09b071cb46c15293a526517a5b8cc232556308c5b8837714b54d2617a960b0fbd4d1e5218d230916340a99ec0211ec3039c7b0533586e631c20b6c6f70e1e05b2530c6710d590d9652e836514c135be0c28d6ea5570e2c9554d6f8a6235ba998d02321120c248974b8186fe2e02616cc35151a13ac61652fda5fa4cc2999c3610316558266dc85119b54cc6542838518214caeb2686251c0b03ac0738e0505e14c36669845a9d830d9c54d4b8ba5160da45c54a9386fe) (ReplayFast.packedGroup 6 0x3476070812498eb0b6c70183c897eb364c1d34a7d8a923ffa53ccceb0a3a347252aca5507c631d2449c661112528d653c8bf5146a29f25faca792cde2fd238ac71505e14b4ea4492d2a76b36941e54bf98dee2fe295ed2bd189542b6ad68ce69cef4ed40104a5594a6125452a4c7595c612545734b2f98ea2dac1ec8b2e94ef42b41eb967c860f41dc84c8307216d28f64e98a37146239dc5034a3589d213bc53b49fb93ca28d44fd8a2f1476281451e86c50e8617c49e352e7874e38041b04ed9837e4b9c76c4279875a09e2756d105294e3ab4b3a8480a95b025c01050bb812e42ea694c237014a34a2a48c34b292142ee10581050d79038608c952f01c20f1a7b3d105294e3d9a665c6790dc9289e23d847901725b6a48ec91d06a242ea465c8cb1996289aa55d733253218c2a54c5350381312e0f181db03712c3e7258c85189613a45878c7ea8bb0d341a783c3076207ca7b3d0d30cb937be6f78f66a75f0f8c9d75069ac5241a27b3c31d1de33d9c12d910a9bdf0c7465bc26904ba3ca260bd45d196e0c1ca14905504c641da554caa9213119966fe866495534254344909c87db37bc1e883df15510d1612e8ef0824b305c1f68345024933166628c14a94b56ac12782710082120260bc345182e0fb29d7c3d915dd4cb68fe8c55265932b61e381e1275d289e6568a27090a569aa4eca3f0926348a711c0f91c4520b605a882ca92f0e6c1615493869618c2a43cc1116660f5c639520d8d224832a40c49519b213ac55f547b85d24c82a3bd37d289a3a74214847908fe02d46154e79ad4608440688e7902c94df638f937ca3df32a493748e5811207048fa91ef283e09344724da995ea36a2976c71d25d951d60cb8fec939b12244e646e58dca0e8aa36d6f52a45518e3879732a8bb5b2c65b942a8313062417741b3a0ee41541318f04835b06cc0d681f291271d0c4498d1ea8b35a8c94f8c3b041a5c240f9525387f6494a902c081240918fe2bc863f04692ace5598ae907c2295aa2bc6892da551568fe82531ad5513e3b185b8a89b0224a21d2990e11510631693f4878707cc1e182f4a26f480c1b04d2da26e4a5a65bc303063a3cec1349144993332dc44a49078cf2241a649c0f71d1921ae1e88c92823f21ac08f83df07a23262098c13109c62a3e38e8d2c95032a0454783d5150521ae4358c1298731bd461c5435830a142aa17d493285d34b6392872d1a5950ce8fc82f30256059283ad075295950be1288d750d9e1c3a957c0ed255d50ae78b90b704c64192a14cf17060e3c12a10cfed063e42daa0dc6891f155056b058db8a82717a4a179368a803197c4f750e9a31a097487453ff8c9e1bdc26d9732a7ef1fcc1f551a187360e7408e51338f2617aa856cb6507b22caa66dc6a119b541d683a90b30606450a750d133215a0c1c75050ada2820c0c8565133a34244cc1859094969b27744e8848d1699302e61c8b1307b6302a494c5c91251381670282f2a7cb4fcc8fe8a1ca7b30e3c1c6811c93eb28748fe8ea693df27d44f74c87962a30f41ed8c0c93eb321c4fa53d1947a021c5b153cf870e295a6a8c2db1aa21c941e44be5994a2f945a153c58ba24a52433c1b5035e219a49ec2510e1e1b3449e52fb8ac2158c7058db4927b08dc0528251049e35d43878015002e24f2135c26504d642ba58dcb7315d60f4c5ba4673a5f619ca288c8410a210dc658d8370964714bc8f04b1b96360e1c1b68b22a7771a343498fd8a7734a6438353b5a402012a9d9c67926a54ebea7483c703c6159297dc09724024bea478c07711e14e8e07187dea01f1894807443584ea10d29c8d5d123121bac8c046d987821b624bcc97925694e362df9260a6ff01e422d4e4f86b60d6433c81e90b92393a9a3c1e91c9d36ee03c81f2997f4d1c65f8dbb155d32fe1c1837b197d4d1e6118c1307122a2a6ddc37d15c1327618f8dba96e312d4a404a5d94ba32745b85333a0fe419c82b85c32101236629288d895af2b5c57184e915d1269e98189a707914c06a658118a5d7193c2b652bb812e3f3a95bc7a101353e8603c80bc8a5336742b685291f4149862bb9261046933e67a583211de9050e67c81428cdb19b41c587cc99f311bc67c52b58666529419c4a5d94ba2dc2694c10b0b0d28365068d28a53b01247e752898cb23a5a22cd20f08b149c62df8eda9d2f29fc1b2944c9b771ba474b4ab5a8f608c23e6c7cd1b762ad41e98aa88cdb5a54336516da2d21a248b646d98ba61b6267ec67904924d4a663ccfd198d496609893cb28b60952225c225089547060ed92b4a37b3b947d982691efd43ae13190e4a12311bca64506b8c1614ca7e6c7630ad93e666e896c49d0f19e41af4a1d8bfe28726e1ce8714df370c1338a6e943b02ec15c46c7809e287235cc6c70d713e4eb0292ee9ebf172c3a99291253a49643f34ecbab5610fa760c6bb0b9e174c2aa4e938b5245fa688c55d087d33de50b87251da12ffe7b082f697170dd454b46479a4a13b46884641a90a133a2a8c6470aa219025c0ccf71f6d29be1328f5e94bb2e04537836b14b92e061c18b8a952741ac5cf436597020d9253fca9317fe2a0c1b68a7e97ff0e141b98bfe9cfb41ac8488aae9ba339f46e84e4dade2423271fce3b054122669a780171a6118462f882390c2222641a44e39a3fa56ccb8c4e378a3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19cc98a94030bff0174010412993de04a42ff808727ce0c049f7926f198e48dc9494607997e27b424888a68bff021c217c297295104a60438ebd0585021e0438293085e27bc0949105163217fc06f840d0cbe17acb3a8e41199517fe90688cb290652c451384391e0104a621789ef241a0a4c04382bb07ee1d442f48129081e5bf450a830103ae076437d92e9289e17fc7658f008bff0224982864105dd10be04383f7085e04a41c6840d294e44142f588510cfa232c21394b0885f022419c833301c651dc043840f03b24d0c199833901c60aec26486b925da0d7c98c930b1d950cfe5b1851d1a35092e54b84ed18c1074e9d78b9707ae2bf20c5d2e905ed021e14580870316232c18081d30eaa529c19c808905260b0c50e83fd0bfe092c56c894284970c043aa94a71511062e14580870315074e16181d305260a2c043833903160c0466388cb143a4a4ca2281c31bf9074e1618087051605a42f4833907fa0a4c0e98301119617fc50e88bb0c0e059c42281d725d253520e9c28b03170ce44f7408785861324043808905260a5c0c581d3220a17ac8f685c7243e0cfc21741d383161324043828b25da074ca9781190036414a0e9c5e9098a062c91b828b010e13247b582930112074c9d98db5170a51ec12388c9265e4fa41258cc7162e2f647259627063a2c3c8c191870b522bd2125cc23162e2c6c7258e932c4d062e145808709923dac14984c501122d640c5952f149d062e97686110212062c48f8301264252ac98c824b18462c5c9f18b1b1c96589c9978e9396223a4a7b5c4c90c220a2c6e6810904560a4c15c931913de45b49f44cfd8502382a5acc28b220a565c527c30113dd062e08482ef1ed64b440c5805d27c5021e14580890666038c04382df058610be971822b085e529c3aa85eb05262a24a32442fae664b8c1248293123d074e2f48cfd2e65021e16181152ade0a2c19980e301120ff426484c5010e529c88285eb26be0a4c2e3842e810f0ccc07182f90db64df41498297123e4c6498591fd1bfa021c6e181d2810f517c21d8ad311da46f40438a4f0b522d649d593d0949f3d1c8b9915f009e134c5274e07840e381a8f2d1e522a145b6663868d0d262c5c18790b696bb148c28a8b5c9fcf34d41e64f6bab2e4f349749104934f0c541878317206d10be17b867d2606269c2178df083a742147d7917d22de00ac0e94e8f8386133a6b5c2f3132e0bc2661d16d22c928f68c191770d1245fa4fdc30129d2049458b8c22928b08ac1614641998635aa0bec53902620c747f384631ed504c681f84631ef504a606f864113de197c1458a15119623940948393288a4a4a094c2c50df648349f488cb13de17a41fb80890bb20d8c1d282bb0386084c0988293128a10e40ac805d0a5e52940f983cd013a28f44fd81291a1a32545b08c6702ea07e40be4129892616a43a18bed19ae31643308128928b4b549aa83cd11fb3d8417748e5928a3a3caf58fea8c83037c472828b11fa0e343208336942b4bb43a883f71429239637d828b071a0e643a883f708160aeca27893d11964834472843924fe018401c928e91cb10fc41a84272525037e14580890992037c08b8113021a51dc10783f726fa1d4447e944d052e0e943ef88e494f358ac53c40df8516022420680df02124acca3bd483220a53b2959c4c907ee4bb450ad37d1d3a51343848a1528ee5c1a06fc28b081a13141fb80df290617aca5391051632214433292b3023254bc98290e993de483460bcc172d95037e145840d099213141fb85e925da4df474e944d21d204641d2952f0036037c982941f08b64c6468850e9898a1324976828b081a5134216870907ee4df474e85e908160e3450a845b2e0e005405a807d0fdd2856a6688ca885b10b426f4a099c8e0b84a7047eb942a1fac50483d313ad41a68348c22985f43a484746f38de630ba145c28b2a07520c161847d88fa232aa79c4290bf611e2a66c42908f152ee0c080809997332c17851eda20a382cb3a94830112049446594b113de53342138ea120ea47b4236945e9c83171c1fc921f19963902959c089021e53b2729c7b91195332e1fd834f10a10a2e14582c296232c447344a3da7d213a451e90ad092a286251ec48f092228f24a2d02f128a4252145c0890516332ca1f9286999717a4044828b2e6a0ff442285ff11950a2e14583a32a06022414994bb26fa17a4a798ccb2566394c49b84cea9e70e8c1a594008517540c044829329760cdc9be9509071e0a2c15c81e329e50a2e98c91fd087e133c01e94850c5e03bc366828aaa130cdc1d396e305ba247aa5dd37d098a52ec1d4815f02ba055c084891f263202caa5dd37d022a0ca408783a72976092448f55038e020ff437d944f0bd20a4ca8184392a0f4fcc4655503811210fca2a94f5943a232a588c5150a462c42a79d2e90c8153be4d7809aa9db538446554e5803603c425a845aa94b078c715847a9d4f47f475394a4944f11f4ad58a26a9c320b471d87b8a9b747ac01054d5a4de133aa66c75f0f7102ce21f80491a2256ac05993e2a98f0ad412754c38ebe11faa5dd2ed295518469be9674825304a430854b181124414a418c271195332e66583a2a93b53ac2b194f4a40f481c2b64481ad2212029ffc1e308fe11729e3d49d091e12445214e0387f20bba6c9c6fd27fd) (ReplayFast.packedGroup 6 0x1314264815f0212055c08a8cdf04220224a1185651cf20af414b935b0e1a2c4421f842b086202cc508942712c2382c2b39294962310dc025834b25dd02ce04480b3112a344a2b2c08919b60454262815f0212337c73c856501124d6c5888bb998322ee4614456599b6057c0448cdf021213242628e792846084414b935b0e1a1594588d223152d159675084c920ea1524262815f0212055c6898b1101122844a138a771d121e842b2896115ba4a52588c0890166305a28ecb110a3a39a2692ce470ad925769aa80d0846708ccb4e895c99e31184a294c3183e63d846dd463d81120f2c31e9206951342bc12c91028a3b2a2428e8c3099bf133466dc05f26aa08440b2812b025a0224665d35b01a12d765ae8ce293730b344dc81ff141d32ee5e58bad0bba2f3a646c1e901e220b261ccd89267d29ee93b834f13bd1cc63988a7a93730b344dc8aae9867045c04d44b1803612c477445b5a79616d2440d41b1f1d1bd644085210de926e610389b89287380c4a14bf991ce142a5b2c017152d149e2938c3896bf4d4497d943a89c34f5c2708cf08d7b017435e4b5b8a4a148c51149dd93ba5c624ebc9d1139614844eb4a8996222c4a527c01b132e0a3a42cd3891a711bd644085151975149e42c86f50a2a30ca18bc527062e2bf2508c85f038a2d0c5b2851b16b528261e394e924d11f360ae815702224ada35cd0f1087519f652993fd14ad199612882712596433a270d3d716d6148c69243178a462f3a15ac10d0b0d05f680993e282530ad45af409d9dee40cc1348fe2810f1f3402787ea80ab04a414b829301120c5c1fb840d010e02742618055071a194c32d85eb294e520c428867d09c2109c4654055862e04a404384c7099a130c206809d07ee0a4c0448f670bd21bdc5fc8d930c9e4bac21f817d074a284402e805529e6232a0bec3f701123d9c9b48e3b119502761fb8cda810f04a418b840d08160aec1fb8363052e0224043839b047e0e5433285e91b1616dc35d84371ca6513430086b90a6a14bcaf285cb08f602744f788e5241a28245278a891afe05f46734a8989225202527ca1f13a6270407b817c941309045048493092a2af466f8bed1686013c0bb83f501ee293a504d3a702fa123c4df80f713a119960948317010e0e541cd840d05760fdc1499105226659d42f58e411996529c12890e9087252c218bca0902520a4c04482c3099a130c18b865b0caa504c1d1431787fa4414a5396751ece434c19583170cca4d7a504c28b025111f684c88b3233104a623e8129052e0a4c08a83390662196432d8169011217aca53967529065a4c0b381db04260b0c3aa8c8d15120ae223ec47d02520a4c0448f5f0576021c329865b294e520c58c84cd06623d8c1288f9d1412232a7cec2f7260a3c049064f6381120b74a764f5f88fa021c094865b2a0511f604481291c4e16dc32c8da11282394c19c810f2e0a0ccc2f58f5f08f9394e2f4899488fb04a471382c3011216dc32c8da108fa17247ce948298a35a846284e1dacb612443f5426b84d63d8c1338f1092eb5cd435a85b7129d0c5e15c8975123d04a609480891c3a333c729840f07ee076c6c9864f062d394e1618e1d0252333c14980891c4653d270ec12901123f141fb87532522076c72985e90dee3874b9a87631c5d394eb3a94831ca53f1609486552a050c5e044920f11950c4e8f2831706260c3c8594fc38852483a7e0c079241d04a604481291f861d4c7e085e9054d3f060948fc30ea644146d097050f1e3f027e1c1290112540c2f4874f054d3f0657a89ee9ed72dcc5bf83d516e93b7e8198fe3200a3bdc7b785730abd13864ee84e09a1707048cd8fb9232e4644685902e9d97225c2b9947080ab51b47158e3b113e483c0f494e4801b1dd400680549d8f0b9ca6d4e9d8ae659942d84e93a68e4dc2711c64f0dee1bf4a31429583ca0a52117c6e9045d374e9f7861094f3022495e485f90be29e26ddc07b247d35f62358fc497474a2c5d14d35830a3b7a0a6c46f029902e605c939a8cef0104a63442d8cee10b25b8c53116e1346e1fb8e9c98c302649724c2b8e9e3b1a60ec15f1ba5272611189c8972f21047fd457d882215f25c3c8411f8125ce113897284af088c12b4a89844e2a2214ac1d7052908be2ba822e96c713b491442fd80ea0bf25acc2031f8502461b1809092db01744b64b4d984e11ec172882c961f1844a97830095eb1844acb830095b312345a84a978856227a527c1f72db24f7a0a7c38b029d271e4e38b2d092a2caa4eec1e103d248124e6c9dd169a12544e64a1593ee06740cd8f6c939b27744e68b4c94230bcc6be82f093ef405c8a881991f4d27b6071959728820bba4cdd34706b924a65e68b8706ee29aa45dd3591439229e4fb8a108d731324a2145cb81be307461540df925236ec6154087852e172c06f808702520a2c107838d1c4652a488246738ac619d4b0245cb8b9604a408b80868b970ce4094c087025219cc2f585cb0b8e4fd4b3a828b041e037c14b840d03724ae4a004587846e02942c3467393de021c09491050ce60c0470594a701120a4c69a93f4862f425c18b91a68ce718444f74641984a30441ea8c088c23184418cc9a70c820c647f1464186260c447f84611933642fc846831f1fc104a6043812901be10ba094c0870252022414b81130416)) (q (ReplayFast.packedGroup 6 0xc04133853f14b61eac3ae80550b620b0433f8ba28bb70a34022914520f6176c41887a90eb208b424694fa8c03182c8a3428d808a451483d828d1e76073c2edd5ab22750a36022914520f60a34898826700ce15cc9a88daf0af63e94aab87ab0eba16b42a6c69322810a360338045228a41ecad5913b039e3cec01e811d058201820e7c57304d20a344184067ab5644ec022914520f604fc0338f3b04464d44a1d85611b6a01641c982c281b715cc14695be80cf15cc13480331bf10116022858f039e0cca022d07b00ce3e9414b91470aee4d3c0208045005e036c79d858f04a24c64994878d072a4504161907b1c8a02fc4bf8295202a197c3b74067a69e011406d8f3b0b1e09441118e450a9a019c23791470b7222e43c686710afe26843c991330c02487425e944c8a9b4d3c022858f04a216e41c8878c839f505c98c4067a0f6009c0e791470a9a56ac033913b22620994af387b10eea176c8a0454d839e451c14d82a91eca444a033c0670586163c12883952631019e11182bd269e45042a6806700ca44f491391128a9b005c0178059017e020c83d802701161dec35b892500a208340a293bd2029073e041804d00aa30ec722907b0a9a099489880550ee245042f1802705260af4889934f291a00bc00b80410f121dec2a386b7039e40523b8c0bf00a91536061907b004e10dc89d803315d6014c2a6876d0ee21d643be842312a2022c239913d00c6542a575d63f20f52b4606192c12a8e49924c8c99124fd28167b38054811f01943df877d11124b8404783db068d1f063e083e307c22dd23e0caeb07be2bc21f4c7c10fe60fa24dcc42f2e0525b63038ebd085e5c0c32a8dcc92474aec8fa835e90cf026443346ef8206308a303c535085e5bda0b6c74f02da2cda271c20d00b61bba17ec2fd085f015404c8ad1085e0bf604497032166131c75482fd041625b493a42fda1665c0c85f84c7135e130c8ff8ea92702138c32a865b1d36026431986ff0c0e248c1489385119626e43dc875105f926e665f89b913de4fa4b238c8f0546203c502831b19ae528c55e4c8f9a1a32f4a7b8a3a940b0a8c2498a0492475c0c85f86550dfe325c26190b3098e3aa49c084e328be196c21c89af23fe193c5888291270a248c66a8c8e92470aec49146078dfe42fcb818c97087242cc26384c323fe3aa49c084e30caa196c04c863305224e146d682bb07524834303854904d536b685f97030132131c32d865521663aa49c089af192e193c58882c319ab3af410783a52b5638f2303c9ef27d2181c4538c7b2c8e4334166956b058a1fe43f48dad18fe33541e892789b5b123c2488515146d325e8599703217e131c4d784c323fe4e043278e9b0dfe022421f847f254e0a446d7859b253236b2647d45f124711441d4843b1d2209ac4918cb107a2323c64b84ed1545248e28a89232786384a85fd4a921671334b8150af841e0b0a6f3c4790f7210e49aa44b18d3a12c46f342cd859a102246bc29111ad3b3e38e8ece9f1f02247c750ab81125c9450b46ff8a6a1bfc04c809700aa10dcb818e9b098619548ff88b708b63f3623c88ca8dff14d4a5484cd087a1c3479c80548df31bfc37c861f1f993ce686384c91c81281650783d11409247648e8d74956b15dc55a4ce39e723ccc3748f3a933343dc82c830b219505ae4cc95db02d52f665ec86930d1a42da530c059075229841d0433f867e338a702d45d1c0941ce0e1942727a9242620a89089c7b1d5c71e4925887a24922fac5f51779404e1ca811c8f9f1f3c23f4ffb99a213bc5634fe780b22b1c1c28cae9f9358041ad8fc58c4a15b27ced2fd1732298c1bd8b769f1f5c944e7427f8b7e09fa7c0cda12bf93d9e02c8f63858204727afc37f280d3c96839934a9dbb3b74652820115793b761048edc9e37329455e837b183d3a6e38f8e9a9dd357dcb944df9804e37e205ec03901793886710963123612a0e0f18c8c86a70d4c1284129825207ca388c2630e2106fe5d0956b179506b65418a8b0402304a085c20d037e042c0d6498d9ede26347c04e799cf250347e44e79a05e3ee40cc919a9cd34be44ef85369c8f040c59f4e41841a30ec0dc413d9e2605147f64047808e04f2541c20304122a0a6ffc34b1c092d760908dfe867f2d7419f4ab180b22ac271ec2f506c11b6631486d909e538862c0858521fd04160828166835b3c940d64e038e3e1c9c3834db782563c6a676c1e32c6e5cda407d0a90c1642aa20ed51320e209a4131880f28550f1620e8cec87631b344e7407b80f60ec42e983c48f871f0c8a390b9061241426c4c2230092008266fd64119bd35260448fe684d709ac7104d3981124a64943456b9bc615aa695c2b11a91349660a93111869337eb0a8e3c99b759145b04c6b872631969a9871d252130a65448f0898330efc47e4b1fa43e3492588c72327512a26a148303063a3cea4b0d0111a564e5a4aed43f139d237609296ca91b71c7439295692701141e076807d0a0e237202fd20127c6059a02cc05f00b1084698e88db1b6d05ae544899880b32574108805902d604b4095808926b5257610880592d4605aa28fc693239902ce6358b1f0a3e319202cc95d0196257402c80b302260844377495d816602640598113042225722b2c5792c7d10c621890b50aea42da218c5730ae215bc85c40b399b6) (q (ReplayFast.packedGroup 6 0x130c26386970b2a416c5088e711e3a45fc8c081510c1659223bdc05b287a10f43a9854c82db0b040b6476f83ee581a362c6c5070a0e2c63c46c5954e0e1c54f416d80b205b42fac9711972123c47d416d81120d8c21e8e2706c610f435986331c4a4b640b68059019e032c15e805b01923a5c3d287c51aae1e3c01087390d8a130c21c859508fe133434b960d053247ac03f8125142217d468546b782d6344a2fac0590bea39f435b8ab1091e3e72362c363087a317235bc059070a0de454345f580b22e745e18a93080e1fec2fa889109d6439c534467385be19ca30ecfe71a2505b6149816d0c3a02241b18059019610f4a418e930caf389c74b461d81120d8c2f4874f12e905b604482bd06c610f49a8856102da17aa2f2c00b005e09f414d929686a71c9438e870f06a50d3e38e834f1285176e3a9839523bd13763b784dd07a60f5c55594cf00b2249c50541518bb6054432d86ce89bb533c1eb8aa100b2280c24a8be487af0f5c09f876f0d9e176c0a8808917221374a6883a70cae1d3c30e83d312ba216c2f480552e6a25941fe80a504722f7a26ecb910d9e0f5c1c88c8509ba2f943b783d30bca0f5c1b186cf0bb6054427786b7140602bca678489020631f43ec8c7e8d6f013c67a819b2ad513762ed81510d9e1adc05783d7072243f4a678c850bca0d8c26e46b7a99e1b3c1eb8391190a2e445058eb9091a3284a228c9e87af0f5c36286b687af1b3c2ed81510cb60f5a2f2c743299d0f5e3bd8c850ede07dc09f86cf0bb605440448ecf12a2533c3a188fb21fa0f5c36285e52b960d7c1638ca1026e48ac9ad804d2d4517963bd895121fa04fc47d94cf07ae1b146428743124a395c63983f10bca0af45f181390be2328433088712e5d1b163c6876e87af1dbc3c683d68bcb31cc2ed81510e1a1b142f249518ede25443c6c3d30f19254650594cf124f125465249258bb60544767843d26320d7c7e788b983b207a404a80d08f1b1e3450194cf092a32023c6c2bd0ef643f45c894cf190a31cc1c487470ede07dc5ef84090ffa1fe43f088ab0f8e4934b9794d10f8a31fa3bdc6cf0bb605440448cf70bd21e323b7c77b1396016452688b9167e176c0a8876f168e2f9427586cf0cae02bc034874f01122574a1f885b0bd230ac2bf894e9173176c0a8877b13961dbc5a38be50d9e533c05784892e522cf23b7cb330ef6272ca678059149a1dbc5a1478dae6a3b423bdcb33299e1b3c2ed81510f1a1dec5a1478d817e01543bed0ab03e11dee642876f149a1dce02c8771892a272a3b7c6cf0bb6054424a89cb015e12544e58489167a1f6472346cfa90e1b3c59383d116191b3e1e983dd18110f5ea6886b70c3a3214331813f124e2ccc63983d71822176c0a88be52dee144c87e8de08d6f015402c861d11f6176c0a8861d21fa01645558b3318e60f5c60880af190a533c3a184dd97ca122464f8821082e13743ec8ca08c3b2ccc63983d71822176c0a880890cae2f9430e8a17250e533c2f497350d6e125450546b7a4a6491c1fe8c4d014918762ed8151011250fa307c0830c0309cc14c45e58a5e328a2edc5db2cb22cca2edc3e10c39153696c8e251a990afe54784de8517178c4bf805906964bbc36782b1057e15fc1d340538b8e1552022d07b008a4354029914505163cec018854d1f4a15ee06181a68a9b41ec0299145008a435412e858305163cec14b8831228e1eac3ae94bc8a7f00c42b9949b0b06097458389150ee61ea43d5814524161d749ed85af1a02198c307957e851741ec29f802b1f4a0a2c14b9146851741ec29f802b1f4a00b480a80010516022402290d500a645142c1825d0ae6391430585af10f21d649059217053610e489d9577084644f4239807527da02f448d81b11a7514fe83d8053228a011486a825d0b0615ccabc8053228a182c8a38a0506022814898804521aa014c8a2858320f609742a68e168517011486a8053228a160c83d825d0ae602fc29f913b006a0a2c2bd85db112e1ea43d580cb0eb21d747d284232aee16bc239913d090a51e491091128bb70a2c83d802b01963e922bdc28b00a6451429f913b008a435483d825d01963e94ab89147140a0c0229fc439051741ec05f804521aa014c8a28f3b0062069a029c053086e44ea029c04521aa10f479d803120f6096c013828b228214fc029876d0eb22354262913e8a7f0a2c21e8f3b01863e942649143008a435483d825b004e0a5c8a38577052208c488991390f5a16fc376888908d61792145c437051644ec21e8f3b008a435401a9015228214043b687591daa11cc689428b808a435483d825b087a3cea022c28b228a011415e84372a0d0a3623a8cf08517011415e853f051a3cec02282a922260a6c83d88310f521ef415d828b04d216fc13d83ab22720ccc1808f6b13722c6a145d07b051a3cec1348027008a0aa4889829b057a0aec418828b0f52451c3de85bf04f644e43058ba107aa2ad2146c045057a0a3429fc055228d0a3602282bb057a00f41549113055e0a6c111907b1c8a0a34898826700c2019c7d2913906660c045048b1b012e082c9c48a32851b011415d82bd007a0aa4157829b0446391408e815902c207cc8898e452712019c95b8fa480cf54d43de888502990116022914500ce0a342ed8f3b26a215ec300907b0ae6281489891390666) (ReplayFast.packedGroup 6 0x5b421c90d88023004403e815102da032c21e80bf00b63e448719057219215cc015829321ae42f41d6806505ae07b486e84c51fe9016e008807d02a205b4065805b087a01340648bb51efe3e7c02c82c1052602247d38f9b14120eb41818b9514be2e3c5b9853d04024b0c19887fd01e64f72064c417002201f40b6843d017e0324897906d04ba0a4c3d2910f05ea5ada064c0110526105c0b680cf0192016c21e80bf0112052c8338e29223e44543d2830304ba0bd4741921b00c6065c01085432005052e20b815102da10f405f814b22a641f473785730f4a0bd4ae1414b806a104420b80bf075a07540a5808900fa090402d82bd058228245b683f50329052e065801100fa05440448e4f0bb205b402d804d0112016415e82c1141205340a58bdd14e62f6c10081532585052e11c829f187e2a4410092c319661ff42d487971892052c08d81232e32310a0a6cbe10472311a008c15102da0164065843d087200440a6916083ab019401480d5032e072ca4a419582da0164065804d172a2db452f8b8f053a14f410092c30ffa20043cb81d50296065407984e315dd05368bd90e51f6a4614a6e908b0ae61e94aab867f0f521d6493684d10875004621c807d02a205b406580cf0192016c21e8011029a44bc864912901b641b20a6c01108de088405f849d0822113c032814d21c6415c305856f0b023a0c015833f05964a8a0a6c065082200d40a690890056077c4a482c925450536305856f029a036c1da9084893b457c86c907f0c1615bc2c1825d28e2579a227c0bf089e02948719057217a437c30582251bba436c03f80210a861cdc7fa90dd0612251a227c0bf089e447c8449179044a12741859331099a461a24ece5503be4d0403187a900421d6439b88d522e5113e06d8dd5210a419c34b822500fe008439b88e12105036e12e9570802302fc7d78fa901b611ac7d884c70021036e7d9856f0c163e446bb89a51f560ed49248f9b044a01fc010854301b50ed62c18885111a221c3ac88250eba49b4aae849c867f16fc92a924884eb182c844407d887205b406580cf0192016c03e85af04ea0a4c6ed427580fa05440b680cb019e032402d843d017e09d41da80c9019e16bc065843d017e113c871915f230a45a4abb833f0a564222227c0c9019e16bcb2580cb087a02fc227916122d611d419f8ba6889f032406785af019610f405f833f089d16be113948b00fe4cf2227c56f0d2e00acaf39571121e45621dac2271f663ea46bb8fb51f22182c7b089a5004201fc7d5433f844e0ed45da8f610042018c03f94dd067e1a5c844433f8056022c3bc87830eb2223c19f90e322be55dc8b4433f84ba51fc86d4275852601f60a8816d0196016c21e8cc904ea0cfc03e8bb4867f33240b6815104ea10f402c82c5044e03240268baf14c60b045cc92c304021ff43cb87e1067e537c7568d12867f298c5d88d011706572c891934d175101f621e8227019e03241da8f6100420cfc99990890b92520c03e82c105fa4ba476190fd20f90cfe1138f610042018c21e8059017e00ac19f90e321b2437c2c0808b1d061de417c87590b6a113c86e84d3083e11d486d948300fa2674719945e889f016426186b328bd0cfe0158059017e097488f915f22f2170c04591690ef21724a41875924da3b0c97b4275819605b46648227019e032402d833f1aee3d84010816d00b2032c6bb843d02a22ed406780c91f5e344cb25847f04ea113c71295f70d72172a19fc227199210f4065816d08da0cfc35b85ae8f4b00ac12e92de8b5f43048bb85c92906131c59b85ae8d6f10f40a8822701921e9431284c7241e1ada3d2c05902a210f435985af02d6344c21d8769abee1f622d7c4c906720d563088c22867f11b4231805902da10f433f835505ea39548b4917f098e13242e4948322f212f48c39023057e586497f42f5887a05b4236835502a20cfc12e82f486ab16bc842433fa1c2131c60242f582da11b417a843d009a160c19f88110eb21da43d98879048a198c1aa85af0ae6555a2d7d087098e2f621aac16d06aa168caab908486ab016453685af058215c45d0820129ad0cfe33f80591daa49b424284d114da56bc1608e9917410bd68ae84c722c61a248ad401188de11ac7d98fa91f5e3edc7d88011097a3eb206dcbb51efe036c7b6415180b6032406780cb287a0af4a1d93510ac6054417a83552dae56ac23f8597067d0bd61118f6110b6315c17a433f8532088c4cd94831c460c045dc4151819e0af4a1d943d0192016c0a8885b1249054602c80cf01960af49a8859700b650ec862943d06aa088c9a388c5019252ecb3095ab27960b040a896d702da10f414c94a71c4621143d28f1d067e330c2318b8086ab033c15e9351287650f4064805b24d607cc1aa8871124b0cc4266833290e3249402c80cf01960af4a1d8223019250f402d935124d607cc901807f050e04ec1aa8293058205440b6843d10e234b499b8d3513f5249602c80cf01960af4a1d8223019250f402d935124d607cc901807f050e04ec14982c102a205b43aa887185fa376c3d2485b84463d841aa896900411e96a2f84dd229d1e3649692e88ef709542b18bfe8d2f422c7bf907f2102182c6ee4151857a1dec02d822302da032c06780c9087a50ec9a895ab0f4a158c7e180210d66537c96c84cd294e)))) (q (q (ReplayFast.packedGroup 6 0xb0c05f963f0bb210f477f80131ef6072c0609007291240fa169c5d91fe2255421e8eff0b1e09441a5934f005e56ac81d822305a61c9c2dc834320920b0c05f963f002630ec9da42d39b920b4a20fc0592a590d1e6e4828d85620a34169c58f044616e46d2857e851b0aa480382b105363724139828d1ef60aa4803843d1dfe0af402a92dd20a10a3621e8eff1fe2009c766829720a225542df8235257e09ea139c34b2a2e005c4d087e6839710f477f92dd08de030c9608f650ef20a6c7f887bd0756019421e8eff004616fc12d81df20020be42c79491008a56ac2f282c9207610440e54129875a40da054c46f005611d481f84730822105c10d8dc90b3a1604a82860b01b610fc133808920020044813803d02f601843ae816102b216ac34786830252540444287bd0f4e09cc803953525c21b0c0544273807a01840b087332d2e0aa42ea93ff123904a66e485bb0b7e1174094900682f700f4044802b1b921eac44382352492178480385bb0e660aa4147802128760b9c32f41798b0220243ae881f083e16ac2748496818316f40608eff087a413caba9500818300ac06189328027096c800895502f6413c0198411004e086c6e482910a9e401c16985bb0ace2b74060903f046a01b423a881905f211241d58d9f103601141648012818341444aa817b209e1ec43c087a9100e096c8008dc904e64b047bd854f15ba0a3481f406ba0a225540198411004e0d8c6e58dc7248a096c2c288ff046205e40ff853d0f52028414890070b7e030403593b082f70d8c0a0c2690066009c6fc82312c7e05ec0e781ff0f521d0ca518826818300cc013836312aa41446fc82312c7e07fc3d487ab0eb21d74060904f296a05eca258609294503064aa802720a208c43d68889006616fc20887a900d61d64b1f8df9028207fc6e58dc715a203047bd82d31db60d1c3068605091a108481b84d70dc221ca169c95520a211ac230904d05a640fa252c14904ca37e2169c4bd208201d421e8eff0066372456e9295250a11cc27c8531094a4fb416980dd04b6011414590008a9f4c642c782230d56153c128941706960e5414b82c3013240dc9dc86ad0249153e11186bb0c261aacb9a8ff1087a3bfc013858f200e3724158857f0c4e18a44209041008a0374942904120923bfc10f903f0aba01b42a7903a8b5f15cc305846f24321a1a2bdc573004e098c01881a70b5e55ca20cd001006210642bd8f7a883340041318583052e414420c94bc8b5f1eac2498dc08313070c38a8843031114ae1f68a808a37160c76544e58a4a38da271d05f15f50dde2718a71171a0ddc5ea44e389c64cd457444e387160dd454e449d870e0db46384433899a1cac1fc872307ee51cc05f809901960a5c38384331d12113e74084dc886702941fc83f71e3239ac6a18dd9006215921dac01100a90bd69c8915722a21b9c8aa42eb84c61ed4a7842d7811242ea165c05908650a7e10580891682500c2ff92d482ff082c04481bd03824b54038817f0bfd0a7602c88ca8457082c02c808907f2060c0898e95053a0b2c14f8165109a059c3908da50b6e15fc4cb822b004220b4399960b1e410a7e089829e8597044c105839d02ce0a7e1058089262a480214ec20b0226060c0dc829d0e364c1a14ec20b0306044c34a421d843a2f3c28d8bac843b14544374219855a06820eac21928be3e620a9cf4b06163cc20a6c29700b210bc2f482c10b3a03242ec8011029a0d8c21b82bd18765a8cb06829325d20224976937d09ca20840a997330d76163ca9683a706c20754194821d15a628d42f88cb3195d087673c81ed99b6120c2478b4e83ab1374a2f8be71a25054e2b18d39170905360a6874f01924df404485e900220a4c98c8b8502a605447438c3b10424ba46e992b51771054600896a2829b032404485e900225134384858f0d9a05442b1808912f205340588fc282a35a8c74340c982a203240ea8237014a1bec380870f01120164a2786a305825ccc92383a1097a524a0eac70102a2032404485e912ea4c620a8c0c901121c0437d80110bd2515421f414d9ba62ee2064c701011217a40648975029a1bec14b80112966513c21f40c98a6a0164160960d0bd2053404487010a5e1bec28985d900220d8c26484bd02a2167414982bd052e52cc61d96a323ba513c3b180c9057e3524b20857f0d461aec1d085ed034252ac17584732c960084220806303aa23940f68195043a4b3c2478ab1080220043fb8b9527d62f1a10ece8d28d20c848478f0920b2424c20880331daa087406b875a83db583472581ed19662f2c6bf8e8c83db2e7c59a8c93155d07560ea8c351826392c96441d580b206540ea8c2d1a49075624792c91821065636e86ce82a317a416080890e0201645308d8b24a60e9a0a6c14d2bf613240a6808902a2054e2c68f810b72250472941518e0205340a9801129be0544213816d9e02344a0a9c2152521054602c8f010c222de452d8b7b16fa1bbc5ba414d8df61c040a6815109b61324064c08901925cca0a8c05907ee0fec1d384372891053638082c1086e2982008c0591ec600420a5c8811f0d03260578db880fb022431d405b8c523812008c16d019610f403e801100b610e48af91291f5241fc8ad802b04ba03248b184c722ba11b42a48bac819f00aca4640c98616515a02dc01102a2) (q (ReplayFast.packedGroup 6 0x285c04c8e891d020f5a0f2c163014a096c21b81ef0e6a11fc689416382c60be444680ff08660ff4a0881e5014a0fec1fb9473017e01641d3867f2da63b4cb5e8d5c83cb0ff407f888d0e46058c17c8433014a0fe40ee81e507ee0ce412f83310c661a5478c82c51b4e399c29f8d4282c7223407f80a5046e1cd40f783f70e46058c06588d68e471cac391955b1621058e07f843303d607741fd83f71132058c12f94731d2e02641698e48913303fc05282370e6a07bc1fb88d700b25362446c29701fd222e2bb891486cb0fec1fb836481ff03fc02694b2910315dc25243fd802251ca07fc0ff087252ca07fc73503de11fc07f87831a5d03fe0f7873508fe0fe41fe888129120a4c3c180a51a8e352c07f8d629103220494f888380aa0a62440c1ef0e6a11fc3c142c992ee0b244a4487382be0472438ccd7145e121c679486f88fe273242dc58f1f250ef61de8ff4909b1d2c7584845807a210e0089438904f16d48f74195832a392a40dc82d08f51fde3fb90351ef20674825450180621404344881a903f047420588e290374bcc40d481d80b229b240dc2631219204e274960e9023182c96b47f78fee066c0cb8fd28fef3efc0cc91a48fcf2d441ea8b288f830fec5fa47b5911615420fdc1fb29a51e363748575119905062b781408f0700444654779802201820c3c18719591db6577888316591d6e2a48cea8e6f1ef43e8861716151c5621b90288e1f0d446ba470b8caa2572384c0890a6e50fc32a80c9139d1bee3e387dd2499024e04981ab240625fa377c39126e11b8604c8e408dbb158caf682548d9f15b494c88510e151b0e43b91d88d7311bc7c5846b1fa21ae42358fd10d861b747bb86cf11411b7623584c91fa11b3e2bb868f1f951b0e2638fd88d7312f47e3400d805a256ca23800d0f611ab62bb86ac88871d6441484210886128a35bc1e103b207a47b0834d25d20bba34bc4610d2d1ab634788a08d2f11ac8df8697099240f234bd1bb08c211ac8df84c7238612f48dc919501ae185418f9243113a228c4148791094e48e42698f5d087246ba347c7af10ee1ec401683210c2a546cabe423b84762ff2343c0890f1908662e7821881931c0c0644685842631aa33ac6752cd1006600c8a9687871cac1e1468388e247c231dc43312410a560f18294869f1cb41a74627808236aa306c36312d9061e0c38f0a8c1303ac6dd42098412583402c8e068bcb354463a45cb99325b2a2d7c33d22e1166693e8b488b0b2264977455d82ba30722a7c227169914f6111932c89f7088ca2a44d787fe3b2224bc08927690f0e31683c288bb02249dc445b81121ab222ac7310c81106638190308807044c4b743e587ca424a1dcd2f30a010d1e22d8fc108a90d0e02c83a085a71f045d28b7f07ba2bf2146ca1513ee3ec40cb902083ab0894a1394891cc105ee5248cd08253015416080c10252053602c814d0d523a7a094c0c100aa016421782c1002217a414982bd01123b0c1d483a72e02137421f95ab18aa5b2c0bd40c1818204a20bdcb99175e298c5d88bad02062ea2094c05500b20b0409482bd052e10bc00894df02f62e645798bad1bd655ac8a7819d1f5d05ee7808dc30272517a094cf9d11f6356490940c18112015414b80112d46015421b8059085e0b04008814d0182196c32a896b03a9030602a8e23029902a62db896680d701ac3a5874119dd01ae653873d1955004e054843d1dfe10dc81d8033025203040358013052e40047f88f7b018649943b6920b048a015419d963d00b20b049bc406b818204a4054843d1dfe10dc81d8033002640047f8806b12aa0ee47bd40c1825202a421e8eff086e40ec0199049204e05247f880c112aa37e2060c0c1015210dc81d8129087a3bfc7f8803301861844b1e4129815210f477f817b015210f40944273804e08c492287a9091a100a067d4531026033a09ad2831aa904c627d84650d0902a60548f7b209e04c477f8ff10ae6372421c801120764124044805520a2182c0a0903f27da246c148900704e611ac82681b50e422074824903b097a04d482084d304f328c42488d0c84e715cc3059249110e05e40d6c47311950506305847508c2554c0bc88868153413c0988eff076a4144305846f1fe215cc21c80112076412405495708263413c7f88419044606b47bd827320a205041b18131207e1724a418b370c220ce46118693209104c6139905102620a4c80341318882413c7f888310f621e040d68f7b018604c406741419fe2409c20c8573052620c481b90070f5201943de8279028240ea13cd5ab25520a6c13c804484e7413c0d68f7b1fe2073e134883103971eac3ae85ae835b413c0d682970c1641420d6d04f039640ec0d68dc9052e0a4482890071fe216fc20c82691db61664024846108d640fc826807527da06d4ad582af139106b615e81ac8397413c0e78ff0835b3fc4ad5841882f7409c1328ff082533bfc009900104b63fc2060c2971ef502a606d80a904ce40040bc817b204d004e0d6858f04a20d2c022801320a20a4c0608129200d06b66e482b10552401c06083ab04e604a402240c19b920304828805500b20a3498c858f044616741b18251282e0d2c1ca82930cbe1ab46068c07035a4b6c5eb40c1868e004e16985d91fe2255421e8eff269e00bcad5903b0b1e09442dc83952092) (ReplayFast.packedGroup 6 0x505244cc069226514a60348528911b01a467f485180d2326a225c0690895212e034930c8fdf01a47b047df80d24d223e0c06924cd1e860348cd28abb01a42ae479d80d236e23c9c069186d1e2e0348d748f1301a44ca476380d225fa021c06900851cfe03488e28a7701a429d44db80d2136a399c0690e651cd603488bc8e5f01a4428472b80d21fba391c0690fbd1c8603487a08c3f01a430f471580d21e4a381c0690f151b4603487888d8f01a43b1462980d218a2328c0690e5d18ae03487208aff01a42bf455780d2155a2aac0690aa9150e034854289e701a427941f380d207ca2a3c011267d14fe008930a89f73aec27d4539a7c212b497842b780d20adc29d453380d2089476044a580d223c41474487ab565b6c41044818bf21e72219d111117d0d3e034899101350ab603480e3065210cc355822505220ab41a785cf04321aec416848103c207642a384c91db1120603485cf090e1204618448780d20ca40eb840b02ba0b0c73a92332af60a3a1a7c0690d560ca42bf93a30d9a0d3a240c34d06965754b48434f80d20ca4071834f04764e8c53d86d8886701a419480e3069e08942408433069a121c1568b85116e382c1e083bf09e607cc41681a0890f0ca420f840d170a33f41614481881605741d442ad80d20a0415693a288672e148fc4419840607dc5a143fda5d61c321fdc6510ad90fe6034820b13090fdea44848085f731dc3f5849309b90b6604490a284e74e2434a4265806e2d9a029c0690e06014a129c303249d027604e8273144e0bac465409d80d2027481982730b1e099412990351fc615dc175843727da10f48148ef7205e00cc25290170bc649d416c90310c4e26aa16cc46b0a922af4164c6c7175909ce04e903304ca094c81a8fe30aee3fdc21e8ef71d1a009c018843720520a4480285bf046258fc13987a91db61d642438ed484cb02748198f6f04ca10f477b4265813a40cc38a8fe304a640d416c95e704ca405c0268e8d2682027481982c905f64012164c0330822030c129903508de3f8c16c95e704ca405c9a082f9009a3a3401585bf25ba3d9416483ab0536524480542fb8b1e0aa4977834b251a197a16cc04d04a640d47f1802b013a40cc2bb87a90f621f443c0846f0186243c92d92c103ce40ac00590052c7e3a3417d858f05524c3c97794890c260cec1a583ab05b2402a04ecfe307ee3bdc418859d07ee027412990351fc60fe4818846b0c1615dc3d687ab11121d7492494bf0c06401481484f71fed0fe67f183f71dee009c2ce809d05d6094c81a80890c160fe481584bd07f611bc7b793ed00ea131c0d780132ae654142bd87ab20523fdc3ae91fd1b1214cc90180f10d164aa480b43fb84a640d4305859d07ee027477b8fe305d6276c0618f6f052249c480243f984a640d4305859d07ee027477b8fe30b7a118476d43f7887240bc12990350c163f8c2bb82eb205216041fb94bf0b5609743448ff7002600f4263806124b240c4261846b0a9240b42698cd687ef16042088253206a182c7f1857710f221f444483f7200a4924a37846b2062131c25e8f2300250fde034887d11120fe480b8fe305d6094c81a808907ee09743998ff7055200f49a8943b004251fc2b0926b06960d44a72902a87ef3f8c12990352ae20fda1fccfe304a640d413386932ae23dbc1fc8253206a3f8c13394bf10fa22242c0860b0aee492474e846b0632131c81843f9852240121fbc2911edd0d96044856d051e1b4452742fb809a0bac80b816904ca2b2c4d842eb85d640cc21b82eb206610f477b90290066094c7f182fb057a3dbc81a8577017e4914b1f8ff704ca163c98c92ef202e19fc1a5928d2016197c9d0801285f701a41759033087a3bdc0138253206a15dc05f902f086e49148148ff70066163c98c84a50cfe405c145928d20161cfc00942eb85d6004477b42eb85d6013412990350c16167404e8bae85d7094c81a82eb08de3dba175c253206a167417582bd019656ac7f1809d1dee40a4013950485d73fdc0658fe30af63bda129c06905d640cc7f183b51dee20c43d5875d0f621dd43d48759013a15cc14b8f6f00560a4c0448edf298a11b429c857b205240c42e48ff723fa094c940948285d701a4044843d052e3f8c77b84371ede4774814902f01860bac0198013295e405c3c98055057a1594746858f26324bbc2b6867f0696184c32f862a85d710f404180551876390417540cf88ea033a175c06901120bac818841900a72c2458c967500a50bae289846d02522844a4194a7127d097e18782fb06223f7a0f7d62f07fe4e742478ffe83d72f6470c908483bb160c175416380d21c9c09281dd079a078c0f083c90e3e1cb467f8589273a022421e8997086e0a64038809b004201649de804b0516058a0eec281051206820b1c05917722b1c65781ed01ee0f741bd901681ff1a2c009400d86420032052c46f24c101a60f5873503de077407f843302c6365c1fe8d37014a10dc23f884b00d107960a28ac6814b03fc0b183fd1a6e02946f6826308660fe41fb82971bb21c8c78c86e128e5058e07f8433014a07ac0ee8163087a05940f282f904be096c1b294d91b460c6c724425f9a660c6c6a141e582c610f40f2888d01fe10cc69981dd03d6059403481ef0e6a10dc23f872b07f20fdc4658ac71772051c69f87c11a26))) (q (ReplayFast.packedGroup 6 0x1ea43d888290eea1e04412925b0006079c005828d097a407491091e108e613e480f80511ac21262129c577004622c492582531fea004c804858f1f89118e060902509f6408c061802329fa11d421b90188183405c1499003093613ec8118fe101860134041843700aa40641608c3b1c82033c80d948301824ba4247846d1c96586481040cf88c6033a24dc4fb204610dc80c80c3009a020c1499003202e126c80d948301820bf4236805520420b0461d961925d2589a27dc4fb0186008c7f082691bea262480c8ff52b560af44f044fb8186182c8128fe10abe406ca4185c9018211b42bd822d20423fd480c870109f5157e7f082690ae6118c2af876691870a6c9084683a04a408423588c31dea1a0c7b682911fc2400c80b802704d216fc3768954918716740ea46838c16030c341901689e71bf427947678526400a1dec2912005075681184392032407c00890251186050480d88ff1eda407c008901920463f8444187672ae248848f08013077a4fcc263803d0986075247fd02305224fb4801896b0b7e36bc1de9362918711ac81084c70ece004a458c577120521a610793c08f97167480f87678c66184419c863320461acca2844a18ece12821a4c23911861c5c1a447738d3e1e844bc47718ee2269c67c47719e0e51f47774743857a4fb2382c0c30aee555cb1f87b1001652da2e8cc511c35152e21793808a731d3c32a943f052e1c1226cd28309b216dc6aa44d99d4610fa20cd4451ce507160e28b3f082e10642748b4288332d1420c89cb092a2d0a20ccb450832105c0e28b3f0cc219fc57991e71a3e22c4401853908323b8496184d9139510662a584191639152e20b837515e5106620c8b33082e152c5268af307022c3408a886a8a97272420b4419935a105a090c38b0cc6397c09082392b9107165a28b430ee2071438f87d903d9071657981ed2e422c0c3ec87270bda02c49918427082e01645268b4309de10645a28743002219fc8f3838b0a96583c28982c116660714ac2863319661764382454b816201645268b45082e217443486fb10062c74b8f813b28162ccc10a92ad03e608a40c792ae882f2d1c5a184170a96275c526453985822cca20bc9ab1396105c26cc0591499105e57989ab13961dcc00881ed168e244420b86a70d5210fc2158429106a4a5c8fe8a2709ce174447f441796861dcc1b189cd166607b4ab589ab13962d1c4888417167e19bca229729068602bc29c44179356272c5a1877306c6273459981ed01622d1496187fd106e1e5cab58513168e244409192b101e6133c24f84d90f96105c58e920f072218bc4988b0c8ee72d145a189db092a1dcc4e549db8a9629345a18b4713af24442758b3f1dd207b229cc513142214e4256842d10811dce4e68b330a9629343b98b1d06de00445798dc3057a4bbc7578b02939b27344d5c9ab16851dce3b98b470ce22d145a1891103da12544e5801115e60af46e185b72c0a273cad58f98939f02c4410920f0c4a36823b9cb430a9629342758b3f288a07b22a5cb430ee62d120e2c20107125ad44008865168613bc244854b038a040c59e8b3f084e12b46b249cd8582272a4e4c38b15e526b61c38af2935712545a249a5aaea554a473cd09230d237e130906490d7084c0978d728a03098c2804765915a1d9467846f58e3e1cb446f4527802a4a7222ac5211789047e22a811f0a4e1bd428a852110d51ed695288e685a31ba43da82d08d5f1abc4d686711cf5268609c8f0092ef051c6b6486d92ee4c02272c86d09ca28e428c8a3e933b275c5ad9689147d02f671d80bc83db07b48f9499b8656195420f49958d520ea24c8c29b0fc64b8a07dc0d701f5263e6588aad09d613bc65a42418482564a4c2c241286d1d9e120876690eb090443a497f80b6197a4bcc61f0ad9240e013890292ef026c0ab815d0e41219e06593ec8d1f15e434741b5836a06bc315886692db0154144829892d718ec16c461b8226186a381c47f119504164b5808906c6041403088cb16ca0b0c38f8e2c820b25ac1b188cb011201749c481050e060b624b5c011041a0264044805912d60b044b68a7e92d70b044b5496dae1203424b5c05912d62eec338809906c6083472080d12d4602ac05688c906b925ae04c8969811251624b3c05917e601641c2836d1531234637388d092cb3d242378ee492b73dfc237908a90af4ad40924747852248b40dc46bd802a1af2257c11302fd03ee01680fb046906065a08181053d0416105808903d200e405a810482230444096c4af025a4b5410582d7037107ee3a3885703f525562bb933b046125469c0859b0d9d252e44495528467225c11949478aee15d4846494192822ed24a1c94304b2099c8844941928209641338f96928742d4130906292833e2c1308f7c81273e2ca3a909880d301a404946b780d21ada387c0690e1d1b3e03486ce815301a4054493380d2263a40fc069103d249e0348bfe8ef701a43bd492580d22b72490c06913212476034894a90cf01a443348f180d223c2145c06905151be603486f8922b01a471e42bf80d20afa2a6c0690a99042e034810a80b701a402d47cd80d21f32486c06918311b6603486d891ff01a469548fd80d223f2471c069187105f6034817c91c301a472940df80d2037a332c0690cc9233603492b6918b01a46c948bd80d2) (q (ReplayFast.packedGroup 6 0x184109812f1b6a4a4476384a4816b45e48bd90852a0a456a032c2b700ca0a6203cc8cb011204047a1843927e601e422580b908f6206c05a84032995112e0808f4308724fb403a891b080642bc31544038112100c08080611e8501e60808f4308724fcc8ad82b722f201948bd860b01123ebc23789a51306112c8b2807900c2022402f8213058501e615b917922b61604208860b0ade01fc03c911b241e184c19f444b856e45e48ad81011e8600f486f80db21090ade080843d1e8504060809179009a008a080c44b22f6182c2ce804d087e08b415b90df210a370c01381cf10623ebc3d887ad0f561e44444875d2aa652f48b2855300ea4fb476d8d8903260ad423580d3000645dc08084c7198d112e2ce8064856f160c0188263210a009cab981a70f56030c3ae8faf297a13ea032c22d00a9008e7a19085004e10dc0118291052e453c88d917b0b7e15dc032917d030e331c44d86e90f521ebc39b88772256209cb66916e80cb4214011829722f615dc148911b229e3d0c01384c722ee11ac3768f37111e1ecc11a831b019d008e8428f43086e456c01984111f5e008c0618089089601548bd8705056e3e6417c858f2632189c3e78064856f3d0c84280270e0a3e6498c869f09fe446c15b85330c4a216a27fc46f01863d9496e894905360eac069956110b5112e7a18faf0186008c842843722b600cc7c0917d0aca3e642c7862700aa11fc8bd8cc700cb11bc0ef884700ca4594910911a80473d0c84280bf045a008c21b915b006658f48a7831b198e033e2668002804700441168089057a10dc01188211f321cb4afe89cf10b5008e00882bd01123ebc11680bf22b63e64842858f2632008c8bd8293130e238488d9483019e4592011c67f210a00447a18faf004608b423784ff22360864225914f22fa331c37493450ab618fa27fc5d90c0113ee14b917a845b45e484280111e8602fc2b9822d248a456c25590de89e31bbc09b82c709674d6cb51415382a63c1a251c7111ddd126e5558ac309fe2aea24cd2cb0d8d118e3a7834088bf032c39f445592ca3d1477281990389087610e8bab08aa2f2222bc0c700de53ba229c2f912fe1842221c40d0ea9105e677849519d5100619c83370fde0d3417b43bd863e3fba175d5ab11290a2e18d831d0025095ea13948919da142a0e5c1cb2bcd075617c8666839b3a048d284612325067e02c881d14c6123c535418785d60264044829105d6031c0668059017e075421e843701060be404a82c1057a0a5c14580f3099213146cc870d030e0ccc7c083bd0b725c140e696351d661e3c12b873902de1874b06870d195e07b420488010f3e113c0cf41cd8e1a02fc977964103c22fe4508861d03990ef604485610ac6163c2db9111124e22fca908a11039b43848c090872d7a3d120c3c437087a07541758291012a0b0415e828b0112016419481870b1e162c2db92e6830f10f40448291086e0754175809505820af41458329030e0d8c2628df1052e13243868d9900b2020c2dc867f282e0e4435186ab2c821f040f08b87142207346898e81273d0a2e04480c7019a016419b833905161fbc01096352c820e9c0f085b70d5622f42b6937305ed061e0c38b1e85d7232c0eac1d5086e0bac0ea843727e60ef4a7994970b710ef621b81d5077a4fb408b833701de133c298892525090ef604493f3113e525cafe42eb86720ccc2a780751865094e9f992d283ab10dc9f9843d2c962084396858904524fec2dc871f0e5a19fc358839b0722505c044836309f202bc92e87270e5a01d402c808305f238ec30984b32be618c417283291cea0084267802f0a26073402c80bf1d020bac12981d521363d6493185792359075665d81d5091e2efc27581be84a751a49cc85750c86227445288290f6648d44509092839b5834035841709ba089c5f38e1508024e3cb5c87f9039a31046418bc117bd089e9678e0883cf364416a41d594e229b42ee8a6281830a1416140058f5256fa001c08900063db4002901b0182079c11381d5204210dc21e8169203e114c129945f08d60a5c8124253889a16dc26c84e71671089e0f381d500063db4002901b018210dc94282290ace15a49f689af241d079e0ea847300063db40608005203610dc80c843d1dea00cc80f8513098e255c00984d30c2a1084406882f1b8a128c253900909f2034c11392850b9a227a0eac0031eda0304002901b086e406421e8ef5006605a480f8075293e4a5422b90250ad213e422981d50a26131c298895700264fb426986150aea128c56381ed105620a4404883f113a10840f3945f090a2b4a0f3c67f058213c432189bd195d07560018f6d000a406c94a8569018210dc03a845708a6527c81293c52c4610f40b4901f204211aca2f85550c220ce45dc40058182407c00280031eda10dc80c847503aa00140608437203211d40f390210a921104abb8ff5144e33320f3c0050182000c7b684bd087a10dc80f901d1dea4064019847509a610840eac80b102e514c1de40058182117c21e902112ae3bd480f8437098e406480b8013006611d426986150842110c40687a9105e129c002889b1fc103060018f6d052e408c34184c70f96004a001c0c100063bd41da81d48183000c21e8ef4800703048128fe108c6406c23784fb2046030c01180830112405c14c85d504a6) (ReplayFast.packedGroup 6 0x33dc209871d0ea603e435d863105ca0b7c44f921311965a8c15e86e10a8903e620987530e3a0da421b84bd0a8213240a98659030e1bd421e87b707ae33dc07c88cb2d460af4370861d0a8b3b7411385ef158d104e1b48437097a1504264851302a619640c397050dea10f43db83d719ee16dc4a7878f01f2232c16083351dba01ac90982c50046385420487fd10021f84432841319ae4efc62c441388262b1a07cc7cf113e1b4c0ed80f90a6d0da6713815382a61acc2668545002210e404488cb13de1d9c0f181db1a0a4a84325871506d235144fc8c59092a316a325c4cd000603dc34a81c48a8b054c35984cd02d2151432592a08e2b27bc78d837b114d192e2a2808902a61acc2668169087e0f5c26192d9241a370c78080491bfa15343a78753274e3e74263804f0b2a09ac7a488111e8d15160a986b3099a05a421f83d70a8a0b047ce84ab00c2000c7808977028a2ebc3058f468a8b054c35984cd02d210fc53184ab1e01054e21b854500b2054c56388f9104202c4907864b1f01054e21e81530a8a01647ce80231dba10dc1eb8715099a13142648f812e0a1504b9188211c2a3394b5a880110ca1dbc2a484128edf0bd4675471580b23e740448715183e2ee427588212bee306a38ac0d900060c6c562454582a610dc2a288ca82a710dc21e82c1119648344f7871525420dfc011815301b2000c18d81451e79054e21e82c1241a27bc21b88cb0e2a4a841bf802301121d4c26684c90e723e042ed8851274e013c0a94715887a05a48e084cd1f0211fa320c4eb18350f5e02a829701120a4c16082bd0252016476e80111876529c6a494832cea0a842f58caf1a262b1c30e8715087e56acb65873107ae25a4320471580b22b1c2ec859d086e16e438a89dd00c2339496d8bea80e7006c039891e8ebf252c3d6473785364d42321c0cb013601bc21c93ed08f6232a2e9c00306364552116c4c90459142eadb8e59151a0df457240df81be478414c45098a1614240f093d28b9f173c2e9857e8b23192c2994425824a0a0414c40ed82ae05740f940e98112206a000c64323ba004402a80e923ba10f43598001087219fc2618736800303a4016800300564774000867f087210f47b886b31eee160413385730b6221e43ac842509a6130c7b940e9a3ba000433f843d01d203b421c86430b221cdc0158f731eee3dc47bc897b09a61dea39bc0010ebe1dbc3ba873709a615bc3bdc60b0b0239b421245918c8603a48ee84390a8203b421e867f005a00a43af876f0eea1cdc4bd84d30c16164466c4643acc600b48764423a6de17dc2fd84e681db0ed48ee40e9a3ba10e48ee8011097a1e0c8ee91a10ef6130c32181c3087a000404488cb08e611e444f847f290603b425a80e903b606eca7289ef142216ec80690710f863ad4a80858112b2108a3c1d1dd087a130c38d84bd076a2bb23bdd1dd087a130c9b747759f1a00a47f7476f9fd200a47c2475f9fda00a47c547379f0600a47f247018ce20b6c6c69621057a216c96c4657917e0d8c32b46ef8ce23f3a2f7c1ed195e01ac204880110ca1bbc20985490a4a17bc40246ef8ff21f1c4008ccd17da335c728823902461dbc11b8c591b7a3202209c413264d199e0ce81c489ff158c94b8db2896f56ac138847e87cb0d2c377425784ae1e0a176c1e303b6180439f425788724fcc008843d01121cdc02e825708f611fc2fb931f1c5624cc737920c84af13fc21c80110112078c4168257191a12f425b84b508ae1d7c6134257876a10f421c93f30e6e022430084ff00ba078c0f4882d0ef6034c0ed80110eea04fc04e873901de1f048778257069e064c34a83e484af10e49f984ff0e6e01740f181e9011220b4300877b087a0ed43e093f101de00443ba888304a61c044b682ed184e0d1c12b93e913de131c554866713191f06008920c87cb4fc46178c89276e0f9484c477ba6a2289c1278561069653923bad3f324611cde21c8011087a022439b876703b6078c39f476788f6308423f475fa3c2220a39bc4ff013a1cdc04484390e72004494947399316359239bc439002210f41da919d233e42548c5802d2a0a4c2c87744ff8872004404484cd098a13fc3918737105a227c90785f70e720464af991e1250a220a39cc43901121cdc26684c5105a489490787230022045c17193ed04a6220a39bc08908721334262872327e6004408680e32996489c441472388f2206c071922289ff017408484ff10351c1649588868c47309c23d86230c4a2a0a1aac33906a91c0602e816102b20044044892d05c225cc499802100ee220a377c05d02c2093c1578933056e1dea341c8f105310d5658b86b306a9199e04e8321231e43dc06d91aa8c870e5c809463f813a59cc18a82ff20dd18ee044896e8c031d7c682457b9b623e8a2b2c147133d157e02c863a89e71bdc2794553899a02722a7c1c11dd6071227fc91d27c513ee09795908897084c4358d052655100e15d828f11050ade02e892c845b015414b801118764414a5387ed2906226415e893f087e38fc222810194220bac68940bda6e23a5a05cc209275a2cd205ac8bb05524f9203cc71d0e4a1cb49fa872280cb022497180bc80c304047a18061019601e2030c2b7045a0adc0328293210a3ebc01581011e860184771843901690186112803d05520b0c9a8943b0ac2))))) (q (q (q (ReplayFast.packedGroup 6 0x520c150805300220b0404482930bd6441444685c70eaa02a410680991c825a8c61d80d10da202ac94d40a98e123614a9081d5177101f615e8053004601f42e482a10152068402980230582062a0d0c099218d062e0088059031604e49a7885b126e4ef4267418b9772331c189854905ca344c7ff8c448153171c2b385550cb901f62f58023852e17a406482bd00fa1134011407d81124df4afe96770341008e06485e90dfe0044160808900a60164279807d0c22008c2db878880473734611828d088a008a03ec011057a5a8c06485e90dfe0b04044805300b24ef49a7807d1d0e16e45c2869508aa4c4c228405380220a4c02980c9015e17a404480a9089a13cc19c833301c62e1498c82972d4630ec743818a889b022438e858b12f24bb2029c2970022014c8638c3b058217acb3a94830b8e0a842878a1107ae187478e405380a657ea223d2ed01923b3a021c1910085111652384ef16250ff62b98446859f3bc4a15421d8b0215cc16741f783ee0bf410e43838706074210ec21d0d2106f61078185270e011c0de421d843a07dc2898185088907de18b85230daa144c6d486910582016453581f70d960ff4427829317962e7c3a5805914d6074465c844d00221b4a226cb9f0bce4ba424f96c310750ff602c8a6b03ee344c02c8463197207445cf8a6b125e02c424484d90ffa20dc24f950d089a0ff224fc49f095a50645de46d595ee148e291848f15f11b4e14b8c3a80434c1493f803d00411afe206811c82a302c40a893168d7b0a0c39088828d2b22fc1d380608ceb00442b4c4ab087d10d688888b91d0d0d66008843f09560d642b48435012a0a5c14892951f9e02246c14569802210fc2558359016210ac2b48095019a4aac6ef4569802210d6b518fd686b3004415e87c5087e0d642b0843486b315a4008843f09563c0415e87c505820164377920306b210ec0308dcd12e20b74010842b0f4502f605e8dcc8cdb22dc48341b792a64782034ce75092d011e023811702260e840d88089035601a404b920303e64b1416140478112011c0d881b72706508c41688ca808f06c40d58113022e02240f9866d036206ac0f984cd0226117c0db93831abe1d4c33a972b008e10fa33ac4c51abe133408b8089086e19d49128099119519d615689ec8cdb0e9404b92028cd3061c21f464b926a133a14fc4e9280a4c6c409427981121af20dac2bb022605fc263811304164c5414f8631025a05640bf81b5072601640448399047e27bc90693e911ca197c0e18257087a10e439c827900261a2418e8fec84f34fa418d831f213e42dc85385a909a609e4856463182260b62096c11302590246a07809100c118ae25e8f548c271b544b1434f81960d3a302c1e10e1d17be044870a88c71954231433f81962482112c1e30449006600b801883074fd40c1862d078d087e10f833e8ad71d442b545e582be2d7a2d7c7c90bc916663e485ae8a8b009448b451784d21c4226cc3ff0b3113564a194dc8217042cac64211825e084224dc089141112262b18fc288ab0be457a441980b21f32112c1d7121905f6112817c85c7239c171826711bd0fbe00183ef04ce09847ee43ef9fda09647fe42558446158c1f78254880b19b478c42cf84ce51c416743ef8ace18946da42e9924e0cda13ac27521150b9e29281c485c7383c85b41d1979a2f442478bb08253145c9ae4029957e2af4094840527f20b8c5558ac3038a0f84564934b0ff62244400879f0ff212544dd873d11f21da455c81d115421b0479296b91d564c94378860500524944334898483a307445428abd025210149fc82e315562b0c0e283e1262223e455f849513762b243b4945f157200449a587fd0fc20af453a8a631f3a17c44298a9505d2063c26c84c705cd0ba655e8129080a4fe41718aab158607141f093112696200c1f78abf0e7a2aec24d86bf09aa21d2173c2bd0022277c17382e90832121ca758da116c910664ef82e9031e4e9435d96ca83a32af4094840527f20b8c5558ac3038a0f8498888f9157e12544dd8ac90ed2517c55c934b0ff21f1c3fe87e114c6196420c833d152a3cbca0e93bf0cd2074411b82c514ea277c45d441980220784b5193a51b020a4435d871b0799101655e8ac925420cd610680b101320cd21b4c62b0ef10cd600880d085db045c630412985c62aac55f8a6302522b0447d85a905da18cc17e8abd1dba0714244958503f62adc331841915290bb61eb82e3025223ec5558abf0e1a144c7018abd091255ac55b945f0fb24a82171c2c125410b7e21392f48253195409488f912b9054e0a28002821f10fc90680f911964fa408792a10ef20e2c01d803900c24c5ca2f410f8872022417693f30586084c23f871f252103e61b4843d07ae054c21b8659030e022407c82df05c6133c08b810f0dea227c22a8023038a03cc2a0970519ee232c61d82c1274a14340358caf142210144ab915d09a631fa171c3d706d2054c32c8187011203e437a843d0f6e10dc26281c1066a03bc44f82e308ab0b94209c2c111950b9630e88ca85c710f4011800303ca115216fc36902a619640c3808901f25c1421e87b70cfe1aec4ba97350ea60b7c262862f06690b7e30982f9099e18c433a811705c6484c26e907d1f4e234c8ab40f986d210dc25e85410992054c32c81872e0a1bd421e87b707ae) (ReplayFast.packedGroup 6 0x4cc1af42158d3e0344352821510460d7a10ac69f0d4a03442c2929103ae4e92078c2151ea902b606880ad07aa16dc15e80f10776232a1eac9910562403a1ddc0bb0f7103c614d87e30d3e1a9406887730f420ac47e440ad85361f8c06880f11b4a02b2078c43d01e102b6056855481e31a7c14d87e30b6e03c415e86a505760eec158853b0c4238e42aa861f002e210417b84bb0c4247f4068867f068e196474b806102ea0f5400181450a5645348a484f5224d0f569de82b511050eee15e859129e90ed621e8168868f10f406882b9899a05a210ad15123364694440909681e319244c8855681a31aa42dc858d2bfa4c640688059011210f410a871926720cbc1cc92d526aa0b0c46382b9050639dc07884b50886126210ac0d100b21aa410a40f1811239dc90080f085d307640f48133199508565c285b92bfa22dc2c5858d04290346354834701a2193c32d8089074a16e4afe88b70cf21634160821581120ba2068c6a926720d1c329832f0e320224354843d0b7222dc2c684c3076a03444658a830911034610a92f5181e03421dac3470d5216e42c686530112309c20943898aee39fa1a3c389068e1aa404483a70cda0e9c08e8133026e022425943898d524c64044899505860e9c2dc95fd0656507c0f482b90506480a025cea9135e10dc025827286f7131c0e04273811209ca1a3c99b0e3107fe07b8002818b07fc06242e991964fcc16184791a360d1a068d29501a105d60a6817501f216e417484c308590ba6266816901f207e6a2f806082eb3d2423584c71e89048e1c682e88147013c7af409f82ea0fc41c5804f0e7607e4330812309da566c3bf8aff16c612843ca85a10b4e18d404f80a30fd226142be85c126d50606089818086b305346b340c581420312176c39727ca0b2a172ce63074d085e205821685b708fc16d82e5092a27a41b989b285cb2a2c1b98c0085b72a341b98c02854b0a0450e42a183c6075c2a180eb066d0a4e00892ac845b05343be4041849e010425b40cb81964f2450d420d85361f120eac1c324de572c65441c994964f3c52241bf970a22dc22c41bb99b2286424a8cd680b7102c02d413b8c02483a08dc1e303b6341439f40ad8bf236842fe84e681572f2c05589e109222eba055c2a101562be45e582a5015a2f4c1f09272815b2f2c15280ad0156016408d81d52621046e1ff96c70d9a213c4b88baf03ee06fa056c0ab15f220741ff80590a262f2c3a682a5037e4c440e4836312e22e24b6383e116fa363433882db057a2f4c42d8e2e81572ebc0fb83ff00b20bf40558b8917960a940df40ab97a61d0440e820105262e541ea808905ca101c3fc87e90ffa1e5c360820d013228045be837b057a02ac05680f31ade2f1ca049367179502b640e8b7d06f62e541ff8059015a07cc0b783bb058a046c36b8bbf0972490208dc059045a1e6cad740ad903a016408d813b241208b4ad740ab841a078c05580ad253606ea172cbd307aa144c5e59311054b207427782a485270a4c152c22d03a10a4e14982fd17a50a4e176881d07122df431c83df175e1c4c5e5422d903a2f2c152822d00c213ac5df866f284a0a4a152c3ff103a01641b1837b17122df43388ed105270a4c5e942a185822e82149c1d501120a4c2758bbf0ed2344a149c3ff027e0184988837b17120f545be8701172908b61168bbf01123ba4689422d86c620745e584eb2ad607560fb8bae82b7183c1524155876a01740ad81551d161c8434141a1802a091c7e7418b8a16123c65f416d94a62a8c1ed8ae2829b008c02a4101887a1aca01ac46f1f6d008644f88ca800b42e421e8035231200840af8013027e02248eb80050202443201ac363087a475c04886b304ce0742010c011011200d4010910c806b00d4009801124fe0534023809a806b10f48eb825d002210e48db8035005a46b418d851b112e17cc6b84005a17205640af816100ba004c8e98011087210f48db91d701520974002875924163b54936957711aa546423984d1238a472414d85071f4207ca0a6c43d23ae42e40a6910d04ba02a40088fdb005655cc3d487ab0eb21d743018439236e17cc76a414d908a004c85c843d23ae022429f813f02030f9402287c301aa21141fe80128193024435981d0815315dcb6f4053959e2b12011c01101520af40448053004610fc46295ab220a3c040648d1281530044369829700220a4c05494a71a92014c0119105029a040468381a0829b1acc7488b1703a1040602982c100460d6442b40c9a90638fa054c0a90022022402980c926fa00643ec82bd0bd2008c59b82c100b2121c1ac86951e0210ea054c0110bd2008c029843f0a7a05b2029c011004610fc029822d0022014cb3a82bd2b56520c15083d70bd6008c3708d13052e0b04b658c3b274a3a02029c0110112014c0118059085e0b042f482972d4602a42559043083e0e9c6c392531b665ccc194842903da172c68940a9804601f6008843e80a7008c008843f00a617a404486f70dfa008c26d8d6907f6107a029c4c70986014c19780110dc2520c0448023002210fc32985eb1c7e37a415e810080a7333c35086a71119008e011805305820532029c899004701f4011858b0b7201f4011805301121a7cb9a866b0ce2172422a82a1177101f6044871f0b8a16244ba85b8804701f4263802300fa)) (q (ReplayFast.packedGroup 6 0x164a0040ad815a05a421e80591a0a10e47128702815b0854032843d238210dc02c8089098a13340564065820201942668da10d66016404484372986232a080c06501c60e5c1ce839f00b22514076822505d9019607580591d2a0404312812b029a0e746ca932b28ce50cc00d80650f260f0422b82988257040431281670cb213ea080c12b020205a2095ce9501d60e7474740eb87e20ed41ce839701d608ac178862d0ace0bbc095820b11fa519c1f2805924ea2dc49b7843926fe3f32075c3f107ca0ed41cb839d031209dc17882f301d64e2c16541898a6e0ed40a6839d073e0f941cb83f100b206249f682cb084a0fec15482572d9648321fdc3b500b20bb617688ca87e3131c1f840a98af202a21f8c3f107ca0ed41cb839d00b2022426483fd097a48344f783fb150611fa1fec65f13e10fee21c91fd08390fc61f284c726dd0b6e00d82da87cb10dc1da805911960f6e9f982ca876b317426483b487b31ba41c4425984b23ca21ebc0cd0ec6480c3c543d59e020ea41d086a106c10f267a4918521d603221ddc125013907beb1281ee868f13e4b2e88d90a322bf2192c6d9066d0b8656b8d170c8d0a9e7088c58809300f4024843e842b133435941d789921c320dfc5770469060e1a5840b081a50ba08cd43b007a1de402c886b058500d64b28085097a00d4078c4c9000500d60128145006a3eb47d487f109a600cc24184911bee1082042c08508de11b48c040859f6a11ac7d8403588de45840429174801b251c001895b12ca00d40a29091001902ce85090b108d23e22025d21528c2338c2a840219dda393200fc04b003e00843548395073602cc747865e816700841cd82c113dd012e15d804b072a4bbc25e86a307361aa40a6801f087a1d4c160823f011210dc2a08f8f023206fc4f788e5241a232c2058291016600a410a93c727320f6407893150a62212c613818303ae2a8a059c1450166027210ac029278e177456f8491138106fe4f7814324190466025814d0d523e3c25e84370a820e54977839b003e10f4160823f0532173c2058747241a27bc47281190287050c0df8013063a3bba0dfc31b063e3c5a0a1c09d28d20c84784411981e20274742898d028a11bc01440f18166295401489bf091e2702059c145009e004c9d3831d278e1ba47f7404b803a012c21b87532522076c1608089097a176cb8282a70d8e159c6b580ada44a232a025c4370ea64a440ed82c101121f3c465401f89920b0411f80210736007c023930080431d4c160929103b6007421b8f810e05007e11f814d07360a642e782ad0576102c76c873503c6125c8fd401d81a2007c160802100c200740568347081e16e40ec8d9d2525008600e801f015a4c641a380d10112103c45b81d91d0e196c52e401f81a202b498c81192b96012c21e80b302ea018400e864f0cb60d1c319859d0286007c16f8ac701a210f40ba8061028a033a00fc01f01e200820a1c6ff0039046600e86ff068e007402580ad01a202cc030841b28be2b4c15e8a350be2263c21e93190b3a5834659846f2bfa16e445b843b0b1a1be42668119299102ce00e865b015a0d1c6e6404b815a16e4161858d2a0d008647788f7120202cc47a401d804202b40a18215099a131c21e801d041e4c64025401d803a02240df8142842b007404d8089058206fe056834701a222dc98c8432828710f426684370042131c08cc0d100c205d4001814501120074056834708ae06fc23d8ac6804313342618437029a008421e834701a20a6426381c1023207941468ddb01a2050c10a428d9afa1fda10ac0ad068e07220f2d23b036d04660e080290a9e071414681491cf1008600e80ad01a257f42dc88b72672163426682c10112100c19882e1004100760f282c1015a046400e801b2bfa00820f2c21503ca0d1c0fd801d003602b406895fd263222fc21a82c305b70a0c48f4215815a22da0bdc17b14920f120fdc0150ef107960fd80d1087a05d40308347099a079400141fb8232007400d80ad2bfa227a08cc0ad0b1a16e2078c1450232000a059c66303f502b61a380ad058203c405989bf15be124c01440f1877602ce05986a5015a034494881db05820224078869f0cb225d43d08215064a0dfc16d43bb816602b416080f1068e0eec1e48a9906ce196454643c9868e02b416083bb01e202cc24a89b506ce19644d943bb815612544d842158bee1ee20ebcaa5092a26da059c6590165058e571804f147d02ce06880ad26ee0b041a3814d0b2202cc0019301053102ce352869f01a202b404485b712ea1e8432a929103ae4ddc0598513127e2842059c0f101a202b4160808926ee1a9494881d70b6e164432a89750d3e1e849d29467068e02cc0b184c7225a447418283ad190e12544f5416381a2058c263915082c703442a480608167519c0688163098e454449f80b314a220f443f80f71655058e53b8c0a815b1a7c068942501a202b421e821502ea01840a6816301e24bbc1a3865928ce133400181450a56435c8aa863f111641f210ac0f1068e4a220b1c089015a0b0c07885b71b4a265c2aa81630cb259320b1c3c907960a4410c81d7052503c6056869f0d4a0344b0085b72c0a189429986bb0e5e1e8432c8215058610f471f83bb1b4a184c9d293f52a4207849b89297005e1c2432a8163142203c21ddc7df0b0a) (q (ReplayFast.packedGroup 6 0x3ccc06e81a706762d2c0f387d30faa134c3df87af1e9a06fc46195aa834f011c9ca82bd10d9030e0238f53098a37f47a8814d06964aa49e68f4d099254842698f550e1a1bca05fcf5b029a0be418583211e6602741a58047279a1324a908f550e1a2842045c40b017d01ee0a6829900cf0aa41a982c3071a102c206867704e201ea019c59d04ae00cc0e581cf2d9610fc02bd5ab09ee0a6c0338f2c8067053401580830ae6095c7ac82690186077c02b81a70f62002c3c0808b08da00cc13b91a483bf15cc41895571dcd07362668f5a833b0de41be81d0821715cc2b7909a817f0e343c5405180a20af405f84ab00224e5421f8391263102fe028814d03be004416096a31876042c0ce81cd017e3c9c762846f00225b2c044856d274a137205fc0bf029a0a6404481f4839b02fc0a68299011207340fac5cf0ad9073605580bf0cfe05340e681310c16426c87a87a51f7d073616080112d4630ec085808903fe05340f88f18817f004416096a31876042c02c83a70b3216e40e680ab03a202fcb61848f09b902fe0a68011017e04c430585a31eb2426c92290f4839b004461d80592d460e9c2cc814d02163c9c76296cb08de13720cec051039a15840a682c100225a8c61d810b00b202240fa8f271d8a5b2c41a846f09ba071401482e5033a065c0f88895220e39a43058329027a322c77c41f58112344c0588488839b1584028814d05320d8c00882bd05825a8c61d810b00b216742c6858910420734a4484a503ea344c65785b709b21ff44558ac7195e516c1158ad328be1dac3a58485078a5cbc679422b97ce246426e41cd8b12163400896a32c8203442b082c100b2022417282870afe0f046cc833680a3008c0ef81cd003a01442b0808900225a8c2c78e87256a1634b20833905320a1c6cc41cd80a219d40088f0100fa10a46894051804601440088089039a13c40ef82bd05825a8c61d810b053208ac78080ab15aa0164044856d1dfa38fc9d28f1914ca478a115c051002202240e684f103be30ec00e81ff256907360288011057a0b04b518c3b021602241289297067a0054011829929124dd450b8e27003a0ce45cb84c90399014601181df002230ec044805103ff4e942b6405180220af414c948905825a8c61d810b0b7208ac2b4833b0b720044b518c3b0216016405f8f0106be02ac38e81ff04be1014098860b1eb2426c87a802700a1097e32d845c8457004402c8251117e3c040ffcddb04be02aa0efc011057a0b04b518c3b021601642b18d8103fe077c3398251045622fc2dc8f010156008c042825f89ba478a115c5630022077c0ff8c3b1b02159cb51810b011219341998d392be24d5c01182bd05820a64a4481cd9422073407c41df83fe004461d8d810ace158c15e82c12d46042c02c80bf05f202240a6829929120a3c49f8063002a4a5c4c98be91422073426e8fbb212e077c8d241ff802230ec6c085670ac60af416096a300b207fc0a68299051e005494b89930ac6004415e8567187636040a682992d465224085808917d2193426483372be2144429b41ff94261894afd417b80b205ec0f68ac703fe2ee20bdc05902f62b1a112c0590be906b633885272c02004425582e926e10146ac794f080673ee48cf81cf1ea50096012814d213500960128257087e014426384c90065014601281310c16425484b846b0a92339a019d09d0262425412b8f09013a0d54280922f20b24aa48374025a12a095c7848437211e00cc0d690970992131c25e809d213a424c01281450fe2185406b84d3094e20cc4158777101201442458420835b42542a4846b0a26176400e909d0e1a1b9c675413184ae08940988055235104c609896cb044a4832098c225241a17647ab8e91026206b47de80c30532089415482c303062584913893a835b04c404e90991d2215dc7ab8027044a0a44890822b046a1ea440381ad04be1a5c23593ed234646740c984bd028a03ec8cc425f9eae0894a29919527da04b412f422b92c24aa421f4131826242620d6c1ad044b089404e8295004646a4115846b2346131c8d584bd08f908961158023235211ac11242958456467412b8023235211ac8d18f5704ef0514264809c8457008c13b822b013a095c7ab805904bf097c0144277a35242642bb82571eae02fcb1f9245006643cc255918c84bf05148ce422ba132095c09842258992468a098ce91029a46a42bb8f57004e5b2c26684c5099246748d591991bfa397438686e7044a04c47de8471045656ac27b829b1eca4482115d18d09a63372112d1ab029a46a437391990c2a15dc17c8645114a1ecc0df4131808e05348d4808905224484098919500ea1d0c9f68059052a0f5a0d8c19716d506ae2af81b10356117a10ac14d053107260e48df309c5062692583d90f5e156c361417f86760ce4179407b8c0a01ec0f9412b86de5072080c63f04be000c18d830520d902b6266806502ba076c02c86b31b4210dc3814065820213340568065265204ac080815f087e47f41ce8113073e053407580590e365c8c90696cb112a29f441a412b853a02b421b83da820302b41cf839d00ca03ac02c808904f2040421c817f04ae0b2c9f9812b125a231a095d6271c9627c450684952d0504060b28279285a02b4032932901120404068843f23fa0b2c9b082db24010406056839d00ca) (ReplayFast.packedGroup 6 0x36019800900460044b5182bd009601840108085006a132426384ab086e0032010c01100b2022407c8dd700aa517c6f58ceb19d204e431c8020809701646e68e970c3a02f41d781ad144e208438f85cd12e900ce02c8033158e015c011804b00d6018405a818700460164563806101620f1405a940f08d657ec51e40b5802213342638003028a25dc2358f44816302c4713406b806632bc02c8ac70402015c004806b08121fe43e3806101f23fec4c082bd0169012e0198caf00b22b1c10080570012008c15e808900c2012c03584090ff21f1c05acd1300b203e402a945f199a2fb43e282a6809700440428965028a03c2020d1690c1645aa019c00900ae012c02c83352c1a0be4011801100820af40a8806105c2517c569898f146a10ec2ee80851bb6259401985f1231232cc28184c90d1216948ba854500050106020842704521f64396842727f5010600480570096016403082e128be2b4c20d85dd016a10dc0208186816b01640118011087e10ec2558f26816319640c3404b9c4e0224025405780ae0892025c0b10095015e02c861d016a015c90940b587e602d40d692f4816b0af4339405780b2174424789671711012e21b87ce8083194c97a4009804600240208cf70449010602c8dcd0e9e016474b86710d62007435a400985fa008c02b800919ee02bc32d8447016a0224030848f090a0164b0682bd0082263c51a843b09b21ff43fc87e1017e0064243804b01862b846878c69047204aa061c6fb049502fe02c8ac721860f12020c2bd091e12143b487c503da32bc1e28bb717e2317c020884c816b008cb7b852f011233dc02c82fd2c1a0af403080b515a62b7c5b08cbd1a322fdc3b487c509b205dc67d8c6716ba200205ac05900c22b4c3b48ac709de0f12004c05700b2018400481a317721da4228865529be10dc05f400980b20bf40118009016a2b1c0f680f703ae000a05ac0570012018402c82fd004602fc21385ef131e2b4c05a83dd091e2d5205fc06100460044410964b0e3e173401a83412509003600683c880130184327865500b20bf405f8195011200241ee8caf05be263a004c6cd0112004400481ed1c7e4bd42448997261e10ac974935b187502fe327865500b20bf401184cd098605ec6a78ad308364bd405ac43723c5015e02c82fd0052071402b80b501ee000c266805905fa02fc01481c501ee000cabd80230112132498484b0817f03e402c81f8816b01640148c1f016a1d3c32a86e30c82018205acdd700c1015e0288089004633dc02c809500c2517c258865b088d015602c802902e61da47fd404bac0200441ad835f026e039c25940418df61fe2010cf01003a00847a582591e2d0086b7880208067130c26684c7008201640448055010a034402b88cb1506122405f92d5087e04d40e08a1125aa01644658089006602d417d804b079e1c9c8f08de6816b0164465927b0d2202d417540bf811210e449993f305320adc676404b8382016409f92d50a1a28440254057865634f2025c1c10796387404e81311c6244d472e8dce8083131c2668089029a021402080d1009639e43fb86b90c162b4c20984270e71012e26184c70112012c26681c103da015ca4c8d3d017e11dc15f82c113de4a4c63d40bf8986015c32e84430c3d015e26384cd038207b406880890656194c1c68e3b00a21a449e3801915061de443791fd1d7d012e26384cd0382022448c828d081613340f68623084e0a4c9494041898e13340e084c3010a03440208919051a35f408e843f053213dc7938a6680830a640f281b7023a13dc15e93c71d7e1a42019c025026200cc7dd4009816207b2003cf090012001c0208ee7003a3d6c23785d900ae13247aa870d00963d4a02bcee7003a3d6c237809d0a9e3d4c3568a24808305347ac8007003a3d6c0c384371ea6010404e88a10f5e1a3c43b8f510522209c25e8f3311a23d52020cf5300823d6c2ec84c91eaa1c34025c6e70eb501067a9846b1eaa132425e84c7013a3d443568f5a800f04c4003829100663b9a003c007001305347ac40079e5a04c42b9860b0b7e01042f08009110a223c3de87b3000e012c748843f026215ccad592a905363ccc90884cd046a0c2404e404b826215cc30585e1111e1eccadf8552800f04c42b98f2d0b7e182c02085e1110e1d747ad80dd20d604c42b98f2d0c16010400485bf0bc22214443875d1eb6037402585811e9a1f44748805723fa4aa4773833b1e6602fc003938c809704c430585aa801304c42b985bf0bc2221c3ae888f0f665b2c78f94c12b7e55cc2c1809d0012087c2d686370399010679685bf0bb204c42b9821b08d611bc7aa8ee7097a131c7a88f5b1ea6105430a86890b663cf402096cb097e3c7a020cf5b026215cc020833b06963ccc185804b05a9010609891fd1e9a16042088f5b029a3d6479685bf0ae6086c0618041013a0ca479986170f4e21e40d340419eb63c24190814d1eb2072c7738299108e0aa47a780412441072e7ad8f0911421eac3ae91fd029a3d640d381870185069e7a685750262182c2c085ab01bb1a247a940c3829a3d641488f09017e3d6c2bb80c3013a22843d487af0fa221dc06e81a71ea2244c799861723d218aa0d3c8a10f5e21dcabe88f31165037619d834b061a3cca061c291017e3cb47ad814d1eb213147a88f530186)))) (q (q (ReplayFast.packedGroup 6 0xc7c1a0818718490d060038f4b063e05347a480530e1a3d1407981c10672257a19ec00700a63d140cd814d1e921bb40d6860b038a0bf46774053898e13240018f4b029a3d240298ee5097a3d04a7c800680a7000c0a68f491e9615d40d6816900520a440298f2b1e0e1dc43748088835b05347a4846b08c225947a28f3f098e12f40d381ad1e963d040c98003000e1ba45a98f068677356c1c682bb02710cd620c82be86430e74713431984363292032c16100c90a7e3a2829e83ff246c0d3404b83fe012a18bc1130c7505d60688174857f011c15f41d983b21812186c14d258d00160028f688617006c1b2430989da528217dc2f9161d087ea1d9394841315d464e404b882e012a0d4c21f0a7d02e60898680815f06a410480af01710bce24d8124849309240b742ed86260bb461142f197024eec6bd42ed947a147c8ea868d239501ee2fe807a83e710040f94205a7e6344a07fc0ff0005036e7f58f75208e40e482280db1ff102be10280ae849f0e3415d824e85433a6c15042eb8c161a5a132cb2116d22c541328b2c811300b4019407b81121202004c00900f5019e004806685d302242ff42e5811221620b1c00902c5055604481548237002408d40cb8112032a0ddc009037504ee044813a842f002410b42df80121af216ac0890e450b360448622821f002408742cb81121d9a164c0890c0102e600480b88587002420142b781120ada060c00901810b0600484e4857f002443642bd80120b22153c08929590a8e0049292854302244a8429d81120fe214ac0890d9d0a4e0448db2851b002443842778012207a12fc009292d096600488d684a30224745424b811244da116c0090599017e044805e8457002447140878012021a114c009138d089e004899c844b022473042238112165210fc0890bc9086e00488a68433002446642018112227a0ffc009278d07e600489ee83eb022429441f181124eca0f7c0090fd5079e0048a2c83cb002446541df801227620eec0092609073e004920c839b022470041cb801223b20dbc0090e6506b60049430835300249d641a780124fb20d2c0892711068e00489c4833f0024580419581121a720c8c0092995062e00493e882f700245154177811219420b9c0892531026e004809a82df00241614151801227020a2c00913e504d60048a06825702242b641278012278a081c00913c903e60048a2881e3002451840e7801228ea06ec00913f103360048a20818f002450c40c3801226fa05fc009136902f600489c2816b00244e940b180122752057c00913a1026600489fe812b0024520407d801227f2034c0091485016600489e680af002450f40518012283a025c0091445008e0048a36802314c40de4009804600240088f3880470264004c00900a2034402c82c100460ea40c3804a80a3012c044805900120b0401183a7075201440a68011012a0a4470087630cea3c9cb6585af09ba113c23588950a5e064402ac65b054100ce4678f368047012c01980550046002202ac033029a07c4028804b00fa015c14882bd0582004402a84dd038a548442f853705d50156028800900660e44025807d23fa015c14882bd0022053479382c108d63a0472d82ea80670b04028814d00220af402a807d2b565b2c0ca8069076200cc7ff40698012016416083a1009602540449203019a031c33882bd00aa01f4ad583610786014400896cb0caa1e4c41a84c31ffe4e742119237160a2b2202ac04b018e0164066873500120b041d080950112480c3b1829101a20154255834b0cbe2ee422d8a27255e489202ac0090096031c02c80cd05820e8404a8089240619c4008843719bd0146025814d01560144689812700aa144c0fb8bb3175a071428c853917561b2c96381d100b200a4055800917320ea408180af0fb22ea202ac0ab024e0144025808300120d8c02c82c100d21d242478bb3005207145cc81a92ad62ddc116805480d3344c160804b015601440418059173e29ac57b8bcf0e9606a45bd80af00322bdc04182912d721a1c5c9405185821b6c034831700a101a60348291009501a6160804b010600241b180592c1a01a45cf8af707c222d4400879f1c3e06945c981772a422f12034c6db0156123c028c0ab00120d8c02c8d13024e1da4113404b858200440448009009630ecb518059086e02c4355805106860af410a85cf0d7601a4129828f0432005431484fe8163002402c80510751012e058804b00a2004405a82c1099a053405582d3000e02741518145033d015e0088056816b012c02880b10582131c008843f09865a8c0a68059057a0a6425582eb036e0f542bd8a1081630144004841f0cea012c160800906860cec33f80b501623ffa05ac011029a001c09880b50c165b2c05540b5a35a43d42b881dc8163012c16080338066123c9ce404b809601ae0a685ee80af001c09882690049012e0048051083d00ce0f78cc4804703440c34021868e2f2446c8bc4801b4234134918680130b040068033001201640108f9d012a004402c80231d2e1bbc2b48023012a016474b86ef0446026433890532a5e41e42478b3b01060af41eb801d063205bc58a8c3d10923052011c05903150086006803300120264011801100b203340638735009610fc25580208097007421b861117723e04410402180223c0405582d323c5) (q (ReplayFast.packedGroup 6 0xa9e8398a1081ff02ac07f838b06ea2a62150c2bb0f1506a60d496ca852b509c83994890a110a3e1548f00849301440ce96f903f107661459420834b0a3c0a2413385d63c9a05bc3a913520cdc0538eb6810301440ce81f906c6045c16c811706c6183445f81330eaa05bc04082c7016e07647eb408182de045c09982af0552092404083570465020612395ef06ba0b741538ddf034a02043d0812a8437030c27580f0826f0a044fa4133826604dc15390d080a3014410d8cbc80a3086c028849306310a3eb858232851b25340b7428593520ce212ac72902dd016e206805a849b19640fc424586660c040fc409d862a0272121c32b1bfd08ce1988254843b0514206840b0237114c08d81f8840b00f4174877882ff07e4945838282a3007c713402180422fec1608a512b06123424a8eb919e505163088119867207e2087c7c903f1030e0a880c3091e00a205bc0b7054e29e206ad2d9003a5c12069c6cb0a5e0c32048d1f726de08ea018c2430062349a022c6972169004e00981eb0499004e09d89a7029a09340488013005a011421c80d323a203540878291224a16fc45087ad11120464249848f0672051208cd25704ad043e09d814d012210e406986b9021d03560c4825681a71a2c305821d2365011609d824d0d26053421c868d236a004c01680a9134e0a142b2823301a6035c06a87a9238e0114905862f0232442c0bf82448233081408c428582760934346843905c6046413fd3f303c90936359818a817f2a6424a80be845f19fc494838b171503fe636837315c902f605e83730131004e001801301fe1a3482242178cfe01ac10b417d80ba05f210bc125047e08ba0f9c4e101220bc458b84710ccd077e0fd809a800b1bb4375800483b7173c45b41d9850a51920d7c29b02dd0646789860b1e2904061d5948480e3160c01883b90b6101be00f816e80370d3c0d78276802b076c00a801b00de13240b4406f802a131c00d80150a6a0bec0fc801b2bf6005200dc0150a6a026c038806f033e053400d84cb066a0afc46d84c11c06085c10c81010e56137c0b9c42703c904061c6835104b1006e00a85350522006c080865b066d040600a85350522006c263865f03f1006e04d806f033e1a1c0c8814d00360404ab082ef293a380c43582588203196c1cc838f1c06096436e82f68037026c038806f033e1a1c0a6806b042e086435b834d0cb607cc1d38e030ea21e7200ac14d00d61c349c096f70c9e007400a801b07521d4414a8101054210a40f24101874a0ea420582bb03b209343908ddf2706026a00dc015029a1c3432796f71d36076c148806b003604040b783a3025e077c1578249048e05cc14e81a683bf4d5412c4101803600540a6870d003a193c9c08e9b03b60aec3a8840b064e06d414a893d0b3610a420940438086377a00dc335002b053438681db0572076c17e814d0e1a0074b7b829104ea005400d807100ea55ec34392cd2ac2040428e826b03bd09d617e809a83b701ac0ed875104ea14d44dc854b0c0e06ac0da89af1d5238b4107864f1b5e24541d24275833e0d3cb7e877883b70a440ed85350c85076e0b7814d1d3609d416d891f04b2026c0ed938284eb053438696f71b5e00f42af8687095e06441a7956104ab04040fc417382e6175c095422f965e308a074c0290922123c0a840e581d2039416a41f7860601120dfc13b2df106b600a8247051d06a679386e902f750ac65b82ce82f328042638336819b00a415e84ef1bd6013c06641419d4a10fa09dc04d0015048e544800682371e7409140cf800e09a409840c98f265262036d4e302dd002e02980c9001610f403680610cfe033c21c81cf03ca043c51384610275033e433807503560c5c08d8adb00760102036c67f00da10e421e81e505924fcc23f931f010b073c087846f128101b60308779007600e4020c2a3262e0792005c0c900a601b421c800b03fe219c03a831703ca0da49f9820f02dd002e21c800b087a0534020908122d245642bb85810b5621f444480ab0276289c29f82912232492423583c501d6459a036c439087a0534087818b18ba0212005c061087a05342de846100da09d4844856f087211046a0907f0b0205e42d5881510f211243ac800b10f501b603681ad0aee10f412b81410a7e0ecc423802b121e3b5c18d80cf03ed05060a6806d04ae10e430d8441028208fc10992911af205ea0a0c46102de0a6414084dc80db06b412b843900c210f414881bf000608bc0a0955304ba445c44290d900da1ef46d7953104fe055414d83ab035108be148843908c210f48af911f08ea170c3b2881921c60a6c1d58daf02aa06a20dfc4610b7a00b418d81bf24c21ea4305880722be52e488f41ad88c210f412a81ad230e08bc12b41ad887a09542bb81ad1b36131c8bf86ed04ad06b62bb888f0f6606b212ac60b0e0a554a0fbc43d230e269421c91628277436c840825d22d10326029814d087a018409d853f09aa032426381f68277014c0a6843d02761acc048818a8277053402e843900c210f42639181067a152426a925904aa458403084c3027645d4269828c867b01840a681f7a30215240fb8bac835b08c401680ce82eb15bc3af823080a705d400180531e8a05347a480070dda1334386804a82eb014c7a2814d1e92001c37681ad067a3d1c0ba8f4b0e1a) (ReplayFast.packedGroup 6 0x33a017c005005d00360fc8051000a1acc0ce8053039e3a4418e800c80733514048402f82fa09a41a2402383c60a3200dc30f013900160e780230036053421c802b000a378c2638d66800b001421c801b029a008c15d829904ae00ac14382e905120174109823f00be04241cc830b03f24cdc145402b8532094c209402388720af200ec05103de31dc2468034800b006c026814d003e14fc0028051023a002c26a8267070a1ae401440058036053400f853f04ae1de401c803b005e10e400282f903f600748d082770082008c12e8fcb239e46c401588470aee1ae49a091bb0f521eb43ac808f1daa449423985d52ac6063c16140239c42053487f8f9521f244043058e43134a00ac05287a921f616ec14c82bb0eb20b0c1df948f1735007629f8439003e053400d808509a9001600e81f9029a013400f853f004608ac0818257063a012c0028c4e804701a400ec1f9029a077400d804d003a1de421c853f099a00ec01c807d023a095c18d830301b6008c0208d451b2901f6005831507dd008e0b39010803701f456d803f00460134005811d04ee006c32181ab03fe0b34209407d8046013403e800a8037008c026800b003601f60ac805d0c8606d414e816f00f702ec0f2401b80460134005833f023a1afc56d8277081600ec01c803f0c8606ac00d8757030a046c39680cb109601a49ec864b066d01a60fc828b04ad008e00f826706c6008c098830f03f201a4713806f81fe02fc91e8495017901a61b1802315b600e46d7801f04ce04c418781f900ae07ec7e7871d1c5a190a02bc36300a205bc12c8387070a0db4396807b03422a6a011c02300ae02043214057836a190a011c01f047e0d8c028837900f10066074816f0032015c02c80cd039e01bc04a821b01e201ac041806900c2071c1cd8395016a07e403e88530fca00444328129004501be0b7801900b2073c027806f0106002c1cd839503f2569424880a101461e543e387dd0692316a050c4eb0375020e0e7836306fe05440fc406f80ae062a00cc1e5084e007c00c843e80af03a40e7838b09de018404180570b3a05bc20584ef00de01640e78141009a07ec0ee812100fa0814877843903ba07ec02681cf07161d140a680cd279603c41b48b6316b218cc03482fd0ad5020e03781cf0716013c005805909de05bc06280a1029a03340638491029a144c0618e9b01060b9c67740c58bda073c1c5804f0016048424884ef019a030cb0788610f2e4d340f28c5b288a06ea061c491029a144c04181c50a4a14646778ce12702346a041c513037a0bf496b405789de073c1c5806f0e8a01640b78057009e1dfc06181210e2e378434d8513115e1e643c3814f018a03cc0418199038207b45ab94451641015e03780dd00ae148428a806901a6008a06ec4ef039e0e2c0378059019a583c6f0886110ba198c33088ab0f8e01f4078869901ba356c11b8e51288a03e206ec633029a07e431c806901a6378c4dc8023026a38d405a40c389de073c02c814d019a028406180c7ac1e217443187c70f0a031a061c06f039e013c02c81210e8a1dfc277814d0a260374319870d0186007c8e740dd81420e2c34c88af11521e1c3e380c782b60312061c48b0dce340c63794451a2901be02c83f5019a073c2f8806f092a030c629816f01ea012c1c58495091e16a407b80c701b903d6277814d1ace378c28986332c1e4c6c475406f82de12540618059039e314c24780dd039e1254061838b01ea13bc03740f789de1d14330889304821b7c6f040f5892a030c27781cf071619fc0ea81f9092a030c27781cf0716123c2d480590be21d141fa80cd03ae1984184972f112609046f080f701ea22bc36f8839283213f430c852d0951075e247867b0375031e063944503c907561d28060838f0d8c1cd81c703f1069615d8058832b1d4c01e854c831b34841c58ade82a7054c0aa886a82e710fc0b982a2830f196c0fc40378a4a07f431c80371922311c1b5829e806f18e401b885509d2318a081c14d099a075a03cce2703f1016603c810300b212445fb410380f2061c2498102830f123c03c40bf845e0e2c1ba80be803307ec2138779032a1cb400c417d9fda3ff412d8efa82cf09747f9415384264a446db82e902aa47ac0d24127825e084c0b3812f042649ec1088c6501c6084c102817d0e420852066c2070406030a03cc12717de12545f6406f871a018201ac4670fcd007e01a801f058100d698c801d00de10dc21e80cd006a47046a980791192091203cc43d00de4c64afe8035238222dc0f88b85003a0ae4109929123d6249c1224035819a10f421b806f00f200d40a99319087a37440e741538b72131421682a2806b053401a40cd803a01bc0a2403580c2014c01a80cc80f301e400e818680f301bc0a681f9003a4c641488301028a075426483130e1a01e404d81a7031a284203cc0e313da01e4491406f81a2053421e806f02a60b04205840d003e0a64afe85b9116e162c16381e926aa47ec0fa82a31bc649dc47282ac858f08742298de324ee0ab619281f884ff2b645b4415380de053414c82ad00de10dc068814d053207949f9922701c901be21b80d1087a19a415f843700de10dc068843d0cd207e432f85b511ca4c64afe82a326aa016c12c41498292054a037c27f00dd0b0621b82bd84fe05ba15cc2db02dd))) (q (ReplayFast.packedGroup 6 0x10341cc839b071a016430481b9001a378c7018707043a01dc9ba400d800600440068eef0d1206c2016c00303f2002403381a905223b14b658f2702de0a0401682fd0e1a13742348b231bf500b60b78283050207e4033817b066e0a4476296cb005a113c0c990d1005e19fc1c894850aa2228c3c094ff00063bbca7c8f0c805f0e9c05b81e6805b000c8ee838f073a04b4a42859301263fb410490a48037021c0c88c76801f000c04385931e2500260fc800905760e641cd817302810026001800903f2131c012832b02de0a6c0078f151e0a3bbc7818f11075a16fc13d86ed03360fa2007c00302de0a6426380250656196c32c84570986194c4c88259001e017c1d3849b06a2021c04b82e4801f000c0128299025a4b540d383c709ba164c0224009800607e40128009000607e419b8f151e263c3c7778f171e061a2437485bf05a215442cf889d114622943de89090f221fd4786800f053605bc1ff838d02020f9a007c5bf00b209f413d92110576003c2ac805080130cdc14c8009053605bc12f818307320e3441a81a902f60054008c011001b000c830813d04722a72004c29906c6016415d80510012006c00687bb0ffe49f4116874102c5006e0358e0304ea0a1415c400d86c6016415d8009001a006c1c8800480370a1441a81a902f6004628b868915d100360018025053209bc00682371c0601cc13a400d800642d413790b7215208dc374813d143a2b9c56684850051002602c838f000b4f940f24003829a00242668005000608ca004c00500060912002c00903f2073c001801f007600141cd806b001a0a4432c8337008e067c24d844e801b073c004801a800b007c0fc8003000a006c14880111e4e0edc2bb85bf0066011c6f28337005e003475f802d011204cc1c44033803e00141db819f034e00cc26484c5002a22541128a108067026c03181a7000a007c79385bf0aee00ec0fc8003066e00bc263802d29ce3afc44a803308ca1a5c1348f348023006c0fc805d0522000c0028111008e0bf404b8fd51bca0cdc2618ea905ca017c15d840d071a0044332405fadd605ba02ec01f03f2000c00281a700ba0cdc2628d1080bb069c00f8005004f130c688401b853207e4033801b022e000c0bc401b800a007c7938ec526821eb444487af10ee07e400d832f08de00140bd8f270f1a00ea00dc01f007600bc0cb800b88de0712004c1cf0006001417c800b057e0a6400d80d103b60024091825b13320aa4a8a858f0bc6095431392ef035a102c93d87570e69006e005801b0075002e0018ecd00160344134901080433b3c125401b899a0022006c003000a069c03a84571d52130c172966b0f69002e0018005000e0c6c1818ef28013000c18e81f68007007c00481f900ba008400684c3099a002c00d8002801b00340028021057600240fc801f028a1acc081807d0992049c9b282a706250086006800903f2007c20580210c4a133402f40218042003602e800903f2007c00684c3099a006c013800b000702140014027803e00240fc805d001a1334034800506960e8409681a71d4e0792005c297003e006c00580610006174c0138149063615dc1188131229a1ec406b879101fa064c0d381752295003602e8297001207e400f800d057e0a2c098803b1d0a182c055405d801207e400f806d099a006c02e8003039e021618d803a80bb002402e806d0c4a13340fc801f0816017e0e7805f03060abc121406d80ba00240fc801f00da05140a680e3098a1acc08184c905da0aec14c8295142238b4107937b1db21c746988dd280db0174010c00903f2007c0368083039e00140104083881a0d2c0c182b1047501b600f800903f20a2c01d81ce80bb00240fc801f00ba13340a6816f0e5201a60e7805f80760c6c017405d801207e400f8005029a05bc39481cf004337bc01d4009803e00140108009065a0cac0b481cf0576370c4d08e270545002600f802100ba073c01d832900120a5c05483ff05f2001414882bb030605ec0178f27035220d41db88a1005a00cc3d788770fe615441f586890326069c34b405d8042007c00286b3057601f410992d124f61e2c0b881ce80430084195832900120a440b7829b00a20a5c17c801f000a073c01d805d2552007c21f405d800a05ec0178f27076e00b445085bf0f521ec43de87912a6209ec007855880430014b7c8009052e0be400f8005039e370c02f832d0042064c71384c30102002c0018269029246148b9857701f50086004805f0cb600240d381cf003e001402f84c704d61894196816f1e020ac401d8051052e017492f806d026e184c8fe812b0b2e389c26184df0041017e002801f039e3c0401d8051052e0be40a280e30b0e13240d3826b0e1a0174759865700160bd40138269230a2dbc8b4405d810e0172004c2f9003e001402f83ff029a01a4194832b0012477405481cf046a00ec01781a91d8a1ebc0cb93f680d30014034808d065a05a2034c05f057601a432c807d800a007c0e78f0102720a8c6e14069803e00140e7805f05763c040a6814500d2045c0a28005003e073c26496f703e609aa034c7530d5d017e002805f0652477417c832b003e053405482350f5a22243d7887704aa073c01d817b1e4e06a43c68551031216a435c405f82de073c00f80051e020534394405d800e135c029403b800a) (q (ReplayFast.packedGroup 6 0x13340f59068801700040df400980a20de40e7400585460012003c19d00a10016001880e800300040028007081600240da81fb03ba002c0bb8843099a00fc48d80e50825002e0da840b00162b6c22f803f03fe25f4209400b836a07ec47490d11896070429a840d08160be415d829905864dd4b4880c908a50026000800505f200240af85468013000400481df000200240ee80070816001417c843906d214fc0f081e30576104c14c82cb04020fdcaea83a48013001c205800102b20864001800f0002001c2058279073e0564002843904ae0aec14c802b036e0a24209818b056e0ba418585630bf6166ca79863d0e4a037c077822301a6131c025800902960f8c005400f800e00041c982bb2875001e000811d10e605bc0b0815904f2001c03d829c800f000408e815902c20864000811d02b205840b782df05d221cc002805105320aac14087ef12c2095c032802e80030014000800f00220054023840b00360be413984c7002e21a4ab08007039d006e023840b009209ca008c001002a011c007800505f2197c00e8010802b000400a84cd06f50056000800f0816001400a8011099239948fa80a708250056000800f0816001417c801d0cbe13240248e64801f005400d800f02dd006e0008015008e006c00282f902de0e8404b834b06a2091c17284c30cbd0056000800504aa0054081810d0992000c8fa84c5004a0a640108ddf014e0792010c00305f20a1c03f8731286a047c0594015800a00540e0401b8002044c105827905ae001400082f90416044c0b2946b01d602e2008c011039d002600183bd2171000600480010036001400ac1cf098e004600196cb03b2050c0bd8263063e3f72004c4c900030004206801b000a00241ca806b039e004401c84cd182d004644a82f9054e001a004c01b00220024000840b0726055c15d81cf00424b1c1ac86c9094a005414c402180360014266889505f20a9c60b400980360024008c1cf02e620d2004c0010816006c00282f926aa1a140e7800703864cac267400780065b2c4b081b3060a0042000c01b000a0be40b78001000e073c1d4806b11ba0a040704007800205bc028801b000a0be400683df07ba001c10b806b054a0022003c16f05f2001c38693811d3618cc37280210046363a003c05105f20f7c1ee962503462cc41528ad88003006c00282f900020ea403580068013589456c81a2800f073c0b78051000a0be446e8ebf2d960a941ee827f034500060b7801b000a0be49aa92d50002002433f806b072e009ca338006804f05bc14083cd0e4e0a32003c00305f2231c63d89610776049446e810b000e01c482c40098c664b549aa813f02de001417c8363074604bc004802180060d8c02880af09b21ff43ed82f927024e2c37282c506460f441ee82288013000c02880af09b21ff43ed816f05f2002416283231ffe589424a81a280130a6c463936d0776049446e829123b60022000d355027e05bc14d801b000a0be4386802126de09641468001084a2374004402180060084b658aa903a1008602882f92c5258940ec85a905a5006e00d84c90036001401082f9003a00b2010c01b000a0be40138021005b131c32f402784aa001417c87d7004d00861a580eb074100760c182af0562016a00dc01d005a007400280210035007600e8291000a0be40b7803100d600cc1d0834b048e000c179802480670e5c9c94031803a001417c87d707520cd4013c0270cbd00be1e883dd0ed9009e0d38026803b095400e802d872a4e4a00ec255000a0074010c083004249ec0e78003099a1314012810318523a8483a923705c2089c02783e30cf900862628dfd099a000c01282f9060e3a843869075142233040e98b2f14ee16a42748265006e345200ec2550037001417c801b074a0d2c0b98c7a8037102c96a83930541004677782631fb9003e1488a1d03c9001600281ce8013000c098800700624162002c1f900124f648d0800f000a0aec2058399000601641b481e103c6010482e880f04720064633400583f20024001816f023a009421c8005036e0a4414082ab12664fcc0c082e900aa0072002c16f27b20012007c00323424f640268363046e00f4a1d82af04da093c3dd811d00a21ffc0ac829d015e1362004c00303f20024194832f0862004414880671e4e3b140d981a902f6185c00782bb0066040c001805903660884677801b120a00ba00dc0030b3e08f4830400f80ce5b2c0b78281001e0e7403581170035003e0b782ab0522019c76282830502045c0e696cb065e0ca401683a70042003a016c00300a23c9c197815d0aba041c0768251008600b4386850509ba11a46fd402d83de31dc24680a70069004600181f900120cbc19480111e4e5b2c1db81b30ec205ea008c1f900220aec1c6808b2b5609c40f1847f03c90046001800903f20a64023832f065205bc008839d00d61c6c46080250037000c00d4011801207e414c80470652045402f849b001a0054007400d80060092004c1f900120a440338f271d8a0034195801105760e64019829106f600b2019c00308d200be9138dfa805b20d40018ec52d9607140148093032e128a008c00d03f200240b782810182019c148865906565b2c008865b089d004608890d105260e9a006c00903f2019c41a802d00ce05ec0d4833705223b14b6582bb0816) (ReplayFast.packedGroup 5 0x7c0038001002a002c09d81a50062073a000c007000a00040018015047e00ba001c0090003001400a8001005e00540058007027600040d28041039e0e041b3809918da12546344001800a0054003814d006e000409d853f039e135473780030022061c265893902d61bb41bb40038006062a002c007001600140d281cf002a00c409d40058016005409d800f000e00140ca81cf07de0c447374005800e00340058015002604ec007814d007e073c1c0801700562b941068004802f0104019802707de0bfc00e82610041005600581cf1e02001c00d81a4801f001c0058023001a01e40078187039e005409d8019002e043c106802507de39bca938147039612540b6402583f61cdc6d785610585005e03781ce802b001c012810f0016008c0e7800f030e003403c803d002a005c1518a6e804b002c00681cf006a3c02011c04302d1006e592843e8033073c00c818c802f0184a2f8493039500560e7801915be348c69080e71346343464a809f16c1003e0058118801b0694003400b829a0002004c14d000201e2003c00b029a000409d8009029a000403c80068017001c0a6806b0002002c0e781af1e0201147488039001a0ad40168078801b0534000800b039e3a440d78051000e01ac06a8025001a0f7c1ee83ed00462962006c14d0002051412680068017001c0568007029a00040b4813b001200ea003c00701020534000813b0016003a003c14d001a002c0008007005204ea003c14d001a002c00081cf00a206bc0038e91008a0f44029801700360f741ef80150ade16fc13d87bd110a177c2d480b1009e295a006c00d03f1006614d8018808b0a3c02c404382a607e2020c29b024d00fe17c817e807b0cec0fc403b864207e201cc72900b100de0aa81f8806b0a6c10f403385f2112a018c29b0209000e00181ea805f0be42a3402d85f23472015c2f914b900a617c8dcc804f0a6ca1d402580060362011d69900b100860019076803b000c82a401b8006422200bc00321150056001906680230cb40fc400d80160004028816f039e003409d80810392004415482811cde0f4c362401183ba073c0b782151c1a36bc56d82b300ad003e0b98060801b000c000816f0016073c1478f01042a00340408d29211603640a28029098e11ac843400d839e3a44028800d039222fc1c2838707a62accb808aa6801b000c84580032112419c10a829b034e420445687bd110a554a005c00f0016001c0fc800102aa18c4006962d000e07e4028801124be0dc41f0849d1b7d0046028890b1e31003e00082490017000c000813b02d2002c9b2907d0206)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38271 : (runProg 6 (evenMask 217) (s38271,get4 s38271 0) p38271).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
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
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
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
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h82 h84 h86 h88 h94 h98 h100 h104 h106 h108 h112 h120
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u106 (R u100 (R u98 Z1749 98) 100) 106)
  have u114 := (R u106 (R u100 (R u98 Z1752 98) 100) 106)
  have u66 := (R u106 (R u100 (R u98 Z1753 98) 100) 106)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s38271 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,Z7067,(R u1 Z3 1)⟩,⟨(R u15 Z764 15),Z4838,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1627 u24 24),(R Z5517 u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2855 u120 120),Z6248,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z244,Z3799,(R Z7230 u82 82),Z244⟩,⟨(R u86 Z1051 86),Z4967,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2029,(R (R Z5676 u102 102) u112 112),Z2029,Z2029⟩,⟨Z3073,Z6591,Z3073,Z3073⟩⟩,⟨⟨(R Z484 u42 42),Z4114,(R Z7390 u108 108),(R Z484 u42 42)⟩,⟨Z1292,Z5091,Z1292,Z1292⟩,⟨Z2319,(R Z5835 u120 120),Z2319,Z2319⟩,⟨Z3217,(R Z6748 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4606 u102 102) u112 112),Z7683,(R u79 Z646 79)⟩,⟨Z1409,(R Z5236 u84 84),Z1409,Z1409⟩,⟨(R u49 Z2597 49),Z6079,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3378,(R (R Z6906 u82 82) u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3691,Z7114,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4874 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1787 u36 36),(R (R Z5556 u102 102) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2943 113),Z6288,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3847,(R Z7268 u82 82),(R u15 Z308 15)⟩,⟨Z1145,(R Z4993 u102 102),Z1145,Z1145⟩,⟨Z2096,(R Z5719 u102 102),Z2096,Z2096⟩,⟨Z3101,(R Z6655 u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z518 15),(R Z4198 u84 84),(R Z7441 u94 94),(R u15 Z518 15)⟩,⟨Z1308,(R Z5124 u120 120),Z1308,Z1308⟩,⟨Z2362,(R (R Z5869 u112 112) u120 120),Z2362,Z2362⟩,⟨(R u127 Z3251 127),(R Z6774 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z693,Z4706,(R (R Z7726 u94 94) u108 108),Z693⟩,⟨(R Z1441 u84 84),(R (R Z5265 u84 84) u120 120),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨Z2656,Z6120,Z2656,Z2656⟩,⟨Z3460,(R Z6960 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3727,Z7162,(R u65 Z126 65)⟩,⟨Z935,(R Z4901 u120 120),Z935,Z935⟩,⟨Z1871,(R Z5589 u102 102),Z1871,Z1871⟩,⟨(R Z2988 u42 42),Z6436,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u40 Z360 40),Z3881,Z7303,(R u40 Z360 40)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5027 u102 102),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u106 Z2169 106),(R Z5749 u112 112),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3128 63),(R Z6684 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z574,Z4378,(R Z7626 u108 108),Z574⟩,⟨Z1357,(R Z5160 u102 102),Z1357,Z1357⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5984,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3268 63),Z6823,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4748 u120 120),Z7813,(R Z722 u94 94)⟩,⟨Z1491,(R Z5301 u84 84),Z1491,Z1491⟩,⟨(R u49 Z2713 49),Z6160,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3522,(R Z6991 u94 94),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z3760,(R Z7185 u82 82),(R (R Z188 u66 66) u84 84)⟩,⟨Z979,(R Z4926 u84 84),Z979,Z979⟩,⟨(R u40 Z1927 40),(R Z5639 u112 112),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u63 Z3024 63),(R (R Z6516 u94 94) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4018,Z7339,(R u65 Z437 65)⟩,⟨Z1267,(R Z5052 u112 112),Z1267,Z1267⟩,⟨(R Z2237 u108 108),(R (R Z5808 u102 102) u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3186,(R Z6714 u82 82),Z3186,Z3186⟩⟩,⟨⟨Z608,(R Z4478 u102 102),Z7658,Z608⟩,⟨Z1393,(R (R Z5187 u112 112) u120 120),Z1393,Z1393⟩,⟨(R u113 Z2530 113),Z6020,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,(R Z6876 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4781 u84 84) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1516,(R Z5451 u120 120),Z1516,Z1516⟩,⟨(R Z2776 u22 22),(R Z6212 u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3575,(R Z7041 u82 82),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3644,Z7095,(R u1 Z7 1)⟩,⟨(R u15 Z768 15),Z4848,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1631 u24 24),(R Z5523 u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2870,Z6260,Z2870,Z2870⟩⟩,⟨⟨(R Z268 u22 22),Z3813,(R Z7235 u82 82),(R Z268 u22 22)⟩,⟨(R u86 Z1058 86),Z4973,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u40 Z2038 40),(R Z5683 u112 112),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z3085,Z6599,Z3085,Z3085⟩⟩,⟨⟨(R u106 Z489 106),Z4138,Z7395,(R u106 Z489 106)⟩,⟨Z1296,Z5103,Z1296,Z1296⟩,⟨Z2342,Z5855,Z2342,Z2342⟩,⟨(R Z3226 u94 94),(R (R Z6753 u82 82) u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4618 u102 102),Z7687,(R u79 Z657 79)⟩,⟨Z1413,(R (R Z5244 u84 84) u120 120),Z1413,Z1413⟩,⟨(R u113 Z2621 113),(R Z6084 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3412,(R Z6913 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3697,(R Z7119 u94 94),(R u1 Z40 1)⟩,⟨Z878,(R Z4880 u120 120),Z878,Z878⟩,⟨(R u100 Z1797 100),(R Z5563 u120 120),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2953 113),Z6302,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3858,(R (R Z7284 u82 82) u108 108),(R u15 Z320 15)⟩,⟨(R u88 Z1156 88),Z5001,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2108 u42 42),(R Z5723 u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3112,Z6663,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4218 u84 84) u102 102),Z7569,(R u15 Z531 15)⟩,⟨Z1317,Z5130,Z1317,Z1317⟩,⟨(R Z2369 u42 42),Z5891,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3255 127),Z6778,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z697,(R Z4718 u112 112),(R Z7730 u94 94),Z697⟩,⟨(R Z1446 u84 84),(R (R Z5279 u84 84) u102 102),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨Z2665,(R Z6128 u94 94),Z2665,Z2665⟩,⟨Z3488,Z6973,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,(R Z7166 u108 108),(R u65 Z130 65)⟩,⟨Z961,Z4909,Z961,Z961⟩,⟨Z1894,Z5596,Z1894,Z1894⟩,⟨Z2992,(R Z6450 u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u88 Z385 88),Z3886,Z7320,(R u88 Z385 88)⟩,⟨Z1241,(R Z5033 u120 120),Z1241,Z1241⟩,⟨(R u106 (R u98 Z2180 98) 106),(R Z5790 u102 102),(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨(R u127 Z3152 127),Z6692,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z585,(R Z4410 u120 120),(R Z7634 u94 94),Z585⟩,⟨Z1366,(R Z5164 u102 102),Z1366,Z1366⟩,⟨(R u40 Z2465 40),Z5996,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u63 Z3272 63),Z6827,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4757,Z7842,(R u15 Z728 15)⟩,⟨(R Z1495 u94 94),(R Z5306 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2732 113),Z6166,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3539,(R Z7027 u108 108),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3764,(R (R Z7191 u82 82) u94 94),(R u1 Z207 1)⟩,⟨Z986,(R Z4932 u84 84),Z986,Z986⟩,⟨Z1934,(R Z5648 u112 112),Z1934,Z1934⟩,⟨(R u63 Z3037 63),(R Z6524 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4038 u120 120),(R Z7344 u94 94),(R u65 Z447 65)⟩,⟨Z1274,Z5056,Z1274,Z1274⟩,⟨Z2248,(R (R Z5812 u102 102) u112 112),Z2248,Z2248⟩,⟨Z3195,(R Z6726 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R Z615 u108 108),(R Z4518 u102 102),Z7664,(R Z615 u108 108)⟩,⟨Z1397,(R Z5191 u120 120),Z1397,Z1397⟩,⟨(R u113 Z2536 113),Z6028,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3328,Z6883,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z751 79),Z4813,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1525 u22 22),Z5463,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u86 Z2788 86),(R Z6219 u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3589,(R Z7047 u82 82),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,Z7104,(R u1 Z15 1)⟩,⟨(R u79 Z789 79),(R Z4856 u120 120),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5533 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2881 u24 24),Z6272,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z273 u22 22),Z3823,(R (R Z7240 u82 82) u94 94),(R Z273 u22 22)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4979,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u40 Z2045 40),(R Z5695 u120 120),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z3089,(R Z6611 u108 108),Z3089,Z3089⟩⟩,⟨⟨Z497,(R Z4154 u102 102),(R Z7412 u94 94),Z497⟩,⟨Z1300,Z5110,Z1300,Z1300⟩,⟨Z2347,(R Z5859 u112 112),Z2347,Z2347⟩,⟨(R u63 Z3233 63),(R Z6760 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z669,Z4646,(R (R Z7707 u94 94) u108 108),Z669⟩,⟨Z1424,(R (R Z5249 u84 84) u102 102),Z1424,Z1424⟩,⟨(R u113 Z2632 113),Z6096,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3418,Z6920,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3704,(R Z7124 u94 94),(R u1 Z91 1)⟩,⟨(R Z887 u22 22),(R Z4891 u120 120),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u100 Z1801 100),(R Z5577 u112 112),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2961,(R Z6332 u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z335 79),Z3864,(R Z7288 u82 82),(R u79 Z335 79)⟩,⟨(R u88 Z1162 88),(R Z5009 u120 120),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2113 106),(R Z5739 u112 112),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3120 u108 108),Z6672,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4242 u84 84) u120 120),Z7577,(R u79 Z545 79)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5137,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u106 Z2381 106),Z5956,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3259 127),Z6806,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z708,(R Z4734 u84 84),(R Z7788 u108 108),Z708⟩,⟨Z1455,(R (R Z5283 u84 84) u102 102),Z1455,Z1455⟩,⟨(R Z2671 u36 36),Z6147,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3495,Z6978,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3741,Z7172,(R Z163 u36 36)⟩,⟨(R Z965 u84 84),Z4916,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1913,(R Z5605 u120 120),Z1913,Z1913⟩,⟨Z2998,(R Z6476 u108 108),Z2998,Z2998⟩⟩,⟨⟨(R Z401 u104 104),Z3974,Z7329,(R Z401 u104 104)⟩,⟨Z1256,(R Z5043 u112 112),Z1256,Z1256⟩,⟨Z2189,(R Z5794 u102 102),Z2189,Z2189⟩,⟨(R u127 Z3163 127),Z6700,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z590,Z4426,(R Z7639 u94 94),Z590⟩,⟨Z1375,Z5171,Z1375,Z1375⟩,⟨(R u49 Z2511 49),Z6008,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3294 127),(R Z6833 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4764 u112 112),(R Z7847 u108 108),(R u15 Z735 15)⟩,⟨Z1501,(R (R Z5310 u84 84) u120 120),Z1501,Z1501⟩,⟨(R u113 Z2743 113),(R Z6172 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3553,Z7031,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3771,(R Z7218 u82 82),(R u65 Z225 65)⟩,⟨(R Z995 u24 24),(R Z4936 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1944,Z5652,Z1944,Z1944⟩,⟨(R u127 Z3051 127),Z6571,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z455,(R Z4054 u84 84),(R Z7349 u94 94),Z455⟩,⟨Z1283,(R Z5062 u84 84),Z1283,Z1283⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5816 u102 102),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3200,Z6732,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z619 15),(R Z4539 u112 112),Z7674,(R u15 Z619 15)⟩,⟨Z1401,(R Z5222 u84 84),Z1401,Z1401⟩,⟨(R u49 Z2543 49),Z6038,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3353,Z6892,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z755 79),Z4818,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5484 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 Z2815 63),(R Z6231 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3596,(R Z7052 u82 82),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3668,Z7109,(R u65 Z26 65)⟩,⟨Z811,(R Z4870 u102 102),Z811,Z811⟩,⟨Z1782,(R Z5551 u102 102),Z1782,Z1782⟩,⟨(R u49 Z2929 49),Z6280,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3832,(R (R Z7245 u82 82) u94 94),(R u86 Z287 86)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z4988 u120 120),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R u40 (R Z2052 u36 36) 40),(R Z5704 u112 112),(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨Z3095,Z6624,Z3095,Z3095⟩⟩,⟨⟨(R Z506 u66 66),(R Z4175 u112 112),Z7426,(R Z506 u66 66)⟩,⟨Z1304,Z5115,Z1304,Z1304⟩,⟨Z2352,(R (R Z5863 u112 112) u120 120),Z2352,Z2352⟩,⟨(R u63 Z3247 63),Z6764,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z689,Z4686,(R Z7720 u94 94),Z689⟩,⟨Z1432,(R (R Z5259 u84 84) u102 102),Z1432,Z1432⟩,⟨(R u113 Z2636 113),(R Z6104 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3437,Z6930,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R Z7140 u108 108),(R u65 Z115 65)⟩,⟨Z922,Z4897,Z922,Z922⟩,⟨(R u100 (R u98 Z1848 98) 100),(R Z5583 u112 112),(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,⟨Z2978,Z6415,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z344 79),Z3874,(R Z7292 u82 82),(R u79 Z344 79)⟩,⟨Z1181,(R Z5023 u102 102),Z1181,Z1181⟩,⟨Z2128,(R Z5744 u120 120),Z2128,Z2128⟩,⟨Z3124,(R Z6679 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z556 79),(R Z4354 u112 112),(R Z7587 u94 94),(R u79 Z556 79)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5146,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2401,(R Z5964 u82 82),Z2401,Z2401⟩,⟨Z3264,Z6816,Z3264,Z3264⟩⟩,⟨⟨(R Z718 u94 94),Z4740,Z7805,(R Z718 u94 94)⟩,⟨Z1469,(R (R Z5289 u84 84) u120 120),Z1469,Z1469⟩,⟨(R (R (R Z2695 u84 84) u114 114) u120 120),(R Z6152 u108 108),(R (R (R Z2695 u84 84) u114 114) u120 120),(R (R (R Z2695 u84 84) u114 114) u120 120)⟩,⟨Z3506,(R (R Z6987 u94 94) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z172,Z3746,(R (R Z7177 u82 82) u94 94),Z172⟩,⟨Z972,Z4920,Z972,Z972⟩,⟨(R (R Z1920 u97 97) u102 102),(R (R Z5621 u102 102) u112 112),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u106 Z3007 106),(R Z6500 u94 94),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u1 Z421 1),Z3998,Z7334,(R u1 Z421 1)⟩,⟨Z1261,(R Z5047 u112 112),Z1261,Z1261⟩,⟨Z2211,(R (R Z5804 u102 102) u120 120),Z2211,Z2211⟩,⟨Z3175,Z6708,Z3175,Z3175⟩⟩,⟨⟨Z599,(R Z4458 u120 120),Z7652,Z599⟩,⟨Z1388,Z5181,Z1388,Z1388⟩,⟨(R u49 Z2517 49),Z6015,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3318,(R Z6837 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z743 79),(R Z4770 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1507,Z5430,Z1507,Z1507⟩,⟨Z2753,(R (R Z6190 u82 82) u94 94),Z2753,Z2753⟩,⟨Z3563,Z7035,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3793,(R Z7225 u82 82),(R u65 Z233 65)⟩,⟨(R Z1044 u22 22),(R Z4962 u112 112),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2024 u104 104),Z5661,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3062 127),(R Z6583 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z476,(R Z4086 u102 102),(R Z7365 u108 108),Z476⟩,⟨Z1288,(R (R Z5070 u84 84) u120 120),Z1288,Z1288⟩,⟨Z2295,(R Z5828 u112 112),Z2295,Z2295⟩,⟨Z3209,Z6744,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z630 15),Z4551,(R Z7679 u108 108),(R u15 Z630 15)⟩,⟨Z1405,(R Z5229 u84 84),Z1405,Z1405⟩,⟨(R u49 Z2550 49),Z6067,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3372,Z6899,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z760 15),(R Z4829 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5504 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2847 127),Z6242,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3614,(R Z7063 u108 108),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,Z7070,(R u1 Z4 1)⟩,⟨(R u15 Z765 15),(R Z4840 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1628 u24 24),(R Z5518 u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2860,(R Z6250 u94 94),Z2860,Z2860⟩⟩,⟨⟨Z247,Z3800,(R Z7232 u82 82),Z247⟩,⟨(R u86 Z1052 86),Z4968,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u40 Z2032 40),(R (R Z5677 u102 102) u120 120),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z3079,Z6592,Z3079,Z3079⟩⟩,⟨⟨(R Z485 u42 42),Z4118,Z7392,(R Z485 u42 42)⟩,⟨Z1293,(R Z5093 u102 102),Z1293,Z1293⟩,⟨Z2326,(R Z5836 u120 120),Z2326,Z2326⟩,⟨Z3220,(R Z6749 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4609 u102 102) u120 120),Z7684,(R u79 Z647 79)⟩,⟨Z1410,(R (R Z5238 u84 84) u102 102),Z1410,Z1410⟩,⟨(R u49 Z2598 49),Z6080,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3380,(R Z6908 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3692,Z7115,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4875 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1788 u36 36),(R Z5557 u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2946 113),Z6290,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3848,(R Z7269 u82 82),(R u15 Z309 15)⟩,⟨(R Z1151 u24 24),(R Z4998 u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2104 u42 42),(R Z5720 u102 102),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3106,(R Z6656 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z519 15),(R Z4202 u84 84),(R Z7443 u94 94),(R u15 Z519 15)⟩,⟨Z1310,Z5125,Z1310,Z1310⟩,⟨Z2363,(R (R Z5870 u112 112) u120 120),Z2363,Z2363⟩,⟨(R u127 Z3252 127),Z6775,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z694,(R (R Z4709 u112 112) u120 120),(R Z7727 u94 94),Z694⟩,⟨(R Z1442 u84 84),(R Z5266 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2658,Z6122,Z2658,Z2658⟩,⟨Z3463,Z6967,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3729,(R Z7163 u108 108),(R u65 Z127 65)⟩,⟨Z940,(R Z4902 u120 120),Z940,Z940⟩,⟨Z1873,Z5592,Z1873,Z1873⟩,⟨(R Z2989 u42 42),Z6440,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u40 Z366 40),Z3883,Z7304,(R u40 Z366 40)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),(R Z5028 u102 102),(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨(R u106 (R u98 Z2170 98) 106),(R Z5750 u120 120),(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨(R u63 Z3137 63),(R Z6686 u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z579,(R Z4386 u102 102),Z7629,Z579⟩,⟨Z1362,(R (R Z5161 u102 102) u112 112),Z1362,Z1362⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5986 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3269 63),(R Z6824 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z723 u94 94),Z4749,Z7816,(R Z723 u94 94)⟩,⟨Z1492,(R Z5302 u84 84),Z1492,Z1492⟩,⟨(R u49 Z2719 49),Z6163,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3524,(R Z7011 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z194,Z3761,(R Z7186 u82 82),Z194⟩,⟨Z980,(R (R Z4928 u84 84) u102 102),Z980,Z980⟩,⟨(R u40 Z1928 40),(R Z5640 u120 120),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u63 Z3025 63),(R Z6519 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4026,Z7340,(R u65 Z440 65)⟩,⟨Z1268,(R Z5053 u112 112),Z1268,Z1268⟩,⟨(R Z2238 u108 108),(R Z5809 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3190,Z6715,Z3190,Z3190⟩⟩,⟨⟨Z612,(R Z4498 u112 112),Z7659,Z612⟩,⟨Z1394,(R Z5188 u112 112),Z1394,Z1394⟩,⟨(R u113 Z2531 113),Z6022,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3325,Z6878,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z748 79),(R Z4804 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1519,(R Z5455 u102 102),Z1519,Z1519⟩,⟨(R Z2777 u22 22),(R (R Z6214 u82 82) u108 108),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3577,(R (R Z7042 u82 82) u94 94),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3645,(R Z7096 u94 94),(R u1 Z8 1)⟩,⟨(R u79 Z785 79),(R Z4850 u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u88 Z1649 88),(R Z5528 u112 112),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u40 Z2871 40),Z6262,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R Z270 u22 22),Z3814,(R Z7236 u82 82),(R Z270 u22 22)⟩,⟨Z1063,(R Z4975 u112 112),Z1063,Z1063⟩,⟨(R u40 Z2039 40),Z5685,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z3086,Z6600,Z3086,Z3086⟩⟩,⟨⟨Z491,Z4142,Z7396,Z491⟩,⟨Z1297,Z5104,Z1297,Z1297⟩,⟨Z2343,Z5856,Z2343,Z2343⟩,⟨(R Z3227 u94 94),(R Z6756 u82 82),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z658 79),Z4630,(R (R Z7700 u94 94) u108 108),(R u79 Z658 79)⟩,⟨Z1414,(R Z5245 u84 84),Z1414,Z1414⟩,⟨(R u113 Z2622 113),Z6087,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3413,(R Z6914 u82 82),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3699,(R Z7120 u94 94),(R u1 Z41 1)⟩,⟨Z879,Z4881,Z879,Z879⟩,⟨(R u100 Z1798 100),(R Z5573 u112 112),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2955 113),(R Z6307 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3860,(R (R Z7285 u82 82) u108 108),(R u79 Z328 79)⟩,⟨(R u88 Z1158 88),(R Z5003 u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2109,(R Z5724 u102 102),Z2109,Z2109⟩,⟨Z3115,Z6664,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z539 79),(R Z4230 u84 84),(R Z7573 u108 108),(R u79 Z539 79)⟩,⟨Z1318,(R Z5134 u112 112),Z1318,Z1318⟩,⟨(R Z2370 u42 42),(R Z5935 u108 108),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3256 127),Z6781,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z702,(R Z4722 u120 120),(R Z7731 u94 94),Z702⟩,⟨Z1447,(R (R Z5280 u84 84) u102 102),Z1447,Z1447⟩,⟨(R Z2668 u36 36),Z6135,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3489,Z6974,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z139,Z3735,Z7168,Z139⟩,⟨Z962,Z4910,Z962,Z962⟩,⟨Z1896,Z5597,Z1896,Z1896⟩,⟨(R u106 Z2994 106),Z6460,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u88 Z391 88),Z3927,(R Z7321 u94 94),(R u88 Z391 88)⟩,⟨Z1242,Z5034,Z1242,Z1242⟩,⟨(R u106 Z2181 106),(R Z5791 u102 102),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3153 127),Z6695,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z586,Z4418,(R Z7635 u94 94),Z586⟩,⟨Z1369,Z5166,Z1369,Z1369⟩,⟨Z2477,Z5998,Z2477,Z2477⟩,⟨(R u63 Z3273 63),Z6828,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4759 u102 102),(R Z7843 u108 108),(R u15 Z731 15)⟩,⟨(R Z1496 u94 94),(R (R (R Z5307 u84 84) u112 112) u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2733 113),Z6167,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3540,(R Z7028 u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3765,(R Z7199 u82 82),(R u1 Z211 1)⟩,⟨Z990,(R (R Z4933 u84 84) u112 112),Z990,Z990⟩,⟨(R u40 Z1938 40),(R Z5649 u112 112),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u127 Z3045 127),(R Z6530 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4042,(R Z7345 u94 94),(R u65 Z449 65)⟩,⟨Z1277,(R Z5059 u84 84),Z1277,Z1277⟩,⟨Z2249,(R (R Z5813 u102 102) u112 112),Z2249,Z2249⟩,⟨Z3196,Z6727,Z3196,Z3196⟩⟩,⟨⟨(R Z616 u108 108),Z4522,Z7665,(R Z616 u108 108)⟩,⟨Z1398,Z5192,Z1398,Z1398⟩,⟨(R u113 Z2538 113),Z6031,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3345,(R Z6884 u82 82),Z3345,Z3345⟩⟩,⟨⟨(R u79 Z752 79),Z4814,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1526 u22 22),(R Z5475 u102 102),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R (R (R Z2800 u102 102) u114 114) u120 120),(R Z6220 u82 82),(R (R (R Z2800 u102 102) u114 114) u120 120),(R (R (R Z2800 u102 102) u114 114) u120 120)⟩,⟨Z3591,(R (R Z7048 u82 82) u108 108),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,Z7105,(R u1 Z18 1)⟩,⟨(R u79 Z790 79),Z4857,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5538 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2912,(R Z6274 u108 108),Z2912,Z2912⟩⟩,⟨⟨Z275,Z3828,(R (R Z7242 u82 82) u94 94),Z275⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4980,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u40 Z2046 40),Z5701,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z3091,(R Z6612 u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u106 Z498 106),Z4166,Z7422,(R u106 Z498 106)⟩,⟨Z1301,(R Z5111 u112 112),Z1301,Z1301⟩,⟨Z2348,(R Z5860 u120 120),Z2348,Z2348⟩,⟨(R u63 Z3237 63),(R Z6761 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z671,Z4674,(R Z7708 u94 94),Z671⟩,⟨Z1426,(R (R Z5254 u84 84) u112 112),Z1426,Z1426⟩,⟨(R u113 Z2633 113),Z6099,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3420,(R Z6921 u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3706,(R Z7125 u94 94),(R u1 Z92 1)⟩,⟨Z888,Z4892,Z888,Z888⟩,⟨Z1808,Z5580,Z1808,Z1808⟩,⟨Z2965,Z6336,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z340 79),Z3866,(R Z7289 u82 82),(R u79 Z340 79)⟩,⟨(R u88 Z1165 88),Z5010,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u106 Z2115 106),(R Z5740 u120 120),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3121 u108 108),(R Z6674 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4246 u84 84),(R (R Z7583 u94 94) u108 108),(R u79 Z550 79)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5139 u102 102),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2384,Z5958,Z2384,Z2384⟩,⟨(R u127 Z3260 127),(R Z6807 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z710,Z4737,(R Z7790 u108 108),Z710⟩,⟨Z1456,(R (R Z5284 u84 84) u102 102),Z1456,Z1456⟩,⟨(R Z2672 u36 36),Z6148,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3496,Z6979,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3742,(R Z7173 u82 82),(R Z164 u36 36)⟩,⟨(R Z966 u84 84),(R Z4917 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1917,Z5606,Z1917,Z1917⟩,⟨(R u106 Z3001 106),Z6480,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z406,Z3978,Z7330,Z406⟩,⟨Z1257,(R Z5044 u120 120),Z1257,Z1257⟩,⟨Z2191,(R Z5795 u102 102),Z2191,Z2191⟩,⟨(R u127 Z3164 127),Z6702,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z591,(R Z4434 u102 102),(R Z7640 u94 94),Z591⟩,⟨Z1376,Z5178,Z1376,Z1376⟩,⟨(R u49 Z2514 49),(R Z6010 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3297 127),(R (R Z6834 u94 94) u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4765 u120 120),(R Z7848 u108 108),(R u15 Z737 15)⟩,⟨Z1503,(R (R Z5311 u84 84) u120 120),Z1503,Z1503⟩,⟨(R u113 Z2744 113),(R Z6184 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3557,Z7032,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3773,(R (R Z7222 u82 82) u108 108),(R u65 Z226 65)⟩,⟨Z1023,Z4954,Z1023,Z1023⟩,⟨Z1977,(R Z5654 u102 102),Z1977,Z1977⟩,⟨(R u127 Z3056 127),Z6572,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z459,Z4066,(R Z7350 u94 94),Z459⟩,⟨Z1285,(R (R Z5064 u84 84) u102 102),Z1285,Z1285⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z5824 u112 112),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3201,Z6735,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z620 15),(R Z4542 u120 120),Z7675,(R u15 Z620 15)⟩,⟨Z1402,(R Z5223 u84 84),Z1402,Z1402⟩,⟨(R u49 Z2545 49),Z6040,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3355,Z6895,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z757 79),(R Z4822 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5495 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 Z2824 63),(R Z6232 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3602,Z7055,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3670,Z7110,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4871 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1783,(R Z5553 u102 102),Z1783,Z1783⟩,⟨(R u49 Z2932 49),Z6282,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),Z3841,(R (R Z7246 u82 82) u94 94),(R (R Z295 u66 66) u102 102)⟩,⟨Z1129,Z4989,Z1129,Z1129⟩,⟨(R u40 (R Z2053 u36 36) 40),(R Z5706 u120 120),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨Z3096,Z6627,Z3096,Z3096⟩⟩,⟨⟨Z512,(R Z4178 u120 120),(R Z7429 u108 108),Z512⟩,⟨Z1305,Z5116,Z1305,Z1305⟩,⟨Z2356,(R Z5864 u112 112),Z2356,Z2356⟩,⟨(R u127 Z3248 127),Z6766,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z690,Z4690,(R (R Z7723 u94 94) u108 108),Z690⟩,⟨Z1433,(R Z5260 u84 84),Z1433,Z1433⟩,⟨Z2645,Z6106,Z2645,Z2645⟩,⟨Z3451,Z6934,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3724,Z7144,(R u65 Z116 65)⟩,⟨Z923,(R (R Z4898 u112 112) u120 120),Z923,Z923⟩,⟨(R u100 Z1854 100),(R Z5584 u120 120),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2983,Z6416,Z2983,Z2983⟩⟩,⟨⟨(R u79 Z346 79),Z3875,Z7294,(R u79 Z346 79)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5024 u102 102),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2135 u97 97),Z5746,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u63 Z3125 63),(R Z6680 u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4358 u120 120),Z7604,(R u79 Z557 79)⟩,⟨Z1341,Z5147,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5966,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3265 63),Z6817,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z719,(R Z4742 u102 102),(R Z7809 u108 108),Z719⟩,⟨Z1470,(R Z5290 u84 84),Z1470,Z1470⟩,⟨Z2700,Z6155,Z2700,Z2700⟩,⟨Z3512,(R Z6988 u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3756,(R Z7180 u82 82),(R u100 Z174 100)⟩,⟨Z973,(R Z4923 u84 84),Z973,Z973⟩,⟨(R (R Z1922 u97 97) u102 102),(R (R Z5622 u102 102) u120 120),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u106 Z3010 106),(R Z6511 u94 94),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u1 Z424 1),Z4002,Z7335,(R u1 Z424 1)⟩,⟨Z1262,Z5049,Z1262,Z1262⟩,⟨Z2212,(R Z5805 u102 102),Z2212,Z2212⟩,⟨Z3177,Z6711,Z3177,Z3177⟩⟩,⟨⟨Z602,Z4462,(R Z7655 u108 108),Z602⟩,⟨Z1389,(R Z5183 u112 112),Z1389,Z1389⟩,⟨(R u49 Z2518 49),Z6016,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3319,(R Z6838 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4775 u84 84) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1510,Z5431,Z1510,Z1510⟩,⟨Z2755,(R (R Z6192 u82 82) u94 94),Z2755,Z2755⟩,⟨Z3566,Z7036,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3794,(R Z7226 u82 82),(R u65 Z237 65)⟩,⟨(R Z1045 u22 22),(R Z4963 u120 120),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2025 u104 104),Z5662,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3063 127),(R Z6584 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z480,Z4098,(R Z7372 u108 108),Z480⟩,⟨Z1289,(R Z5071 u84 84),Z1289,Z1289⟩,⟨Z2300,(R (R Z5832 u112 112) u120 120),Z2300,Z2300⟩,⟨Z3211,Z6745,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z632 15),(R Z4590 u102 102),(R Z7680 u108 108),(R u15 Z632 15)⟩,⟨Z1406,(R (R Z5231 u84 84) u112 112),Z1406,Z1406⟩,⟨Z2594,Z6068,Z2594,Z2594⟩,⟨Z3373,Z6900,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z761 15),(R Z4834 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5505 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2849 127),Z6243,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3615,Z7064,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R Z7071 u94 94),(R u1 Z5 1)⟩,⟨(R u15 Z766 15),(R Z4845 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1629,Z5520,Z1629,Z1629⟩,⟨(R u40 Z2862 40),(R Z6252 u94 94),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨Z249,Z3810,(R (R Z7233 u82 82) u108 108),Z249⟩,⟨(R u86 Z1053 86),(R Z4970 u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u40 Z2033 40),(R Z5678 u102 102),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z3080,Z6595,Z3080,Z3080⟩⟩,⟨⟨Z486,(R Z4122 u84 84),Z7393,Z486⟩,⟨Z1294,(R Z5098 u112 112),Z1294,Z1294⟩,⟨Z2330,(R Z5853 u112 112),Z2330,Z2330⟩,⟨Z3224,(R Z6751 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4610 u102 102) u120 120),Z7685,(R u79 Z648 79)⟩,⟨Z1411,(R Z5239 u84 84),Z1411,Z1411⟩,⟨(R u49 Z2610 49),(R Z6082 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3395,(R Z6911 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3694,Z7116,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4877,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1789 u36 36),(R Z5558 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2947 113),Z6291,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3849,(R Z7280 u82 82),(R u15 Z314 15)⟩,⟨(R Z1153 u24 24),(R Z4999 u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2105 u42 42),(R (R Z5721 u102 102) u112 112),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3108,Z6659,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z524 15),(R Z4206 u84 84),(R Z7480 u108 108),(R u15 Z524 15)⟩,⟨Z1311,Z5127,Z1311,Z1311⟩,⟨Z2364,(R Z5871 u112 112),Z2364,Z2364⟩,⟨(R u127 Z3253 127),Z6776,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z695,(R (R Z4710 u112 112) u120 120),(R Z7728 u94 94),Z695⟩,⟨(R Z1444 u84 84),(R Z5267 u84 84),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2660,Z6124,Z2660,Z2660⟩,⟨Z3465,Z6970,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3730,(R Z7164 u108 108),(R u65 Z128 65)⟩,⟨Z941,(R Z4904 u84 84),Z941,Z941⟩,⟨Z1892,(R Z5594 u112 112),Z1892,Z1892⟩,⟨(R Z2990 u42 42),Z6446,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z374 u24 24),Z3884,Z7305,(R Z374 u24 24)⟩,⟨Z1235,Z5030,Z1235,Z1235⟩,⟨(R u106 (R u98 Z2171 98) 106),(R Z5751 u120 120),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨(R u63 Z3140 63),(R Z6687 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z580,Z4402,Z7631,Z580⟩,⟨Z1363,(R (R Z5162 u102 102) u120 120),Z1363,Z1363⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5988 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3270 63),Z6825,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4754,Z7817,(R u15 Z726 15)⟩,⟨Z1493,(R (R Z5303 u84 84) u112 112),Z1493,Z1493⟩,⟨(R u113 Z2727 113),Z6164,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3525,Z7012,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3762,(R Z7187 u82 82),(R u1 Z200 1)⟩,⟨Z984,(R Z4929 u84 84),Z984,Z984⟩,⟨Z1932,(R Z5643 u112 112),Z1932,Z1932⟩,⟨(R u63 Z3031 63),(R Z6520 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4030,Z7341,(R u65 Z441 65)⟩,⟨Z1271,(R Z5054 u120 120),Z1271,Z1271⟩,⟨(R Z2240 u108 108),(R Z5810 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3192,Z6719,Z3192,Z3192⟩⟩,⟨⟨(R Z613 u108 108),(R Z4502 u120 120),(R Z7662 u108 108),(R Z613 u108 108)⟩,⟨Z1395,(R Z5189 u112 112),Z1395,Z1395⟩,⟨(R u113 Z2533 113),Z6023,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3326,Z6881,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z749 79),(R Z4809 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1521 u22 22),(R Z5460 u112 112),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R Z2778 u22 22),(R (R Z6215 u82 82) u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3578,(R Z7044 u82 82),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3647,Z7098,(R u1 Z9 1)⟩,⟨(R u79 Z786 79),Z4851,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u88 Z1650 88),(R Z5529 u120 120),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u40 Z2873 40),Z6264,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R Z271 u22 22),Z3816,(R Z7237 u82 82),(R Z271 u22 22)⟩,⟨Z1064,(R Z4976 u120 120),Z1064,Z1064⟩,⟨(R u40 Z2040 40),Z5686,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3087,Z6608,Z3087,Z3087⟩⟩,⟨⟨(R u106 Z492 106),Z4146,Z7397,(R u106 Z492 106)⟩,⟨Z1298,(R Z5106 u102 102),Z1298,Z1298⟩,⟨Z2344,(R (R Z5857 u112 112) u120 120),Z2344,Z2344⟩,⟨(R Z3228 u94 94),(R Z6758 u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4634 u112 112),(R Z7702 u94 94),(R u79 Z659 79)⟩,⟨Z1421,(R Z5246 u84 84),Z1421,Z1421⟩,⟨(R u113 Z2623 113),Z6088,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3415,(R Z6915 u82 82),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3701,(R Z7122 u94 94),(R u1 Z43 1)⟩,⟨(R Z885 u22 22),Z4882,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u100 Z1799 100),(R Z5574 u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2956 113),Z6316,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3861,(R (R Z7286 u82 82) u108 108),(R u79 Z331 79)⟩,⟨(R u88 Z1159 88),Z5006,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2110 106),(R Z5728 u112 112),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3118 u108 108),Z6667,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4234 u84 84),Z7574,(R u79 Z543 79)⟩,⟨Z1324,(R Z5135 u120 120),Z1324,Z1324⟩,⟨(R Z2373 u42 42),Z5947,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3257 127),(R Z6782 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z704,(R Z4726 u120 120),(R Z7732 u94 94),Z704⟩,⟨Z1452,(R (R (R Z5281 u84 84) u102 102) u112 112),Z1452,Z1452⟩,⟨Z2669,Z6136,Z2669,Z2669⟩,⟨Z3491,Z6976,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3737,Z7169,Z141⟩,⟨Z963,(R Z4912 u102 102),Z963,Z963⟩,⟨Z1911,(R Z5599 u102 102),Z1911,Z1911⟩,⟨Z2995,Z6472,Z2995,Z2995⟩⟩,⟨⟨(R u88 Z393 88),(R Z3939 u102 102),Z7324,(R u88 Z393 88)⟩,⟨Z1247,Z5035,Z1247,Z1247⟩,⟨(R u106 (R u98 Z2182 98) 106),(R (R Z5792 u102 102) u112 112),(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨(R u127 Z3154 127),Z6696,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z588,Z4419,(R Z7637 u94 94),Z588⟩,⟨Z1370,(R Z5168 u112 112),Z1370,Z1370⟩,⟨(R u49 Z2509 49),Z6000,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3274 63),(R Z6830 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4760,(R Z7845 u108 108),(R u15 Z732 15)⟩,⟨(R Z1497 u94 94),(R (R Z5308 u84 84) u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2738 113),Z6168,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3542,(R Z7029 u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3767,(R Z7215 u82 82),(R u1 Z213 1)⟩,⟨(R Z991 u24 24),(R (R Z4934 u84 84) u120 120),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u40 Z1939 40),(R Z5650 u120 120),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u127 Z3049 127),(R Z6531 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4046,(R Z7347 u94 94),(R u65 Z450 65)⟩,⟨Z1280,(R Z5060 u84 84),Z1280,Z1280⟩,⟨Z2252,(R (R Z5814 u102 102) u120 120),Z2252,Z2252⟩,⟨Z3197,Z6728,Z3197,Z3197⟩⟩,⟨⟨(R Z617 u108 108),Z4534,Z7666,(R Z617 u108 108)⟩,⟨Z1399,(R Z5210 u84 84),Z1399,Z1399⟩,⟨(R (R u113 (R Z2540 u97 97) 113) u114 114),Z6032,(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R u113 (R Z2540 u97 97) 113) u114 114)⟩,⟨Z3351,Z6889,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z753 79),Z4815,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1553,(R (R Z5477 u102 102) u112 112),Z1553,Z1553⟩,⟨Z2806,(R Z6222 u82 82),Z2806,Z2806⟩,⟨Z3593,(R Z7050 u82 82),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3663,Z7106,(R u65 Z24 65)⟩,⟨(R u79 Z792 79),Z4858,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5539 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2920 49),(R Z6276 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u86 Z276 86),Z3829,(R (R (R Z7243 u82 82) u94 94) u108 108),(R u86 Z276 86)⟩,⟨(R u86 Z1112 86),(R Z4982 u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u40 Z2050 40),(R (R Z5702 u112 112) u120 120),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z3093,Z6616,Z3093,Z3093⟩⟩,⟨⟨(R u106 Z501 106),Z4170,(R Z7423 u94 94),(R u106 Z501 106)⟩,⟨Z1302,(R Z5112 u120 120),Z1302,Z1302⟩,⟨Z2350,(R Z5861 u120 120),Z2350,Z2350⟩,⟨(R u63 Z3238 63),(R Z6762 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z679,(R Z4678 u112 112),(R Z7709 u94 94),Z679⟩,⟨Z1427,(R (R Z5255 u84 84) u120 120),Z1427,Z1427⟩,⟨(R u113 Z2634 113),Z6100,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3432,(R Z6927 u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,(R Z7126 u94 94),(R u1 Z104 1)⟩,⟨(R Z889 u22 22),(R Z4894 u112 112),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z1817 u97 97),(R (R Z5581 u112 112) u120 120),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2966,Z6340,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z341 79),Z3868,(R Z7290 u82 82),(R u79 Z341 79)⟩,⟨Z1167,Z5011,Z1167,Z1167⟩,⟨(R u106 Z2116 106),Z5741,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3122 u108 108),(R Z6675 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4250 u84 84),(R Z7584 u94 94),(R u79 Z551 79)⟩,⟨(R Z1337 u94 94),(R Z5144 u112 112),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u106 Z2393 106),Z5960,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3261 127),Z6810,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z712,Z4738,Z7795,Z712⟩,⟨Z1464,(R Z5286 u84 84),Z1464,Z1464⟩,⟨(R Z2673 u36 36),(R Z6150 u108 108),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3498,Z6980,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3743,(R Z7175 u82 82),(R Z165 u36 36)⟩,⟨(R Z967 u84 84),(R Z4918 u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1918 u97 97) u102 102),Z5607,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u106 Z3003 106),Z6482,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z414 1),(R Z3982 u84 84),Z7331,(R u1 Z414 1)⟩,⟨Z1259,Z5045,Z1259,Z1259⟩,⟨Z2192,(R Z5802 u102 102),Z2192,Z2192⟩,⟨(R u127 Z3165 127),Z6704,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z593,Z4450,(R Z7641 u94 94),Z593⟩,⟨Z1381,(R Z5179 u112 112),Z1381,Z1381⟩,⟨(R u49 Z2515 49),(R Z6011 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R (R Z3316 u112 112) u120 120),(R Z6835 u94 94),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u15 Z741 15),Z4766,Z7850,(R u15 Z741 15)⟩,⟨Z1504,(R Z5312 u84 84),Z1504,Z1504⟩,⟨(R u113 Z2745 113),(R Z6186 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3559,Z7033,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3774,(R Z7223 u82 82),(R u65 Z227 65)⟩,⟨Z1037,(R Z4957 u102 102),Z1037,Z1037⟩,⟨(R u40 Z1978 40),(R Z5659 u112 112),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z3057 127),Z6579,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z462,Z4070,(R Z7351 u94 94),Z462⟩,⟨Z1286,(R Z5068 u84 84),Z1286,Z1286⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5825 u120 120),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3203,Z6736,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z621 15),Z4546,Z7676,(R u15 Z621 15)⟩,⟨Z1403,(R Z5224 u84 84),Z1403,Z1403⟩,⟨(R u49 Z2546 49),Z6051,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3357,(R Z6896 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z758,(R Z4823 u120 120),Z758,Z758⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5497,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z2826 63),Z6234,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3604,Z7056,Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3689,Z7112,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4872 u102 102) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1785,(R Z5554 u102 102),Z1785,Z1785⟩,⟨Z2935,Z6283,Z2935,Z2935⟩⟩,⟨⟨Z300,Z3842,(R (R Z7247 u82 82) u94 94),Z300⟩,⟨Z1141,Z4990,Z1141,Z1141⟩,⟨(R u40 (R Z2056 u36 36) 40),Z5707,(R u40 (R Z2056 u36 36) 40),(R u40 (R Z2056 u36 36) 40)⟩,⟨Z3097,Z6628,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z513 15),Z4182,Z7430,(R u15 Z513 15)⟩,⟨Z1306,(R Z5118 u102 102),Z1306,Z1306⟩,⟨Z2357,(R Z5865 u112 112),Z2357,Z2357⟩,⟨(R u127 Z3249 127),Z6767,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z691,(R Z4694 u112 112),(R (R Z7724 u94 94) u108 108),Z691⟩,⟨Z1436,(R Z5262 u84 84),Z1436,Z1436⟩,⟨Z2647,Z6108,Z2647,Z2647⟩,⟨Z3452,(R Z6935 u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3725,Z7149,(R u65 Z117 65)⟩,⟨Z924,(R Z4899 u112 112),Z924,Z924⟩,⟨(R u100 (R u98 Z1860 98) 100),(R Z5585 u120 120),(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,⟨(R Z2986 u42 42),Z6428,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z349,Z3878,Z7295,Z349⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5025 u102 102) u112 112),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u106 (R u98 Z2167 98) 106),(R (R Z5747 u112 112) u120 120),(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,⟨(R u63 Z3126 63),(R Z6682 u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z562,Z4370,Z7611,Z562⟩,⟨Z1343,(R Z5157 u102 102),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5968,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3266 63),(R Z6818 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4745,(R Z7810 u108 108),(R Z720 u94 94)⟩,⟨Z1471,(R (R Z5299 u84 84) u112 112),Z1471,Z1471⟩,⟨(R u49 Z2706 49),Z6156,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3517,(R Z6989 u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3758,(R (R Z7183 u82 82) u108 108),(R u100 Z176 100)⟩,⟨Z974,(R Z4924 u84 84),Z974,Z974⟩,⟨(R Z1923 u97 97),(R Z5623 u102 102),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z3013 u114 114),(R (R Z6514 u94 94) u108 108),(R Z3013 u114 114),(R Z3013 u114 114)⟩⟩,⟨⟨(R u1 Z426 1),Z4006,Z7337,(R u1 Z426 1)⟩,⟨Z1264,Z5050,Z1264,Z1264⟩,⟨Z2214,(R Z5806 u102 102),Z2214,Z2214⟩,⟨Z3184,Z6712,Z3184,Z3184⟩⟩,⟨⟨Z603,Z4466,Z7656,Z603⟩,⟨Z1390,Z5185,Z1390,Z1390⟩,⟨(R u49 Z2522 49),Z6018,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3320,Z6860,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z745 79),(R Z4776 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1512,Z5443,Z1512,Z1512⟩,⟨Z2767,(R Z6200 u82 82),Z2767,Z2767⟩,⟨Z3572,(R Z7037 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3795,(R (R Z7227 u82 82) u94 94),(R u65 Z238 65)⟩,⟨(R Z1046 u22 22),Z4964,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2027 u104 104),(R Z5672 u102 102),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3068,Z6587,Z3068,Z3068⟩⟩,⟨⟨(R Z481 u42 42),(R Z4106 u112 112),Z7375,(R Z481 u42 42)⟩,⟨Z1290,(R Z5072 u84 84),Z1290,Z1290⟩,⟨Z2301,(R Z5833 u112 112),Z2301,Z2301⟩,⟨Z3214,Z6746,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z634 15),(R Z4598 u102 102),(R Z7681 u108 108),(R u15 Z634 15)⟩,⟨Z1407,(R (R Z5232 u84 84) u120 120),Z1407,Z1407⟩,⟨(R u49 Z2595 49),Z6071,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3375,(R Z6901 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z762 15),(R Z4835 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5509,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2850 127),Z6244,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3616,Z7065,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,Z7081,(R u1 Z6 1)⟩,⟨(R u15 Z767 15),(R Z4846 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1630 u24 24),Z5521,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u40 Z2865 40),Z6258,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨Z262,Z3811,(R Z7234 u82 82),Z262⟩,⟨(R u86 Z1057 86),Z4971,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u40 Z2034 40),(R Z5679 u102 102),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z3082,Z6596,Z3082,Z3082⟩⟩,⟨⟨Z488,Z4134,Z7394,Z488⟩,⟨Z1295,Z5102,Z1295,Z1295⟩,⟨Z2339,(R Z5854 u120 120),Z2339,Z2339⟩,⟨(R Z3225 u94 94),(R Z6752 u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4614 u102 102),Z7686,(R u79 Z656 79)⟩,⟨Z1412,(R (R Z5243 u84 84) u112 112),Z1412,Z1412⟩,⟨Z2619,(R Z6083 u108 108),Z2619,Z2619⟩,⟨Z3397,(R (R Z6912 u82 82) u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3696,Z7117,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4879 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1796 100),(R Z5562 u112 112),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2952 113),Z6292,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3854,(R Z7282 u82 82),(R u15 Z317 15)⟩,⟨(R Z1154 u24 24),Z5000,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2107 u42 42),(R (R Z5722 u102 102) u120 120),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3110,Z6660,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z529 15),(R Z4210 u84 84),(R Z7567 u94 94),(R u15 Z529 15)⟩,⟨Z1314,(R Z5129 u102 102),Z1314,Z1314⟩,⟨Z2368,Z5890,Z2368,Z2368⟩,⟨(R u127 Z3254 127),Z6777,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z696,(R Z4714 u112 112),(R Z7729 u94 94),Z696⟩,⟨(R Z1445 u84 84),(R (R Z5277 u84 84) u102 102),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2662,(R Z6126 u94 94),Z2662,Z2662⟩,⟨Z3467,(R Z6971 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3732,(R Z7165 u108 108),(R u65 Z129 65)⟩,⟨Z960,Z4907,Z960,Z960⟩,⟨Z1893,(R Z5595 u120 120),Z1893,Z1893⟩,⟨(R Z2991 u42 42),Z6447,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u88 Z382 88),Z3885,Z7306,(R u88 Z382 88)⟩,⟨Z1236,(R Z5032 u112 112),Z1236,Z1236⟩,⟨(R u106 (R u98 Z2179 98) 106),Z5752,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨(R u127 Z3151 127),(R Z6688 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z581,(R Z4406 u112 112),Z7632,Z581⟩,⟨Z1364,(R Z5163 u102 102),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5994,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3271 63),Z6826,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4756,Z7841,(R u15 Z727 15)⟩,⟨(R Z1494 u94 94),(R (R Z5304 u84 84) u120 120),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2731 113),Z6165,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3536,Z7024,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3763,(R Z7190 u82 82),(R u1 Z201 1)⟩,⟨Z985,(R Z4931 u84 84),Z985,Z985⟩,⟨Z1933,(R (R Z5647 u112 112) u120 120),Z1933,Z1933⟩,⟨(R u63 Z3036 63),(R Z6522 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4034 u112 112),Z7342,(R u65 Z446 65)⟩,⟨Z1273,(R Z5055 u120 120),Z1273,Z1273⟩,⟨Z2241,(R (R (R Z5811 u102 102) u112 112) u120 120),Z2241,Z2241⟩,⟨Z3194,(R Z6720 u94 94),Z3194,Z3194⟩⟩,⟨⟨(R Z614 u108 108),Z4510,Z7663,(R Z614 u108 108)⟩,⟨Z1396,(R Z5190 u120 120),Z1396,Z1396⟩,⟨(R u113 Z2534 113),Z6027,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3327,Z6882,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z750 79),(R Z4810 u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1522 u22 22),(R Z5461 u120 120),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R Z2779 u22 22),(R (R Z6216 u82 82) u108 108),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3579,(R Z7045 u82 82),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R Z7102 u108 108),(R u1 Z12 1)⟩,⟨(R u79 Z787 79),(R Z4855 u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1655 u94 94),Z5531,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u40 Z2876 40),Z6270,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R Z272 u22 22),Z3817,(R (R Z7239 u82 82) u94 94),(R Z272 u22 22)⟩,⟨Z1075,Z4978,Z1075,Z1075⟩,⟨(R u40 Z2044 40),(R Z5694 u112 112),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z3088,(R Z6610 u108 108),Z3088,Z3088⟩⟩,⟨⟨(R u106 Z495 106),Z4147,Z7411,(R u106 Z495 106)⟩,⟨Z1299,Z5109,Z1299,Z1299⟩,⟨Z2345,(R Z5858 u112 112),Z2345,Z2345⟩,⟨(R Z3229 u94 94),(R (R Z6759 u82 82) u108 108),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4638 u120 120),(R Z7704 u94 94),(R u79 Z660 79)⟩,⟨Z1423,(R Z5247 u84 84),Z1423,Z1423⟩,⟨(R u113 Z2624 113),Z6092,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3417,(R Z6916 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z88,Z3703,(R (R Z7123 u94 94) u108 108),Z88⟩,⟨(R Z886 u22 22),(R Z4890 u112 112),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u100 Z1800 100),Z5576,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2958 113),(R Z6330 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3863,(R Z7287 u82 82),(R u79 Z334 79)⟩,⟨(R u88 Z1161 88),(R Z5008 u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2112 106),(R Z5729 u120 120),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3119,Z6671,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4238 u84 84) u112 112),Z7575,(R u79 Z544 79)⟩,⟨Z1330,Z5136,Z1330,Z1330⟩,⟨(R u106 Z2380 106),Z5954,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3258 127),Z6790,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z706,Z4730,Z7773,Z706⟩,⟨Z1454,(R (R (R Z5282 u84 84) u102 102) u120 120),Z1454,Z1454⟩,⟨(R Z2670 u36 36),Z6140,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3493,(R Z6977 u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z158,Z3739,Z7171,Z158⟩,⟨(R Z964 u84 84),Z4915,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1912,(R Z5604 u112 112),Z1912,Z1912⟩,⟨(R u106 Z2997 106),(R Z6474 u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u88 Z396 88),(R Z3959 u112 112),Z7328,(R u88 Z396 88)⟩,⟨Z1248,Z5042,Z1248,Z1248⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z5793 u102 102) u120 120),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3162 127),Z6699,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z589,Z4422,(R (R Z7638 u94 94) u108 108),Z589⟩,⟨Z1371,(R Z5169 u120 120),Z1371,Z1371⟩,⟨(R u49 Z2510 49),Z6007,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3291 127),(R Z6831 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4763,(R Z7846 u108 108),(R u15 Z734 15)⟩,⟨Z1499,(R (R Z5309 u84 84) u112 112),Z1499,Z1499⟩,⟨(R u113 Z2739 113),(R Z6170 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3543,(R Z7030 u108 108),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3769,(R (R Z7216 u82 82) u94 94),(R u65 Z221 65)⟩,⟨(R Z992 u24 24),(R Z4935 u84 84),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u40 Z1940 40),(R Z5651 u120 120),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u127 Z3050 127),(R Z6532 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4050,(R (R Z7348 u94 94) u108 108),(R u65 Z452 65)⟩,⟨Z1282,(R Z5061 u84 84),Z1282,Z1282⟩,⟨Z2261,(R (R Z5815 u102 102) u120 120),Z2261,Z2261⟩,⟨Z3199,(R Z6731 u82 82),Z3199,Z3199⟩⟩,⟨⟨Z618,(R Z4538 u112 112),(R Z7673 u108 108),Z618⟩,⟨Z1400,(R Z5211 u84 84),Z1400,Z1400⟩,⟨(R u49 Z2542 49),(R Z6036 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3352,(R Z6890 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z754 79),(R Z4817 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5478 u102 102) u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 Z2814 63),(R Z6227 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3595,(R Z7051 u82 82),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,(R Z7107 u94 94),(R u65 Z25 65)⟩,⟨(R Z810 u112 112),(R Z4868 u102 102),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1765,Z5541,Z1765,Z1765⟩,⟨(R u49 Z2921 49),Z6278,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3830,(R (R Z7244 u82 82) u94 94),(R u86 Z281 86)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4987 u112 112),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u40 (R Z2051 u36 36) 40),(R Z5703 u112 112),(R u40 (R Z2051 u36 36) 40),(R u40 (R Z2051 u36 36) 40)⟩,⟨Z3094,Z6620,Z3094,Z3094⟩⟩,⟨⟨(R u106 Z504 106),(R Z4174 u112 112),Z7425,(R u106 Z504 106)⟩,⟨Z1303,Z5114,Z1303,Z1303⟩,⟨Z2351,Z5862,Z2351,Z2351⟩,⟨(R u63 Z3241 63),(R Z6763 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z688,(R Z4682 u120 120),(R (R Z7718 u94 94) u108 108),Z688⟩,⟨Z1430,(R Z5257 u84 84),Z1430,Z1430⟩,⟨(R u113 Z2635 113),(R Z6102 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3434,Z6929,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z113,Z3719,(R Z7127 u94 94),Z113⟩,⟨Z917,(R Z4895 u120 120),Z917,Z917⟩,⟨(R u100 (R u98 Z1847 98) 100),(R Z5582 u112 112),(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,⟨Z2969,Z6348,Z2969,Z2969⟩⟩,⟨⟨(R u79 Z343 79),Z3873,(R Z7291 u82 82),(R u79 Z343 79)⟩,⟨Z1168,(R Z5021 u102 102),Z1168,Z1168⟩,⟨(R u106 Z2119 106),(R Z5743 u112 112),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z3123 u108 108),(R Z6676 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4334 u102 102),(R Z7585 u94 94),(R u79 Z555 79)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5145 u120 120),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z5962 u82 82),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3263 127),Z6815,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z715,Z4739,Z7796,Z715⟩,⟨Z1465,(R (R Z5288 u84 84) u112 112),Z1465,Z1465⟩,⟨(R u100 Z2681 100),(R Z6151 u108 108),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3505,Z6981,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3745,(R Z7176 u82 82),(R Z167 u36 36)⟩,⟨Z969,Z4919,Z969,Z969⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z5619 u102 102),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨Z3004,Z6483,Z3004,Z3004⟩⟩,⟨⟨(R u1 Z415 1),Z3994,(R Z7332 u94 94),(R u1 Z415 1)⟩,⟨Z1260,Z5046,Z1260,Z1260⟩,⟨Z2197,(R (R Z5803 u102 102) u112 112),Z2197,Z2197⟩,⟨(R u127 Z3166 127),Z6707,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z594,(R Z4454 u112 112),(R Z7642 u94 94),Z594⟩,⟨Z1382,(R Z5180 u120 120),Z1382,Z1382⟩,⟨(R u49 Z2516 49),(R Z6012 u108 108),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3317,(R Z6836 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z742 79),Z4767,Z7852,(R u79 Z742 79)⟩,⟨Z1506,Z5419,Z1506,Z1506⟩,⟨Z2750,(R Z6188 u82 82),Z2750,Z2750⟩,⟨Z3560,Z7034,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3792,(R Z7224 u82 82),(R u65 Z232 65)⟩,⟨Z1038,Z4960,Z1038,Z1038⟩,⟨Z2015,(R Z5660 u120 120),Z2015,Z2015⟩,⟨(R u127 Z3061 127),Z6580,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z471,Z4078,(R Z7352 u94 94),Z471⟩,⟨Z1287,(R (R Z5069 u84 84) u112 112),Z1287,Z1287⟩,⟨(R Z2267 u36 36),Z5826,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3208,(R Z6737 u94 94),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z622 15),Z4550,(R Z7678 u108 108),(R u15 Z622 15)⟩,⟨Z1404,(R (R Z5226 u84 84) u102 102),Z1404,Z1404⟩,⟨(R u49 Z2548 49),Z6054,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3359,Z6898,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z759 15),Z4825,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5503 u112 112) u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z2846 127),Z6236,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3613,(R Z7057 u94 94),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3690,(R Z7113 u108 108),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4873 u102 102) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1786 u36 36),(R (R Z5555 u102 102) u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2940 113),Z6286,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3843,(R Z7264 u82 82),(R u15 Z305 15)⟩,⟨Z1142,Z4991,Z1142,Z1142⟩,⟨Z2083,(R Z5717 u102 102),Z2083,Z2083⟩,⟨Z3099,(R Z6654 u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z517 15),Z4186,Z7431,(R u15 Z517 15)⟩,⟨Z1307,(R Z5123 u112 112),Z1307,Z1307⟩,⟨Z2358,Z5868,Z2358,Z2358⟩,⟨(R u127 Z3250 127),(R Z6768 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z692,(R Z4698 u120 120),(R (R Z7725 u94 94) u108 108),Z692⟩,⟨Z1439,(R (R Z5264 u84 84) u112 112),Z1439,Z1439⟩,⟨Z2654,Z6112,Z2654,Z2654⟩,⟨Z3456,Z6959,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3726,Z7151,(R u65 Z118 65)⟩,⟨Z934,(R Z4900 u112 112),Z934,Z934⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z5587,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨Z2987,(R Z6430 u108 108),Z2987,Z2987⟩⟩,⟨⟨Z353,Z3880,(R Z7296 u94 94),Z353⟩,⟨(R u88 Z1216 88),(R (R Z5026 u102 102) u120 120),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u106 Z2168 106),(R Z5748 u112 112),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3127 63),(R Z6683 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z565,Z4374,Z7622,Z565⟩,⟨Z1356,(R Z5159 u102 102),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5982,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3267 63),Z6821,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4747 u112 112),Z7812,(R Z721 u94 94)⟩,⟨Z1490,(R (R Z5300 u84 84) u120 120),Z1490,Z1490⟩,⟨(R u49 Z2707 49),Z6159,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3521,(R Z6990 u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3759,(R Z7184 u82 82),(R u100 Z185 100)⟩,⟨Z978,(R Z4925 u84 84),Z978,Z978⟩,⟨(R u40 Z1926 40),(R Z5628 u112 112),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z3018,(R (R Z6515 u94 94) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z434 65),(R Z4014 u102 102),(R Z7338 u108 108),(R u65 Z434 65)⟩,⟨Z1265,(R (R Z5051 u112 112) u120 120),Z1265,Z1265⟩,⟨(R Z2236 u108 108),(R (R Z5807 u102 102) u112 112),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3185,Z6713,Z3185,Z3185⟩⟩,⟨⟨Z605,Z4470,Z7657,Z605⟩,⟨Z1392,Z5186,Z1392,Z1392⟩,⟨(R u49 Z2524 49),Z6019,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3321,(R Z6875 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4780 u84 84) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1513,(R Z5445 u102 102),Z1513,Z1513⟩,⟨(R Z2775 u22 22),(R Z6211 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3574,(R Z7040 u82 82),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3797,(R Z7229 u82 82),(R u65 Z239 65)⟩,⟨(R Z1048 u22 22),Z4966,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2028 u104 104),(R Z5674 u102 102),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3071,Z6588,Z3071,Z3071⟩⟩,⟨⟨(R Z483 u42 42),(R Z4110 u120 120),(R Z7389 u108 108),(R Z483 u42 42)⟩,⟨Z1291,Z5090,Z1291,Z1291⟩,⟨Z2318,(R Z5834 u112 112),Z2318,Z2318⟩,⟨Z3215,Z6747,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z645 79),(R Z4602 u102 102),Z7682,(R u79 Z645 79)⟩,⟨Z1408,(R Z5234 u84 84),Z1408,Z1408⟩,⟨(R u49 Z2596 49),Z6072,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3376,(R Z6905 u82 82),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z763 15),Z4836,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1606,Z5510,Z1606,Z1606⟩,⟨(R u127 Z2852 127),Z6246,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3617,Z7066,Z3617,Z3617⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38271 ok38271)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s27769 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 57349) (lf 57349)) (node (lf 167133284139048) (lf 981870486714155036) (lf 167133284139048) (lf 167133284139048)) (node (lf 62127843418185) (lf 7248535640) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712114405) (lf 936857579513495588) (lf 16712114405) (lf 16712114405))) (node (node (lf 13624500363) (lf 16912769148) (lf 13624500363) (lf 13624500363)) (node (lf 12953526455) (lf 864793387331960884) (lf 12953526455) (lf 12953526455)) (node (lf 104575551798932480008470554) (lf 891813885987192840) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153060609606975708) (lf 8117459203021131530290) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698111123) (lf 136350717116456) (lf 14698111123) (lf 14698111123)) (node (lf 106115557171361) (lf 8043744296414825070664) (lf 106115557171361) (lf 106115557171361)) (node (lf 942187) (lf 7674728317161321299980) (lf 942187) (lf 942187)) (node (lf 3244301) (lf 7674755370644922777670) (lf 3244301) (lf 3244301))) (node (node (lf 10773348921001831055364) (lf 14630469708) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14027399365) (lf 990868890211549196) (lf 14027399365) (lf 14027399365)) (node (lf 7181262891) (lf 1098981670956531732) (lf 7181262891) (lf 7181262891)) (lf 3342663))) (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (node (lf 64325255864371) (lf 8264925063722461151272) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728595) (lf 93461307097096) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 120952453791780) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706443) (lf 123158389325876) (lf 13892706443) (lf 13892706443)) (node (lf 94905178124558541550665754) (lf 1008916274136809524) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555817037) (lf 107758045659144) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105535) (lf 990889781804892210) (lf 2105535) (lf 2105535))) (node (node (lf 121508719763613) (lf 12482723892) (lf 121508719763613) (lf 121508719763613)) (node (lf 11953940561512800755778) (lf 1135030259721961548) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 8929278100447367282850) (lf 7748569336651822268428) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260709) (lf 9002947967751213940810) (lf 3260709) (lf 3260709))) (node (node (lf 8486322024707362447522) (lf 123159932829786) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535388921925) (lf 107758515421220) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 114356457701396) (lf 1957999) (lf 1957999)) (lf 3211601))) (node (node (node (lf 4630814725) (lf 13087604776) (lf 4630814725) (lf 4630814725)) (node (lf 64324987297813) (lf 864783492532666408) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443482323) (lf 107756703219720) (lf 16443482323) (lf 16443482323)) (node (lf 17249018041) (lf 882796793678037030) (lf 17249018041) (lf 17249018041))) (node (node (lf 29139004465171) (lf 1008923975214694486) (lf 29139004465171) (lf 29139004465171)) (node (lf 35738222026805) (lf 8855401025763917086774) (lf 35738222026805) (lf 35738222026805)) (node (lf 14832853149) (lf 114356457701384) (lf 14832853149) (lf 14832853149)) (node (lf 8658034753) (lf 7674728343549600366652) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319055) (lf 123157516910646) (lf 1319055) (lf 1319055)) (node (lf 56630687883271) (lf 9298167939321234718810) (lf 56630687883271) (lf 56630687883271)) (node (lf 1892519) (lf 111055640756244) (lf 1892519) (lf 1892519)) (lf 3326259)) (node (node (lf 10994520702000933650442) (lf 9150341751067296202780) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 51132458639373) (lf 936852082962071612) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211053) (lf 936842186350477348) (lf 7584211053) (lf 7584211053)) (lf 3211609))) (node (node (node (lf 9740205152082650513412) (lf 1335372) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 9076653869361651925158) (lf 8855446054063609479208) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951430) (lf 909820588183601160) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298289549712696230074) (lf 9002839868166017318962) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642887) (lf 123155772080156) (lf 14429642887) (lf 14429642887)) (node (lf 12953559197) (lf 8265069192104676802624) (lf 12953559197) (lf 12953559197)) (node (lf 106390194929471084095537232) (lf 1098955282677137420) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3187075) (lf 7748542345840383574084) (lf 3187075) (lf 3187075))) (node (node (lf 1319069) (lf 117660629778496) (lf 1319069) (lf 1319069)) (node (lf 1646665) (lf 114355585286152) (lf 1646665) (lf 1646665)) (node (lf 16711983273) (lf 891810587452260372) (lf 16711983273) (lf 16711983273)) (lf 3440961)) (node (node (lf 1433647) (lf 837755297698627612) (lf 1433647) (lf 1433647)) (node (lf 131405532717255) (lf 1098987168514957382) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880275) (lf 101160975794212) (lf 16577880275) (lf 16577880275)) (lf 3490145)))) (node (node (node (node (lf 155655) (lf 3309941) (lf 155655) (lf 155655)) (node (lf 63225610018867) (lf 8043708243428550230044) (lf 63225610018867) (lf 63225610018867)) (node (lf 12396644407632502292552) (lf 134148204101727) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 8121147495) (lf 936859778536783908) (lf 8121147495) (lf 8121147495))) (node (node (lf 1207006483456303114) (lf 107213658423336) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 16711622839) (lf 1008908577555300404) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139091) (lf 882808885621522440) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609204125884) (lf 909824987169898546) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 8043618171440365453450) (lf 102266258800686) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1153027620231151776) (lf 8855446071655795523656) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990885) (lf 882782500026875916) (lf 1990885) (lf 1990885)) (node (lf 3178773) (lf 936857580050448454) (lf 3178773) (lf 3178773))) (node (node (lf 30239724216359) (lf 16912449612) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291233317385855918146) (lf 93464864047124) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846250155) (lf 107758045659156) (lf 16846250155) (lf 16846250155)) (lf 3195211))) (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 29140480991253) (lf 900812289283096616) (lf 29140480991253) (lf 29140480991253)) (node (lf 12470512451469747699730) (lf 107756703088648) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2039929) (lf 1098999263142838308) (lf 2039929) (lf 2039929))) (node (node (lf 927837190347636870) (lf 109964249628744) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 138001394393267) (lf 138546787221556) (lf 138001394393267) (lf 138001394393267)) (node (lf 51133398229021) (lf 936857579513495560) (lf 51133398229021) (lf 51133398229021)) (node (lf 2023663) (lf 7305793459875714990136) (lf 2023663) (lf 2023663))) (node (node (lf 990895282853224602) (lf 13825065012) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 11953940561512599404548) (lf 8043744299713359953998) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315693605) (lf 9002947933666353479692) (lf 7315693605) (lf 7315693605)) (node (lf 3211559) (lf 1098989367538319434) (lf 3211559) (lf 3211559))) (node (node (lf 1384489) (lf 131956428636256) (lf 1384489) (lf 1384489)) (node (lf 59928551710789) (lf 120952655151140) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449731119) (lf 120953527566356) (lf 7449731119) (lf 7449731119)) (lf 3342673))) (node (node (node (lf 2617319431) (lf 1335348) (lf 2617319431) (lf 2617319431)) (node (lf 65424633258023) (lf 9150485872852442087464) (lf 65424633258023) (lf 65424633258023)) (node (lf 16376365266) (lf 5905874952) (lf 16376365266) (lf 16376365266)) (node (lf 8389615707) (lf 909818391442309158) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182836931262867980292) (lf 1080987068958376032) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 68723570860085) (lf 9298023806540972556346) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353181) (lf 120952453791752) (lf 16980353181) (lf 16980353181)) (node (lf 17249050873) (lf 9002893916859104002108) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269903) (lf 105565599039546) (lf 1269903) (lf 1269903)) (node (lf 98531217821732469624815622) (lf 9298240000213807661152) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 134148203511828) (lf 16577781927) (lf 16577781927)) (lf 3506487)) (node (node (lf 11745452171) (lf 9150368772665060474908) (lf 11745452171) (lf 11745452171)) (node (lf 1695823) (lf 945863680263340100) (lf 1695823) (lf 1695823)) (node (lf 16175194321) (lf 846774590507466788) (lf 16175194321) (lf 16175194321)) (lf 3391835))) (node (node (node (lf 1138699) (lf 14362632278) (lf 1138699) (lf 1138699)) (node (lf 1515577) (lf 900815587817979950) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 846774590507466760) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366109) (lf 9002857882564526833714) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12349341846) (lf 95668786282536) (lf 12349341846) (lf 12349341846)) (node (lf 1135012671898730652) (lf 8265123235300205346880) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 141302345474257) (lf 909804095509135372) (lf 141302345474257) (lf 141302345474257)) (node (lf 3293443) (lf 9002920942854914785348) (lf 3293443) (lf 3293443))) (node (node (lf 1843361) (lf 136352327729216) (lf 1843361) (lf 1843361)) (node (lf 48933703852103) (lf 7248535560) (lf 48933703852103) (lf 48933703852103)) (node (lf 16174882985) (lf 97863783038996) (lf 16174882985) (lf 16174882985)) (lf 3547567)) (node (node (lf 855780147877691534) (lf 864776895462899740) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8191291231262545068174) (lf 111057922941002) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16309182643) (lf 909830483788398628) (lf 16309182643) (lf 16309182643)) (lf 3228003)))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 1106053) (lf 1106053)) (node (lf 133603213631667) (lf 8265123215508996046876) (lf 133603213631667) (lf 133603213631667)) (node (lf 132505178595529) (lf 891789696731021320) (lf 132505178595529) (lf 132505178595529)) (node (lf 7986798647) (lf 1098989367538040868) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537246853) (lf 963877533915988008) (lf 10537246853) (lf 10537246853)) (node (lf 16711622825) (lf 927847081589604404) (lf 16711622825) (lf 16711622825)) (node (lf 120410684874907) (lf 945859281344233480) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007735) (lf 936846584934170674) (lf 1007735) (lf 1007735))) (node (node (lf 51129237020685) (lf 113261375242286) (lf 51129237020685) (lf 51129237020685)) (node (lf 581699) (lf 981897974504865868) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 891789699281633292) (lf 1990887) (lf 1990887)) (node (lf 3375389) (lf 945864779305205830) (lf 3375389) (lf 3375389))) (node (node (lf 88859811084653856798556166) (lf 131955220676686) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385788735498) (lf 111057050353684) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930661) (lf 108857557303316) (lf 68727060930661) (lf 68727060930661)) (lf 3342667))) (node (node (node (lf 1409359877) (lf 3408255) (lf 1409359877) (lf 1409359877)) (node (lf 33538930286613) (lf 981877083783725096) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134419) (lf 5905743880) (lf 14430134419) (lf 14430134419)) (node (lf 113643749955258445950812216) (lf 801732000385220646) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5570256915) (lf 1008916280780783688) (lf 5570256915) (lf 5570256915)) (node (lf 138001260109979) (lf 1080987063388209204) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725987057693) (lf 1098987168514752520) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445859000902036996286) (lf 891813887195267128) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221207) (lf 16107044916) (lf 221207) (lf 221207)) (node (lf 1026930679425286276) (lf 9298140911126400680014) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2007269) (lf 1098955282677858316) (lf 2007269) (lf 2007269)) (node (lf 3244331) (lf 990906274479308880) (lf 3244331) (lf 3244331))) (node (node (lf 2751782921) (lf 138554572243056) (lf 2751782921) (lf 2751782921)) (node (lf 59928551710733) (lf 1098969576328912934) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194287) (lf 882796790993436708) (lf 16175194287) (lf 16175194287)) (lf 3277139))) (node (node (node (lf 11208351879) (lf 13087719478) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730989123407757334) (lf 1080956277062467624) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 846767993437601800) (lf 1761367) (lf 1761367)) (node (lf 16980599019) (lf 1098969576329019430) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838921751) (lf 95667980976156) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311901) (lf 8265042170506912530496) (lf 68723839311901) (lf 68723839311901)) (node (lf 778331) (lf 76968230027276) (lf 778331) (lf 778331)) (node (lf 17249018097) (lf 9002947960054632546364) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564823) (lf 117660227125306) (lf 1564823) (lf 1564823)) (node (lf 113812943986823) (lf 6375505928) (lf 113812943986823) (lf 113812943986823)) (node (lf 16175128745) (lf 91266713174036) (lf 16175128745) (lf 16175128745)) (lf 3391803)) (node (node (lf 15771984011) (lf 85767007666204) (lf 15771984011) (lf 15771984011)) (node (lf 100949364644900102929465358) (lf 1098986069003329604) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679251) (lf 936846584397053988) (lf 7852679251) (lf 7852679251)) (lf 3277149))) (node (node (node (lf 9597722763) (lf 15033720928) (lf 9597722763) (lf 9597722763)) (node (lf 66524816023607) (lf 8264979110216524578862) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526963769417) (lf 936846584397053960) (lf 66526963769417) (lf 66526963769417)) (node (lf 114852675792886373586534460) (lf 7748515314347014651954) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1946378251) (lf 105564391079976) (lf 1946378251) (lf 1946378251)) (node (lf 516143) (lf 9150666030031676768320) (lf 516143) (lf 516143)) (node (lf 1153045214564941984) (lf 990868890009763852) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3457287) (lf 9002947964452679057476) (lf 3457287) (lf 3457287))) (node (node (lf 352291) (lf 117661166649416) (lf 352291) (lf 352291)) (node (lf 44535120437257) (lf 76972189450252) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080990369708572840) (lf 1098979471933243412) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3260741)) (node (node (lf 8781505959233624260750) (lf 9298023790048298139676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 990906273606893648) (lf 1712209) (lf 1712209)) (node (lf 68727597867061) (lf 1098981670956531748) (lf 68727597867061) (lf 68727597867061)) (lf 3178861)))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 1597573) (lf 1597573)) (node (lf 1089971177395601554) (lf 9150593952646429409308) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 131955422773448) (lf 76973061799944) (lf 131955422773448) (lf 131955422773448)) (node (lf 16712130775) (lf 114356457701412) (lf 16712130775) (lf 16712130775))) (node (node (lf 3154239495) (lf 109964249595956) (lf 3154239495) (lf 3154239495)) (node (lf 32439015923739) (lf 109956263641140) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675162) (lf 1098981670956531720) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138689183988937637950) (lf 8117513246216660074546) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506572230797) (lf 131953073193006) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630403) (lf 1008926169741606988) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 909804096448970764) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 1098987168515063878) (lf 3490079) (lf 3490079))) (node (node (lf 100616656707719) (lf 123159664394326) (lf 100616656707719) (lf 100616656707719)) (node (lf 1053962173398212802) (lf 120952655151124) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13429734148749317144652) (lf 1098989367538040852) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3440975))) (node (node (node (lf 2483134469) (lf 3539327) (lf 2483134469) (lf 2483134469)) (node (lf 64325255864341) (lf 7084387486198430908456) (lf 64325255864341) (lf 64325255864341)) (node (lf 133605361377491) (lf 93461307228168) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130805) (lf 846767996659007526) (lf 16712130805) (lf 16712130805))) (node (node (lf 12013756563) (lf 117653516156963) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029082) (lf 900819986133090358) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101305051) (lf 1098989367538040840) (lf 15101305051) (lf 15101305051)) (node (lf 8658067553) (lf 9002947957855609290808) (lf 8658067553) (lf 8658067553))) (node (node (lf 778263) (lf 109963377180726) (lf 778263) (lf 778263)) (node (lf 43435608825863) (lf 8265123247394833252438) (lf 43435608825863) (lf 43435608825863)) (node (lf 6912794663) (lf 101158828146708) (lf 6912794663) (lf 6912794663)) (node (lf 3244337) (lf 120953527566424) (lf 3244337) (lf 3244337))) (node (node (lf 3825541129) (lf 7084306414808068325404) (lf 3825541129) (lf 3825541129)) (node (lf 59929625501773) (lf 1004410480989077554) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040911023) (lf 990883183660941348) (lf 16040911023) (lf 16040911023)) (lf 3424599))) (node (node (node (lf 13356032135) (lf 12886237248) (lf 13356032135) (lf 13356032135)) (node (lf 101717107859607) (lf 8265069178910537269288) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215052822) (lf 91265370996744) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315707) (lf 891806190613872682) (lf 16846315707) (lf 16846315707))) (node (node (lf 1761431) (lf 109961632350236) (lf 1761431) (lf 1761431)) (node (lf 106115557187741) (lf 1008911876090331200) (lf 106115557187741) (lf 106115557187741)) (node (lf 1827035) (lf 909804095509004300) (lf 1827035) (lf 1827035)) (node (lf 17248952513) (lf 7674737355146901635140) (lf 17248952513) (lf 17248952513))) (node (node (lf 1318945) (lf 138550948364346) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 14965571592) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16712081637) (lf 1098971775351734292) (lf 16712081637) (lf 16712081637)) (lf 3178813)) (node (node (lf 1392780) (lf 1008892084880834588) (lf 1392780) (lf 1392780)) (node (lf 131405666967755) (lf 108858027212870) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577896691) (lf 97863783039012) (lf 16577896691) (lf 16577896691)) (lf 3375457))) (node (node (node (lf 11476787339) (lf 16107724912) (lf 11476787339) (lf 11476787339)) (node (lf 66524279119913) (lf 9298167915131978907694) (lf 66524279119913) (lf 66524279119913)) (node (lf 12691900407449987498056) (lf 97863783038984) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 141304224719069) (lf 9002893911361545863218) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537361555) (lf 117659019165736) (lf 10537361555) (lf 10537361555)) (node (lf 1564847) (lf 1135017065582264392) (lf 1564847) (lf 1564847)) (node (lf 876645) (lf 7231925394598193938444) (lf 876645) (lf 876645)) (node (lf 3293449) (lf 107759388000324) (lf 3293449) (lf 3293449))) (node (node (lf 1466531) (lf 136352864600136) (lf 1466531) (lf 1466531)) (node (lf 12101460473106039095304) (lf 909804096918732812) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1925227) (lf 936852081955274772) (lf 1925227) (lf 1925227)) (lf 3211591)) (node (node (lf 7583834153) (lf 8043681221830785957916) (lf 7583834153) (lf 7583834153)) (node (lf 53331750412361) (lf 990907373118521426) (lf 53331750412361) (lf 53331750412361)) (node (lf 13724936103172250566708) (lf 107758045659172) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3309933))))) (node (node (node (node (node (lf 90117) (lf 3506545) (lf 90117) (lf 90117)) (node (lf 1466419) (lf 1008892084881031196) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 134148203995224) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980549861) (lf 108857557303332) (lf 16980549861) (lf 16980549861))) (node (node (lf 1155085) (lf 16913031292) (lf 1155085) (lf 1155085)) (node (lf 136902151184567) (lf 900822184887795764) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357961242) (lf 936849882931986440) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606975676) (lf 9002902918560800620594) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12550627467) (lf 138549740404776) (lf 12550627467) (lf 12550627467)) (node (lf 141300197728441) (lf 8265105225299742343240) (lf 141300197728441) (lf 141300197728441)) (node (lf 106994141370981130044981282) (lf 7748515293456293724172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260685) (lf 909835982286176326) (lf 3260685) (lf 3260685))) (node (node (lf 88255274414891845003001860) (lf 15033172044) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114362699792580) (lf 76973062479884) (lf 114362699792580) (lf 114362699792580)) (node (lf 16040943819) (lf 891820483057057812) (lf 16040943819) (lf 16040943819)) (lf 3424585))) (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 33538661834789) (lf 819747494782468136) (lf 33538661834789) (lf 33538661834789)) (node (lf 50033618214931) (lf 97859890479112) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781943) (lf 7248478244) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222791) (lf 131954482479156) (lf 11745222791) (lf 11745222791)) (node (lf 94905178124558541550600218) (lf 1135017065582231604) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057755) (lf 107759387836424) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056439) (lf 9003001997752602951730) (lf 2056439) (lf 2056439))) (node (node (lf 121508719730829) (lf 12885426228) (lf 121508719730829) (lf 121508719730829)) (node (lf 11953832472922519257092) (lf 1117024657037197388) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1876069) (lf 936825694213242892) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 945866979670638666) (lf 3309861) (lf 3309861))) (node (node (lf 8486285992611741450374) (lf 131956025983066) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928820162635) (lf 111057050353700) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584211023) (lf 1098992666072973332) (lf 7584211023) (lf 7584211023)) (lf 3244369))) (node (node (node (lf 13221601413) (lf 11678277678) (lf 13221601413) (lf 13221601413)) (node (lf 1499191) (lf 7896071247040891846696) (lf 1499191) (lf 1499191)) (node (lf 16443400389) (lf 108856349065224) (lf 16443400389) (lf 16443400389)) (node (lf 1153058410315284664) (lf 891803991590617126) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 29139004465157) (lf 1008923977362178134) (lf 29139004465157) (lf 29139004465157)) (node (lf 35738222026781) (lf 7379562422871689527354) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980386013) (lf 1098992666072973320) (lf 16980386013) (lf 16980386013)) (node (lf 8657969249) (lf 7748515319844572790844) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564833) (lf 131953610063926) (lf 1564833) (lf 1564833)) (node (lf 98531217821735768226848834) (lf 9150666044325327929434) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911047) (lf 114354578292756) (lf 16040911047) (lf 16040911047)) (lf 3359031)) (node (node (lf 10994736874783047434250) (lf 9297915703657241051164) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 59928551661581) (lf 891820484734795844) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211025) (lf 93465736462372) (lf 7584211025) (lf 7584211025)) (lf 3277145))) (node (node (node (lf 9740205152082650513412) (lf 1597516) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 9076653869361651925142) (lf 9298167911833444024360) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999917328870719638) (lf 93464394285064) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072701) (lf 7231970451485188653106) (lf 2072701) (lf 2072701))) (node (node (lf 14429905047) (lf 131951865233436) (lf 14429905047) (lf 14429905047)) (node (lf 16980123837) (lf 8855365002464456196160) (lf 16980123837) (lf 16980123837)) (node (lf 106390194929471084095537184) (lf 747674506507878412) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3195139) (lf 909834882774548548) (lf 3195139) (lf 3195139))) (node (node (lf 12953329821) (lf 119859653066816) (lf 12953329821) (lf 12953329821)) (node (lf 44535120453701) (lf 115455096930312) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369576617) (lf 909824986230177812) (lf 15369576617) (lf 15369576617)) (lf 3473729)) (node (node (lf 3154468903) (lf 8264979100320919928860) (lf 3154468903) (lf 3154468903)) (node (lf 113813078204559) (lf 945866978798223434) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880243) (lf 1098979471933243428) (lf 16577880243) (lf 16577880243)) (lf 3514795)))) (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (node (lf 92487031301390908245950482) (lf 8265069172313467502620) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12396716465226540220488) (lf 76967156219912) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 8121147479) (lf 111056580591652) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887797112474035109892) (lf 900827139132686376) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12953526441) (lf 1135009369000722484) (lf 12953526441) (lf 12953526441)) (node (lf 138003542139083) (lf 891816085010481160) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056891) (lf 8117477217419641045042) (lf 1056891) (lf 1056891))) (node (node (lf 1286173) (lf 105564793733166) (lf 1286173) (lf 1286173)) (node (lf 1153027620231119008) (lf 9150593976835685220424) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876163) (lf 9002893890470824935436) (lf 1876163) (lf 1876163)) (node (lf 3277077) (lf 8117504250012521594950) (lf 3277077) (lf 3277077))) (node (node (lf 56627600613383) (lf 117661569302606) (lf 56627600613383) (lf 56627600613383)) (node (lf 99739700883462732043010058) (lf 97862910623764) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15772246187) (lf 107759387836436) (lf 15772246187) (lf 15772246187)) (lf 3244363))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 64324987412517) (lf 92364077432872) (lf 64324987412517) (lf 64324987412517)) (node (lf 12470512453668770955282) (lf 108856348934152) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66528305946681) (lf 134148204101668) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1204243) (lf 927851487487967304) (lf 1204243) (lf 1204243)) (node (lf 138001394393259) (lf 1008923970718318644) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718605853) (lf 108857557303304) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023615) (lf 7674728341350577111096) (lf 2023615) (lf 2023615))) (node (node (lf 270359) (lf 14362001460) (lf 270359) (lf 270359)) (node (lf 15369576645) (lf 8265105228598277226574) (lf 15369576645) (lf 15369576645)) (node (lf 7852564549) (lf 945832894810177548) (lf 7852564549) (lf 7852564549)) (node (lf 3309863) (lf 990906273405534288) (lf 3309863) (lf 3309863))) (node (node (lf 2751782949) (lf 136354475212896) (lf 2751782949) (lf 2751782949)) (node (lf 42336231399437) (lf 7248535588) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194347) (lf 1098999263142838292) (lf 16175194347) (lf 16175194347)) (lf 3162451))) (node (node (node (lf 4764803079) (lf 548916) (lf 4764803079) (lf 4764803079)) (node (lf 93694038668630720082395158) (lf 9298059825442386935848) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16376283332) (lf 120952453365768) (lf 16376283332) (lf 16376283332)) (node (lf 8389615675) (lf 936839987864404006) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237015) (lf 1117015865977405536) (lf 1237015) (lf 1237015)) (node (lf 68723570860061) (lf 900822185156345914) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232520860) (lf 7248478216) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050865) (lf 7674737350748855124028) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564827) (lf 109963645616186) (lf 1564827) (lf 1564827)) (node (lf 98531217821735768159698950) (lf 9298276037806919712880) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 846767993437601812) (lf 15503777959) (lf 15503777959)) (lf 3522871)) (node (node (lf 15772016811) (lf 837755296490618908) (lf 15772016811) (lf 15772016811)) (node (lf 44535523139655) (lf 107758515585092) (lf 44535523139655) (lf 44535523139655)) (node (lf 17248952529) (lf 882803388063301668) (lf 17248952529) (lf 17248952529)) (lf 3490139))) (node (node (node (lf 2885787659) (lf 14362894422) (lf 2885787659) (lf 2885787659)) (node (lf 35737953558581) (lf 963865983540690990) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348809) (lf 882803388063301640) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727329366077) (lf 7305793456577180106802) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1507478) (lf 11274715176) (lf 1507478) (lf 1507478)) (node (lf 532543) (lf 8855446067257749012544) (lf 532543) (lf 532543)) (node (lf 123709890896033) (lf 936825693676011532) (lf 123709890896033) (lf 123709890896033)) (node (lf 3318163) (lf 936856480538820676) (lf 3318163) (lf 3318163))) (node (node (lf 15101075617) (lf 138551351017536) (lf 15101075617) (lf 15101075617)) (node (lf 44535120453641) (lf 134153237331976) (lf 44535120453641) (lf 44535120453641)) (node (lf 16711753897) (lf 1098976173398310932) (lf 16711753897) (lf 16711753897)) (lf 3178821)) (node (node (lf 1071961176664260774) (lf 7896071240443822080028) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8781650092566125297806) (lf 1098989367538212938) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9224480056519836713138) (lf 936852081955274788) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3260771)))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 133602945163411) (lf 9150566931048665137180) (lf 133602945163411) (lf 133602945163411)) (node (lf 132506252353743) (lf 909804095508938760) (lf 132506252353743) (lf 132506252353743)) (node (lf 7986667575) (lf 945870276460675108) (lf 7986667575) (lf 7986667575))) (node (node (lf 85771370446980) (lf 1008913530189774888) (lf 85771370446980) (lf 85771370446980)) (node (lf 1116998273120780456) (lf 963875879145439284) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 138003407790235) (lf 103359999082504) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007727) (lf 8117504239017405317170) (lf 1007727) (lf 1007727))) (node (node (lf 85837127537679366701088780) (lf 117659421818926) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 614467) (lf 1008919572671742028) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 9002902897670079692812) (lf 1892547) (lf 1892547)) (node (lf 3391773) (lf 990900775847395398) (lf 3391773) (lf 3391773))) (node (node (lf 88859811120682653817520134) (lf 136353267253326) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129207314800843) (lf 114355585286164) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722662989) (lf 1098987168514752532) (lf 62129722662989) (lf 62129722662989)) (lf 3457357))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 64325524332597) (lf 1008898681950601256) (lf 64325524332597) (lf 64325524332597)) (node (lf 16309248211) (lf 7247921160) (lf 16309248211) (lf 16309248211)) (node (lf 13872496543863466033208) (lf 9002812839971183280166) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5570453523) (lf 1117002671837872200) (lf 5570453523) (lf 5570453523)) (node (lf 138001260044443) (lf 1135030259721961524) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725718491165) (lf 936859778536783880) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105473) (lf 909828285704781880) (lf 2105473) (lf 2105473))) (node (node (lf 221199) (lf 16643981364) (lf 221199) (lf 221199)) (node (lf 1630279) (lf 9150593980134220103758) (lf 1630279) (lf 1630279)) (node (lf 1876165) (lf 91262015537172) (lf 1876165) (lf 1876165)) (node (lf 3309867) (lf 9003002014245277368400) (lf 3309867) (lf 3309867))) (node (node (lf 3825541157) (lf 138555109113976) (lf 3825541157) (lf 3825541157)) (node (lf 51132727140421) (lf 882798991828877354) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040943823) (lf 909818389160312868) (lf 16040943823) (lf 16040943823)) (lf 3293523))) (node (node (node (lf 13355835527) (lf 12483584058) (lf 13355835527) (lf 13355835527)) (node (lf 101717107957927) (lf 1116985074618302504) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106587207) (lf 882796790993436680) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599003) (lf 7231925411090868355114) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237139) (lf 10469408796) (lf 1237139) (lf 1237139)) (node (lf 68723570810909) (lf 927847081589702720) (lf 68723570810909) (lf 68723570810909)) (node (lf 778327) (lf 801717702841499660) (lf 778327) (lf 778327)) (node (lf 17249018081) (lf 1098981670956761148) (lf 17249018081) (lf 17249018081))) (node (node (lf 1826967) (lf 123157785346106) (lf 1826967) (lf 1826967)) (node (lf 127008023060679) (lf 14965440520) (lf 127008023060679) (lf 127008023060679)) (node (lf 16711999689) (lf 1098969576328445972) (lf 16711999689) (lf 16711999689)) (lf 3440955)) (node (node (lf 8633913991695749628042) (lf 927827290380206108) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100949364644900102929432590) (lf 909835982755938374) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679219) (lf 945853783786012708) (lf 7852679219) (lf 7852679219)) (lf 3293533))) (node (node (node (lf 10403029131) (lf 15033172035) (lf 10403029131) (lf 10403029131)) (node (lf 66524279136297) (lf 8265042160611307880494) (lf 66524279136297) (lf 66524279136297)) (node (lf 12691900407449987498056) (lf 945853783786012680) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 139105067245789) (lf 882803389405626418) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3959660571) (lf 109962437656616) (lf 3959660571) (lf 3959660571)) (node (lf 1581247) (lf 963880277192048712) (lf 1581247) (lf 1581247)) (node (lf 9445746397716005126304) (lf 76973061996556) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3178761) (lf 945863679793578052) (lf 3178761) (lf 3178761))) (node (node (lf 417827) (lf 119860189937736) (lf 417827) (lf 417827)) (node (lf 48933166948361) (lf 76972189581324) (lf 48933166948361) (lf 48933166948361)) (node (lf 1117019166727536808) (lf 882808885621522452) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3293509)) (node (node (lf 4362461225) (lf 900805692481929244) (lf 4362461225) (lf 4362461225)) (node (lf 44535523156041) (lf 114356457824336) (lf 44535523156041) (lf 44535523156041)) (node (lf 13724936103172250681396) (lf 891820483057057828) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3195245)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 1089973376418857106) (lf 9298167905236374257692) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 131956429430990) (lf 1098955282677071880) (lf 131956429430990) (lf 131956429430990)) (node (lf 16712130743) (lf 1098992666072973348) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301723143) (lf 13086851124) (lf 5301723143) (lf 5301723143)) (node (lf 67623924949035) (lf 927851479636181044) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029609626) (lf 891820483057057800) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105595) (lf 9002956961756329164850) (lf 2105595) (lf 2105595))) (node (node (lf 121508719730843) (lf 136351119769646) (lf 121508719730843) (lf 121508719730843)) (node (lf 1663171) (lf 1117012562409111628) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 8117477196528920117260) (lf 1925283) (lf 1925283)) (node (lf 3178789) (lf 936859779073704010) (lf 3178789) (lf 3178789))) (node (node (lf 100617059360903) (lf 131955757547606) (lf 100617059360903) (lf 100617059360903)) (node (lf 981897982089117834) (lf 7248535572) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13429788193594314408012) (lf 945870276460675092) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3457359))) (node (node (node (lf 4630618117) (lf 10940022812) (lf 4630618117) (lf 4630618117)) (node (lf 33538661720085) (lf 7379535391378320605224) (lf 33538661720085) (lf 33538661720085)) (node (lf 133605361344659) (lf 97859890610184) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130745) (lf 9002857875967457067046) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161240211) (lf 123158389325900) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150619963546) (lf 8265042165009354391606) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103322218715) (lf 945870276460675080) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067521) (lf 101162318233656) (lf 8658067521) (lf 8658067521))) (node (node (lf 86441664369572614215221262) (lf 12214435894) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 56630687899719) (lf 9150566962934502342742) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958119) (lf 103358119837716) (lf 1958119) (lf 1958119)) (node (lf 3309873) (lf 134148204101720) (lf 3309873) (lf 3309873))) (node (node (lf 12416524455) (lf 7895963154052764991516) (lf 12416524455) (lf 12416524455)) (node (lf 51132727140365) (lf 936846585403932722) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040714415) (lf 91266713174052) (lf 16040714415) (lf 16040714415)) (lf 3490135))) (node (node (node (lf 891803995751956615) (lf 13087801408) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 135802102669479) (lf 8855364989270316662824) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 990883183660941320) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250203) (lf 936842186887659562) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159251) (lf 10469605404) (lf 12282159251) (lf 12282159251)) (node (lf 139101174472891) (lf 1080969471202000960) (lf 139101174472891) (lf 139101174472891)) (node (lf 1827031) (lf 936825693675880460) (lf 1827031) (lf 1827031)) (node (lf 17248821441) (lf 891820484265033796) (lf 17248821441) (lf 17248821441))) (node (node (lf 4362346525) (lf 109964048269376) (lf 4362346525) (lf 4362346525)) (node (lf 8486430125394151096454) (lf 107758515421192) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175112393) (lf 828760191729549332) (lf 16175112393) (lf 16175112393)) (lf 3350935)) (node (node (lf 12617859212) (lf 1134992876326256668) (lf 12617859212) (lf 12617859212)) (node (lf 114912858300559) (lf 122608834773062) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846332147) (lf 1098976173398310948) (lf 16846332147) (lf 16846332147)) (lf 3408225))) (node (node (node (lf 13624270987) (lf 16644333688) (lf 13624270987) (lf 13624270987)) (node (lf 66524816023593) (lf 837769590141796404) (lf 66524816023593) (lf 66524816023593)) (node (lf 1549304248956297288) (lf 1098976173398310920) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 141304224719037) (lf 7674737345251296985138) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10537361547) (lf 119858042454056) (lf 10537361547) (lf 10537361547)) (node (lf 1581121) (lf 7896134315027861192776) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 9002812825677532119052) (lf 942181) (lf 942181)) (node (lf 3326217) (lf 1098986069003272260) (lf 3326217) (lf 3326217))) (node (node (lf 29139809902597) (lf 138551887888456) (lf 29139809902597) (lf 29139809902597)) (node (lf 114912455614661) (lf 936825694683004940) (lf 114912455614661) (lf 114912455614661)) (node (lf 8255283307) (lf 945859281344233492) (lf 8255283307) (lf 8255283307)) (lf 3227975)) (node (node (lf 167130062766120) (lf 8265042150715703230492) (lf 167130062766120) (lf 167130062766120)) (node (lf 62127843434569) (lf 115455969452114) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712114419) (lf 990899676335603748) (lf 16712114419) (lf 16712114419)) (lf 3342701))))) (node (node (node (node (node (lf 155653) (lf 3178869) (lf 155653) (lf 155653)) (node (lf 32439284441139) (lf 1116978477548535836) (lf 32439284441139) (lf 32439284441139)) (node (lf 62128917192777) (lf 120953527591004) (lf 62128917192777) (lf 62128917192777)) (node (lf 1135043461982863588) (lf 108858899480612) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 42333143932939) (lf 900827138327379996) (lf 42333143932939) (lf 42333143932939)) (node (lf 12416639145) (lf 102259682132020) (lf 12416639145) (lf 12416639145)) (node (lf 104576584825608357357895706) (lf 101160975794184) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606779068) (lf 7674755359649806499890) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14698111115) (lf 11677368366) (lf 14698111115) (lf 14698111115)) (node (lf 869299194305118368) (lf 8265123239698251857992) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892581) (lf 882782498684698636) (lf 1892581) (lf 1892581)) (node (lf 3293453) (lf 909835983628353606) (lf 3293453) (lf 3293453))) (node (node (lf 10773348927598900822020) (lf 16107044940) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663051) (lf 1098955282677751820) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 909834881834975252) (lf 16040943787) (lf 16040943787)) (lf 3457353))) (node (node (node (lf 1335435) (lf 3441021) (lf 1335435) (lf 1335435)) (node (lf 33538661834773) (lf 837761893560385576) (lf 33538661834773) (lf 33538661834773)) (node (lf 12470512453668972421186) (lf 101158828015624) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577650871) (lf 134148203937828) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706439) (lf 1008913531129298998) (lf 13892706439) (lf 13892706439)) (node (lf 103916399648939) (lf 119852807847988) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555816989) (lf 1098986069003108360) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056431) (lf 1098976173398786098) (lf 2056431) (lf 2056431))) (node (node (lf 846764701413228684) (lf 13422362676) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 97926681079912863791333380) (lf 1135039055815114828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 8117504218126684389388) (lf 7852630117) (lf 7852630117)) (node (lf 3326245) (lf 111057922883658) (lf 3326245) (lf 3326245))) (node (node (lf 8486322021408760414342) (lf 136354072559706) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535388921869) (lf 114355585286180) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584210991) (lf 120952453791764) (lf 7584210991) (lf 7584210991)) (lf 3260753))) (node (node (node (lf 13154484357) (lf 13087653934) (lf 13154484357) (lf 13154484357)) (node (lf 31339772796967) (lf 8043645199630836695080) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443482309) (lf 111055640756232) (lf 16443482309) (lf 16443482309)) (node (lf 2056315) (lf 891803992932794406) (lf 2056315) (lf 2056315))) (node (node (lf 10182836931262867980292) (lf 1117010368419266646) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 68723839311931) (lf 864793388137316410) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101304989) (lf 115454627168264) (lf 15101304989) (lf 15101304989)) (node (lf 8657969217) (lf 882808886963765308) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826977) (lf 136351656640566) (lf 1826977) (lf 1826977)) (node (lf 98530627489893313900199942) (lf 9298276025712291807322) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911015) (lf 5905874964) (lf 16040911015) (lf 16040911015)) (lf 3408183)) (node (node (lf 10994736881380117200906) (lf 783712100559470620) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59929625468941) (lf 909834883244310596) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584194641) (lf 1098971775351734308) (lf 7584194641) (lf 7584194641)) (lf 3293529))) (node (node (node (lf 1188989886728839174) (lf 13825761358) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 9076653869361651826838) (lf 837765192095268910) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951382) (lf 93465736462344) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727732084845) (lf 7674692309255023198258) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12349341846) (lf 136349911810076) (lf 12349341846) (lf 12349341846)) (node (lf 139101174472861) (lf 8265105220901695832128) (lf 139101174472861) (lf 139101174472861)) (node (lf 106390194929471084095471648) (lf 801717702841630732) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3219847) (lf 8117477227315245695044) (lf 3219847) (lf 3219847))) (node (node (lf 15100813469) (lf 123158187999296) (lf 15100813469) (lf 15100813469)) (node (lf 48933166964805) (lf 6376062984) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712081609) (lf 936846584397053972) (lf 16712081609) (lf 16712081609)) (lf 3506497)) (node (node (lf 96218744414351) (lf 9297996768450533867548) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405532717199) (lf 111057050468426) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315731) (lf 882808885621522468) (lf 16846315731) (lf 16846315731)) (lf 3539297)))) (node (node (node (node (lf 286739) (lf 3375481) (lf 286739) (lf 286739)) (node (lf 92487031319405306755432466) (lf 8855364982673246896156) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12396716473473078771788) (lf 76968229961736) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 8121147447) (lf 990902974870536228) (lf 8121147447) (lf 8121147447))) (node (node (lf 1207006483456303108) (lf 107213658619944) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 136902151184553) (lf 900825483422728244) (lf 136902151184553) (lf 136902151184553)) (node (lf 121510733373595) (lf 909830483788398600) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056887) (lf 9002920932959310135346) (lf 1056887) (lf 1056887))) (node (node (lf 18143888187405) (lf 109962840309806) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 9298167929425630068808) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 7453376395475658784780) (lf 1876131) (lf 1876131)) (node (lf 3293461) (lf 936857581392625734) (lf 3293461) (lf 3293461))) (node (node (lf 56628003266567) (lf 119860592590926) (lf 56628003266567) (lf 56628003266567)) (node (lf 99740291179273090748661770) (lf 107758515421204) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1126030764498567338) (lf 1098986069003108372) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3260747))) (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 64324987412501) (lf 927833887449972776) (lf 64324987412501) (lf 64324987412501)) (node (lf 14698602707) (lf 111055640625160) (lf 14698602707) (lf 14698602707)) (node (lf 13872528070710259515480) (lf 6936777503711955402790) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 3422724115) (lf 963880284506996808) (lf 3422724115) (lf 3422724115)) (node (lf 138001394393243) (lf 1135024762163740724) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725987057741) (lf 990900775847247880) (lf 68725987057741) (lf 68725987057741)) (node (lf 1958111) (lf 882806687940509752) (lf 1958111) (lf 1958111))) (node (node (lf 270351) (lf 14630469684) (lf 270351) (lf 270351)) (node (lf 13490495621) (lf 8265123242996786741326) (lf 13490495621) (lf 13490495621)) (node (lf 7852564517) (lf 76973062422540) (lf 7852564517) (lf 7852564517)) (node (lf 3162411) (lf 114356457766992) (lf 3162411) (lf 3162411))) (node (node (lf 22542605918217) (lf 138553498501216) (lf 22542605918217) (lf 22542605918217)) (node (lf 59929625469003) (lf 134148203995172) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194343) (lf 134148204101652) (lf 16175194343) (lf 16175194343)) (lf 3195219))) (node (node (node (lf 4765048839) (lf 1597492) (lf 4765048839) (lf 4765048839)) (node (lf 93696104730989123407855654) (lf 927833887450169384) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134155184259268) (lf 7248052232) (lf 134155184259268) (lf 134155184259268)) (node (lf 8255135803) (lf 936839989206581286) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691175955) (lf 1135030264486920288) (lf 3691175955) (lf 3691175955)) (node (lf 35738221977629) (lf 8265042167208377647162) (lf 35738221977629) (lf 35738221977629)) (node (lf 1826911) (lf 134148203937800) (lf 1826911) (lf 1826911)) (node (lf 17249050849) (lf 891816086218522684) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826971) (lf 12482871354) (lf 1826971) (lf 1826971)) (node (lf 118211393167559) (lf 76972189384712) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712081639) (lf 909818389160312852) (lf 16712081639) (lf 16712081639)) (lf 3277113)) (node (node (lf 12550758539) (lf 864776894657495068) (lf 12550758539) (lf 12550758539)) (node (lf 61028197556295) (lf 990899676537126980) (lf 61028197556295) (lf 61028197556295)) (node (lf 140753663541456) (lf 891810587452260388) (lf 140753663541456) (lf 140753663541456)) (lf 3539291))) (node (node (node (lf 5033271307) (lf 14631067738) (lf 5033271307) (lf 5033271307)) (node (lf 66524279136309) (lf 1008901980485484590) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769431) (lf 891810587452260360) (lf 66526963769431) (lf 66526963769431)) (node (lf 114852675792889672658288700) (lf 7453367409167124955186) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12349341846) (lf 100066832859176) (lf 12349341846) (lf 12349341846)) (node (lf 516155) (lf 9150593972437638709312) (lf 516155) (lf 516155)) (node (lf 1153045214564942032) (lf 945832893064970252) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326211) (lf 8117504248913009967172) (lf 3326211) (lf 3326211))) (node (node (lf 303139) (lf 13422395464) (lf 303139) (lf 303139)) (node (lf 48933166964745) (lf 134148203995144) (lf 48933166964745) (lf 48933166964745)) (node (lf 1117024664420122824) (lf 846777889042399252) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3195205)) (node (node (lf 1071961176664260750) (lf 8265006121918684200988) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8781650092566125265038) (lf 945870277333106768) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007157) (lf 103359999082532) (lf 2007157) (lf 2007157)) (lf 3309923)))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 1204357) (lf 1204357)) (node (lf 837769598262853778) (lf 9298140883638609985564) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 132506252353737) (lf 936825693675814920) (lf 132506252353737) (lf 132506252353737)) (node (lf 16712130803) (lf 114355115524132) (lf 16712130803) (lf 16712130803))) (node (node (lf 1171471) (lf 107214061076526) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 1008911876090232884) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 990895278289027080) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007711) (lf 9002947954557074407474) (lf 1007711) (lf 1007711))) (node (node (lf 85837127663781805736280084) (lf 119858445107246) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 680003) (lf 1008923970718318668) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 7674755338759085572108) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 108858899628102) (lf 3490077) (lf 3490077))) (node (node (lf 100617059377319) (lf 138552290541646) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410416439435) (lf 115455096930324) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930637) (lf 936859778536783892) (lf 68727060930637) (lf 68727060930637)) (lf 3359055))) (node (node (node (lf 4630585349) (lf 3473791) (lf 4630585349) (lf 4630585349)) (node (lf 31339638464533) (lf 7379517376979811090472) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569875) (lf 134148203380744) (lf 14698569875) (lf 14698569875)) (node (lf 13872528070710259286072) (lf 7231970444888118886438) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 12013723795) (lf 1135017070347386952) (lf 12013723795) (lf 12013723795)) (node (lf 7010609527555859234970) (lf 864791189114060854) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12839492374438441861196) (lf 111056580591624) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 8658067577) (lf 7748569360841078079544) (lf 8658067577) (lf 8658067577))) (node (node (lf 778267) (lf 16912449588) (lf 778267) (lf 778267)) (node (lf 47834058006599) (lf 9298167932724164952142) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547845) (lf 93461307228180) (lf 16443547845) (lf 16443547845)) (node (lf 3326251) (lf 1098992666073202768) (lf 3326251) (lf 3326251))) (node (node (lf 2751766537) (lf 756690502795198492) (lf 2751766537) (lf 2751766537)) (node (lf 59928820162629) (lf 936842187357421610) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943791) (lf 936839987327189028) (lf 16040943791) (lf 16040943791)) (lf 3342675))) (node (node (node (lf 11208417415) (lf 13087752250) (lf 11208417415) (lf 11208417415)) (node (lf 101717107957911) (lf 1134999473396219944) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106587159) (lf 909818389160312840) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980598971) (lf 9002812842170206535722) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237127) (lf 102265050841116) (lf 1237127) (lf 1237127)) (node (lf 11658900734477227950108) (lf 963875879145537600) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 778319) (lf 846753699786293260) (lf 778319) (lf 778319)) (node (lf 17249018049) (lf 1098981670956924988) (lf 17249018049) (lf 17249018049))) (node (node (lf 1564815) (lf 131953878499386) (lf 1564815) (lf 1564815)) (node (lf 127008023109831) (lf 12818087944) (lf 127008023109831) (lf 127008023109831)) (node (lf 16711999657) (lf 801734195516096532) (lf 16711999657) (lf 16711999657)) (lf 3506491)) (node (node (lf 12684976269) (lf 963856087936040988) (lf 12684976269) (lf 12684976269)) (node (lf 100949364644899552838074382) (lf 936857580520210502) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986896947) (lf 97862440861732) (lf 7986896947) (lf 7986896947)) (lf 3342685))) (node (node (node (lf 11476770955) (lf 15033983072) (lf 11476770955) (lf 11476770955)) (node (lf 35737953542185) (lf 1008901980485681198) (lf 35737953542185) (lf 35737953542185)) (node (lf 1549291054346977352) (lf 97862440861704) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 139105067245757) (lf 8117450195821876772914) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6107144219) (lf 11274911784) (lf 6107144219) (lf 6107144219)) (node (lf 1564859) (lf 981894675969966152) (lf 1564859) (lf 1564859)) (node (lf 1153045214564843680) (lf 1098955282677268492) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3211529) (lf 945863681135755332) (lf 3211529) (lf 3211529))) (node (node (lf 1368227) (lf 123158724870216) (lf 1368227) (lf 1368227)) (node (lf 48933703852041) (lf 882782499154460684) (lf 48933703852041) (lf 48933703852041)) (node (lf 1117024664419893416) (lf 891816085010481172) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3342661)) (node (node (lf 7583686697) (lf 7600959364060951412764) (lf 7583686697) (lf 7583686697)) (node (lf 53331750412365) (lf 1098992666073096272) (lf 53331750412365) (lf 53331750412365)) (node (lf 13724918087124272316468) (lf 909834881834975268) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3244397)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 8929061901273685835922) (lf 9150666010240467468316) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1080987069898670280) (lf 2416082952) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16577880279) (lf 115455969345572) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301985295) (lf 113262784528436) (lf 5301985295) (lf 5301985295)) (node (lf 94902964506261946789871642) (lf 963880277192015924) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9224371956382669815962) (lf 909834881834975240) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 990889780731117618) (lf 2105591) (lf 2105591))) (node (node (lf 103914654638221) (lf 138550143057966) (lf 103914654638221) (lf 103914654638221)) (node (lf 1728707) (lf 1135026961187029068) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 909804097791148044) (lf 1990851) (lf 1990851)) (node (lf 3195173) (lf 8117504252211544850506) (lf 3195173) (lf 3195173))) (node (node (lf 127005875364007) (lf 136353804124246) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053955576127045770) (lf 134148203995156) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13429788191944845590604) (lf 114355115524116) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3490127))) (node (node (node (lf 2483200005) (lf 13087506460) (lf 2483200005) (lf 2483200005)) (node (lf 64325524299813) (lf 8264979106917989695528) (lf 64325524299813) (lf 64325524299813)) (node (lf 8929206034056095482002) (lf 101158828146696) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17249018101) (lf 7674728331454972461094) (lf 17249018101) (lf 17249018101))) (node (node (lf 14161436819) (lf 1008919577168183374) (lf 14161436819) (lf 14161436819)) (node (lf 9224227823600260169882) (lf 1116992771199696950) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890977949) (lf 114355115524104) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658034801) (lf 990893080339775544) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319067) (lf 113261912113206) (lf 1319067) (lf 1319067)) (node (lf 56630687948871) (lf 8855446081551400173658) (lf 56630687948871) (lf 56630687948871)) (node (lf 2023655) (lf 107756703219732) (lf 2023655) (lf 2023655)) (lf 3326257)) (node (node (lf 12349415590) (lf 8043537106642709839900) (lf 12349415590) (lf 12349415590)) (node (lf 59928820162573) (lf 1098979471933562936) (lf 59928820162573) (lf 59928820162573)) (node (lf 8855513644349823500462) (lf 1098969576328445988) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539287))) (node (node (node (lf 1188972292462395396) (lf 13423108168) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 135801968418983) (lf 8265123222106065813544) (lf 135801968418983) (lf 135801968418983)) (node (lf 118211661586583) (lf 1098969576328445960) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250171) (lf 9002947950159027896362) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642899) (lf 113260167282716) (lf 14429642899) (lf 14429642899)) (node (lf 12685107357) (lf 1116998268757835840) (lf 12685107357) (lf 12685107357)) (node (lf 1827023) (lf 945832893064839180) (lf 1827023) (lf 1827023)) (node (lf 9482761497348356702400) (lf 891820485607211076) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 6509830173) (lf 12885524544) (lf 6509830173) (lf 6509830173)) (node (lf 8486466154191170060422) (lf 108858027065352) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175112361) (lf 846774590507466772) (lf 16175112361) (lf 16175112361)) (lf 3375425)) (node (node (lf 12617859212) (lf 7084387479601361141788) (lf 12617859212) (lf 12617859212)) (node (lf 131405666967751) (lf 990900776048754758) (lf 131405666967751) (lf 131405666967751)) (node (lf 16443662547) (lf 846777889042399268) (lf 16443662547) (lf 16443662547)) (lf 3440993))) (node (node (node (lf 11476885643) (lf 16644595832) (lf 11476885643) (lf 11476885643)) (node (lf 94300641436780481776877608) (lf 864791188308672564) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1794139) (lf 846777889042399240) (lf 1794139) (lf 1794139)) (node (lf 141304224522429) (lf 7748524321546269409330) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12550643867) (lf 123156577386536) (lf 12550643867) (lf 12550643867)) (node (lf 4362575929) (lf 8043708267617806041160) (lf 4362575929) (lf 4362575929)) (node (lf 876647) (lf 7305793435686459179020) (lf 876647) (lf 876647)) (node (lf 3178765) (lf 990899677409542212) (lf 3178765) (lf 3178765))) (node (node (lf 10773132748219717271556) (lf 13825065036) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13490512069) (lf 945832893937762316) (lf 13490512069) (lf 13490512069)) (node (lf 7315742795) (lf 103359999082516) (lf 7315742795) (lf 7315742795)) (lf 3260743)) (node (node (lf 1369155863667130408) (lf 927827290380402716) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 62128917192783) (lf 1098993765584724050) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980549875) (lf 107759387836452) (lf 16980549875) (lf 16980549875)) (lf 3285391))))) (node (node (node (node (node (lf 90119) (lf 3277173) (lf 90119) (lf 90119)) (node (lf 30240126951443) (lf 1134992876326453276) (lf 30240126951443) (lf 30240126951443)) (node (lf 101553901350691461298487368) (lf 1098999263142862940) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 2023543) (lf 1098987168514752548) (lf 2023543) (lf 2023543))) (node (node (lf 1207006482449645572) (lf 963877533110681628) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 136901614297257) (lf 963872580610506804) (lf 136901614297257) (lf 136901614297257)) (node (lf 121510733439179) (lf 1098979471933243400) (lf 121510733439179) (lf 121510733439179)) (node (lf 1139548161054572732) (lf 7748542335944778924082) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14698373275) (lf 100067235512366) (lf 14698373275) (lf 14698373275)) (node (lf 1153027620231151800) (lf 9150566955237920948296) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925349) (lf 8117450174931155845132) (lf 1925349) (lf 1925349)) (node (lf 3326221) (lf 7748569368537659473990) (lf 3326221) (lf 3326221))) (node (node (lf 1368103) (lf 16643981388) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 6375637012) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250187) (lf 936856480001851412) (lf 16846250187) (lf 16846250187)) (lf 3162443))) (node (node (node (lf 1597579) (lf 3473789) (lf 1597579) (lf 1597579)) (node (lf 64325524299827) (lf 864783491727261736) (lf 64325524299827) (lf 64325524299827)) (node (lf 12470404365078690807826) (lf 103358119706632) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 9150697582724241866934) (lf 120953527566372) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892968591) (lf 900827140743299136) (lf 13892968591) (lf 13892968591)) (node (lf 103916399648923) (lf 123151745384500) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718605901) (lf 909835981346619400) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056383) (lf 9002857885863061717048) (lf 2056383) (lf 2056383))) (node (node (lf 990879889489084556) (lf 622644) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11953940559313576148996) (lf 1135043453861691468) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693637) (lf 936825695555420172) (lf 7315693637) (lf 7315693637)) (node (lf 3162407) (lf 990902975944425546) (lf 3162407) (lf 3162407))) (node (node (lf 8486322024707295297670) (lf 138553095848026) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132458688581) (lf 115455096930340) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449927727) (lf 134148203937812) (lf 7449927727) (lf 7449927727)) (lf 3293521))) (node (node (node (lf 1105927) (lf 426019) (lf 1105927) (lf 1105927)) (node (lf 30239992635415) (lf 9150449844055423057960) (lf 30239992635415) (lf 30239992635415)) (node (lf 14765670596) (lf 114354578292744) (lf 14765670596) (lf 14765670596)) (node (lf 8389615731) (lf 7674755353052736733222) (lf 8389615731) (lf 8389615731))) (node (node (lf 1243022085866012676) (lf 1008926176385433690) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 33539064504349) (lf 8265006138411358617658) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103322218653) (lf 1098993765584617480) (lf 139103322218653) (lf 139103322218653)) (node (lf 8657838145) (lf 882808888305942588) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269911) (lf 138550679928886) (lf 1269911) (lf 1269911)) (node (lf 98531217785703672605851654) (lf 9150666047623862812768) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 7248052244) (lf 16577781959) (lf 16577781959)) (lf 3424567)) (node (node (lf 12550791339) (lf 8264925057125391384604) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939109294114897932) (lf 936856481008582724) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13577380161132323242064) (lf 828760191729549348) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3342681))) (node (node (node (lf 1188989886728839172) (lf 13826023502) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 9076653868811560468630) (lf 864786790262145070) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553853078) (lf 1098971775351734280) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727731888189) (lf 846774592386596914) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 1310870) (lf 138548935098396) (lf 1310870) (lf 1310870)) (node (lf 16980091037) (lf 9150548936441364922432) (lf 16980091037) (lf 16980091037)) (node (lf 106390194929471083827036192) (lf 882782497342259212) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3285391) (lf 909834884116725828) (lf 3285391) (lf 3285391))) (node (node (lf 1581217) (lf 131954281152576) (lf 1581217) (lf 1581217)) (node (lf 40136939708425) (lf 120952655151112) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712081577) (lf 97862440861716) (lf 16712081577) (lf 16712081577)) (lf 3522881)) (node (node (lf 131403384971431) (lf 7379562406379015110684) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092566125297862) (lf 990902975072010314) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846315699) (lf 891816085010481188) (lf 16846315699) (lf 16846315699)) (lf 3162467)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816619585683) (lf 9298086840443081441308) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085573321) (lf 882782497342062600) (lf 123709085573321) (lf 123709085573321)) (node (lf 7986798679) (lf 111057922768932) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537246859) (lf 927848736896958504) (lf 10537246859) (lf 10537246859)) (node (lf 16711688377) (lf 105558217064500) (lf 16711688377) (lf 16711688377)) (node (lf 138003407855819) (lf 936852081955274760) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056863) (lf 7748569357542543196210) (lf 1056863) (lf 1056863))) (node (node (lf 33537050976269) (lf 11677564974) (lf 33537050976269) (lf 33537050976269)) (node (lf 565315) (lf 963883575726948428) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 7674737324360576057356) (lf 1925351) (lf 1925351)) (node (lf 3326229) (lf 9002947965552190685254) (lf 3326229) (lf 3326229))) (node (node (lf 88858040197222780681601030) (lf 123159127523406) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233316286277107722) (lf 108858027065364) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68726792478797) (lf 936857579513495572) (lf 68726792478797) (lf 68726792478797)) (lf 3293515))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 33538930286629) (lf 963862685005807656) (lf 33538930286629) (lf 33538930286629)) (node (lf 16309215443) (lf 114354578161672) (lf 16309215443) (lf 16309215443)) (node (lf 13872528070710259515448) (lf 7231925408891845099558) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5570207763) (lf 1008916278633300040) (lf 5570207763) (lf 5570207763)) (node (lf 138001260109995) (lf 1008926169741606964) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555702301) (lf 108858899480584) (lf 53332555702301) (lf 53332555702301)) (node (lf 1958079) (lf 7674737348549831868472) (lf 1958079) (lf 1958079))) (node (node (lf 778273) (lf 15033172020) (lf 778273) (lf 778273)) (node (lf 15369543813) (lf 8855419053356566134862) (lf 15369543813) (lf 15369543813)) (node (lf 6778560549) (lf 990868891083964428) (lf 6778560549) (lf 6778560549)) (node (lf 3195179) (lf 1098992666073038928) (lf 3195179) (lf 3195179))) (node (node (lf 3825541159) (lf 136355548954736) (lf 3825541159) (lf 3825541159)) (node (lf 51132458688525) (lf 882796792805621798) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194319) (lf 846767993437601828) (lf 16175194319) (lf 16175194319)) (lf 3227987))) (node (node (node (lf 79187223900077411688054791) (lf 12215148598) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 93696104730989123407855638) (lf 1008898681950797864) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16376365252) (lf 134148203511816) (lf 16376365252) (lf 16376365252)) (node (lf 16980599027) (lf 91266713583654) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838659591) (lf 92369446043676) (lf 5838659591) (lf 5838659591)) (node (lf 68723839311925) (lf 9150566947541339553850) (lf 68723839311925) (lf 68723839311925)) (node (lf 794719) (lf 134148204101640) (lf 794719) (lf 794719)) (node (lf 17249050817) (lf 936852082492309564) (lf 17249050817) (lf 17249050817))) (node (node (lf 1237135) (lf 113262180548666) (lf 1237135) (lf 1237135)) (node (lf 127007486189767) (lf 4228022280) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175128777) (lf 936839987327189012) (lf 16175128777) (lf 16175128777)) (lf 3359035)) (node (node (lf 15772115115) (lf 900805692213329948) (lf 15772115115) (lf 15772115115)) (node (lf 100949364644900102929465414) (lf 107759388057668) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1990771) (lf 909824986230177828) (lf 1990771) (lf 1990771)) (lf 3178845))) (node (node (node (lf 5033517067) (lf 14631329882) (lf 5033517067) (lf 5033517067)) (node (lf 35737953558569) (lf 8264961095818015064110) (lf 35737953558569) (lf 35737953558569)) (node (lf 66526426882121) (lf 909824986230177800) (lf 66526426882121) (lf 66526426882121)) (node (lf 114852675792889672121417788) (lf 7674728338052042227762) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1507488) (lf 102265856147496) (lf 1507488) (lf 1507488)) (node (lf 516151) (lf 9298167925027583557696) (lf 516151) (lf 516151)) (node (lf 1013431976714698912) (lf 76971719819276) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3408135) (lf 936856481880997956) (lf 3408135) (lf 3408135))) (node (node (lf 319523) (lf 113263120072776) (lf 319523) (lf 319523)) (node (lf 48933703852101) (lf 134155384815624) (lf 48933703852101) (lf 48933703852101)) (node (lf 1117024664420122792) (lf 936849882931986452) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3227973)) (node (node (lf 1071961176664227982) (lf 9150449837458353291292) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8781650092016033906830) (lf 114355585351760) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867123) (lf 103361341259812) (lf 68727597867123) (lf 68727597867123)) (lf 3342691)))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 1335429) (lf 1335429)) (node (lf 1089973376620322978) (lf 8855446047466539712540) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 123159329751240) (lf 76971719622664) (lf 123159329751240) (lf 123159329751240)) (node (lf 16712130791) (lf 990906273405468708) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301723147) (lf 107214597963828) (lf 5301723147) (lf 5301723147)) (node (lf 33539064487979) (lf 1135012667535654964) (lf 33539064487979) (lf 33539064487979)) (node (lf 8191345281055680184474) (lf 103361341259784) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974943) (lf 945853784188928050) (lf 974943) (lf 974943))) (node (node (lf 85837127663781805736280076) (lf 123156980039726) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1614019) (lf 1135024762163740748) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 7748542315054057996300) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 1098987168514900038) (lf 3522845) (lf 3522845))) (node (node (lf 127005338443943) (lf 119861129461846) (lf 127005338443943) (lf 127005338443943)) (node (lf 129207314768011) (lf 6376062996) (lf 129207314768011) (lf 129207314768011)) (node (lf 13429788193594314408036) (lf 111057922768916) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3408207))) (node (node (node (lf 1409392645) (lf 3506559) (lf 1409392645) (lf 1409392645)) (node (lf 64325255864357) (lf 819747496258879528) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309182611) (lf 91262015537160) (lf 16309182611) (lf 16309182611)) (node (lf 13872528070710125068344) (lf 7674692302657953431590) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 14161207443) (lf 113262784528460) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150620029098) (lf 8265006136212335362102) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12839366271999406604316) (lf 111057922768904) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 8658067569) (lf 936849883469054008) (lf 8658067569) (lf 8658067569))) (node (node (lf 188431) (lf 105565330604086) (lf 188431) (lf 188431)) (node (lf 56630151028807) (lf 9150666037728258162766) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892455) (lf 97859890610196) (lf 1892455) (lf 1892455)) (node (lf 3211569) (lf 1098993765584830546) (lf 3211569) (lf 3211569))) (node (node (lf 31338833158153) (lf 6862945485923151052828) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535388872717) (lf 882803389875388466) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 91265370996772) (lf 16040911055) (lf 16040911055)) (lf 3359063))) (node (node (node (lf 13355901063) (lf 12885426211) (lf 13355901063) (lf 13355901063)) (node (lf 135802102669491) (lf 8043708250025619996712) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215151126) (lf 936839987327189000) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846315739) (lf 7674692304856976687146) (lf 16846315739) (lf 16846315739))) (node (node (lf 1499287) (lf 105563585773596) (lf 1499287) (lf 1499287)) (node (lf 12953559227) (lf 981890277923455040) (lf 12953559227) (lf 12953559227)) (node (lf 1843423) (lf 882782497342128140) (lf 1843423) (lf 1843423)) (node (lf 17248952545) (lf 7453376426261984362564) (lf 17248952545) (lf 17248952545))) (node (node (lf 8191210140627507527822) (lf 136351925076026) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489772093634) (lf 6375637000) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15503794345) (lf 936842186350477332) (lf 15503794345) (lf 15503794345)) (lf 3522875)) (node (node (lf 1540266) (lf 981870486713958428) (lf 1540266) (lf 1540266)) (node (lf 114912858300615) (lf 945864779774967878) (lf 114912858300615) (lf 114912858300615)) (node (lf 7718199347) (lf 990889780730806308) (lf 7718199347) (lf 7718199347)) (lf 3318163))) (node (node (node (lf 13624254603) (lf 16107462768) (lf 13624254603) (lf 13624254603)) (node (lf 66524816023605) (lf 9150593962542034059310) (lf 66524816023605) (lf 66524816023605)) (node (lf 1549304248486510664) (lf 990889780730806280) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 139105067049149) (lf 882803390747803698) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6107389979) (lf 113260972589096) (lf 6107389979) (lf 6107389979)) (node (lf 1564855) (lf 1117002666804346952) (lf 1564855) (lf 1564855)) (node (lf 843877) (lf 6567788564747913576460) (lf 843877) (lf 843877)) (node (lf 3227913) (lf 990899676335767620) (lf 3227913) (lf 3227913))) (node (node (lf 1400995) (lf 131954818023496) (lf 1400995) (lf 1400995)) (node (lf 12101460473106039095364) (lf 891789698409218060) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1117024664285675688) (lf 909830483788398612) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3162439)) (node (node (lf 7583834159) (lf 7896107269240841109532) (lf 7583834159) (lf 7583834159)) (node (lf 62127843434573) (lf 115455096979538) (lf 62127843434573) (lf 62127843434573)) (node (lf 13724936101522781798452) (lf 936856480001851428) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3260781)))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (node (lf 31339638579221) (lf 783718697629237288) (lf 31339638579221) (lf 31339638579221)) (node (lf 131956429430984) (lf 91262015406088) (lf 131956429430984) (lf 131956429430984)) (node (lf 16577880247) (lf 1098993765584617508) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745222795) (lf 117660831105076) (lf 11745222795) (lf 11745222795)) (node (lf 94905178124558541550665770) (lf 981894675969933364) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810525) (lf 936856480001851400) (lf 1810525) (lf 1810525)) (node (lf 2105583) (lf 1098976173398622258) (lf 2105583) (lf 2105583))) (node (node (lf 121506840682637) (lf 12214255668) (lf 121506840682637) (lf 121506840682637)) (node (lf 1613893) (lf 1117015860944044108) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 9002920912068589207564) (lf 1990819) (lf 1990819)) (node (lf 3227941) (lf 936859780415881290) (lf 3227941) (lf 3227941))) (node (node (lf 6715398561535624495238) (lf 138552827412566) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1053962173196812426) (lf 93464864047140) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13429788193594314358860) (lf 990906273405468692) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3539279))) (node (node (node (lf 4630683653) (lf 11275624488) (lf 4630683653) (lf 4630683653)) (node (lf 64325524299797) (lf 9297996775047603634216) (lf 64325524299797) (lf 64325524299797)) (node (lf 14832787653) (lf 103358119837704) (lf 14832787653) (lf 14832787653)) (node (lf 16712114361) (lf 882796792335859750) (lf 16712114361) (lf 16712114361))) (node (node (lf 945853788618670227) (lf 1008919579315667022) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1548349) (lf 8265105215404137693238) (lf 1548349) (lf 1548349)) (node (lf 16980353243) (lf 990906273405468680) (lf 16980353243) (lf 16980353243)) (node (lf 8658034785) (lf 7305793462074738245692) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319063) (lf 117659958689846) (lf 1319063) (lf 1319063)) (node (lf 56630151012359) (lf 9150593986731289870426) (lf 56630151012359) (lf 56630151012359)) (node (lf 1892551) (lf 108856349065236) (lf 1892551) (lf 1892551)) (lf 3162419)) (node (node (lf 1400875) (lf 8264898035527627112476) (lf 1400875) (lf 1400875)) (node (lf 59929625468997) (lf 882808887433527356) (lf 59929625468997) (lf 59929625468997)) (node (lf 1974385) (lf 801734195516096548) (lf 1974385) (lf 1974385)) (lf 3178841))) (node (node (node (lf 1188989884648439812) (lf 13423370312) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 135801968320663) (lf 9298140890235679752232) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 891806189405683720) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846119099) (lf 7231952437086679138354) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159239) (lf 117658213859356) (lf 12282159239) (lf 12282159239)) (node (lf 16980091067) (lf 1135012667535753280) (lf 16980091067) (lf 16980091067)) (node (lf 1843297) (lf 76973061865484) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 7674755369545411149892) (lf 3162371) (lf 3162371))) (node (node (lf 6510092321) (lf 113262583201856) (lf 6510092321) (lf 6510092321)) (node (lf 8486466157489704943750) (lf 111057050353672) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16711983305) (lf 882803388063301652) (lf 16711983305) (lf 16711983305)) (lf 3408193)) (node (node (lf 1540236) (lf 7379535384781250838556) (lf 1540236) (lf 1540236)) (node (lf 114912858267791) (lf 108858899685446) (lf 114912858267791) (lf 114912858267791)) (node (lf 16443662515) (lf 936849882931986468) (lf 16443662515) (lf 16443662515)) (lf 3473761))) (node (node (node (lf 13624369291) (lf 16912449571) (lf 13624369291) (lf 13624369291)) (node (lf 106115288719529) (lf 963870381587218484) (lf 106115288719529) (lf 106115288719529)) (node (lf 51133398278219) (lf 882806686598234120) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664395965) (lf 891810588660383794) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14698127515) (lf 131952670539816) (lf 14698127515) (lf 14698127515)) (node (lf 96718788228421268288241696) (lf 8265069196502723313736) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942183) (lf 7453367388276404027404) (lf 942183) (lf 942183)) (node (lf 3195149) (lf 1098986069003436100) (lf 3195149) (lf 3195149))) (node (node (lf 10773348927599102173218) (lf 14362001484) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 14027399367) (lf 76972190007308) (lf 14027399367) (lf 14027399367)) (node (lf 7315742763) (lf 103361341259796) (lf 7315742763) (lf 7315742763)) (lf 3293511)) (node (node (lf 167133284139054) (lf 963856087936237596) (lf 167133284139054) (lf 167133284139054)) (node (lf 53331750395977) (lf 120952655151192) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980582645) (lf 1098986069003108388) (lf 16980582645) (lf 16980582645)) (lf 3457393))))))
set_option maxRecDepth 524288 in
private def p27769 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x119a232c4db08c9098e17b82629eb30bd47ac421d82f2087210bc179042d086e0bc821a83a705dc0e9435f86320d7a1adc31906b50d5e18c835686b30c641ac439d86360e721cfc31b073d118626d846088c7136c231430785e60c1a182c2f3060913c626b84f0893b136424e449989b2126224bc4d9092d126e26c849a89df135c27744ed89ae13b2279c4d709e5419e18c9066a0c30a2483042e582c60b927c1c4db1f053ef60bc8fbc9f1f0bdc7c7508180861de212cc17504b141fe2988604a0fb15040d2507b807e0c9a386c7d70e1a031a83cc5310ade1444302507781b2039a83ac7490f771f8c3dd474790261d1a839c1c7056941c606b829301d541be0b080e6a0db058c184506b82ce0c22834d019101103b60b480eca0cf01642a5835ea0cb028c04f802a864f0c3c19350638a2600840d1506185ee186c06b8262a0bf133c36384e2a0bb130c2784fed88063fb2823c0d9208d416e0ae87e5022a1c5e3b4871689cf133c27350598a8215ca82bc5ad0b56148282ac62d20a71f74408c813102141462a0856e9a3f0ea41e18d1ea09f1a743518680a09b0c7418b844aa09703ec0478124a0931b2c341504789b618841a98466a08b1b2c7e1903b0a41410e18d858b0a41410626b81690d9a13c215cc2f5057140fe0b484f08e6b1d6c39a503d82c2051c094503b8a92151435842b7838e0ada105c173041540e632a82b89f871b2c7e146f98fae1be2689cd131a3e0f2c694503782ea15040d042bb85ea0aea81ac2f50caa0aea819c6b50be219b20f7c2f903dd40c61798163060940be0f5902d8b7216d4290447788a611da0e2c17100d6071227ac4150dae13d2185c6db0615346e68d902d1a0e0ea4697502d9a3640b41d38d08a05b0eb468dcd1d1a360efc67f502b81b21192814c2f50bb6177c15e5027875e0eac77e502580764072811c13d028e039a810c17100de071280fc5dd088d407629383288ee71f5c3b9501b815e00f412086e71f0940663eb870c8e1f1d6c38750178a1e144433050158a0e14243304f5b8a963d6a809c6cf0d09404636d816b06110b9617286cf0611403e35d82fea01b0c3c1da852706491676292866b0b39402e294857f02e201ac7d081c30e5a1c6a804c5d3015a031c105873f0e11401e32786c90d613ffe36d8ffea00b18ec32086b0a00701bc0e1473f90361cfa800c1f503f2242a7ffc4d702d613d27fecffd0a5a14a477f4ffd9bfa14946ff4db1836a06c46d840ef81de3bbc2958f3481df14942938ef081d703ac09f80ee9ff702f421e424f85de093a7fcc6f50ed93fde01a83249feb0c6402980a706bd3cae77583bf1e55084e0158f5f0426098a7f9ceeb0786348a7f8c07707353fbe07f80fb07353fb61fe897c8227133c27281131fd71f6c7f4c8230e25193e328864f0a413f9e2c185bc834705d40d14fe580ee0e727adc1751eb53f6617986d505060c2a68acd151dde3f6476f4d159a2a0eac1d48d269a2b3c7c1e18d149fc706b470c4cb3993e33041d48cb29fc30bcc1854fdf8a6217fc2b74fdd8a6218fc2b74fdb81ea12127ecc3b1075234021f5c4dd014e0faa7ebc077073d3f5632b843309313f4e2c385209fa33f4477783c11a4d3f461df83c51a013f3e6928f3107863bb27e6c7650fc31f8c3f04fcb85c61a0a7e4c0d702ce0a040764fc78c9a03dc1504fc585ea19747e1c5ab0d613f0626b84c509e13efe26c82f50cbe1ac27dec5e9017a08627ddc539009a0d227dcc1ad1f6f06047dac0611f671c7437ac81d0de93ec62d885cc9f5f006c0494fad815e09040634fab8d961a027d4c7f50e3d3e9e33483c50b393e9601783bd010d3e8e370876a9f4305b401c81849f3f15f42cc4f9d82da3e6e11e81849f3315fc2cc4f97864a16747cac76f0feb202c3fa4f93847a3e4633585f69f1f189407182628f0f1e1c40d876a9f1b16fc20c4f8b804e004c1984f898bce197c10d4f87815e03227c2c52d048206127c1c62501c611927c0c3150ba202bc2154f7f81923df6390870b8ffa1c2a373c7210dce1c2c0634f7b8c7218f43584f7980860cc27bbc111078a02327bac5af0b993dce0a0813f03de1aa41324f718b6207ba7b7c6351edb1d0c417880c8b3f135c27a459b86363db212cc5410376096402a81a489f3167c27c859a9edb162c040839c87d716ec1f54f6b862e0dec1eb83310a0e0e720f6c2f903d91a2626e85bb07dd1a1e343869b0d113da626e83ea8eff1f5c3bf477790361e1a370c6e10eed1e4e40087928e5b206c3964f6781b2055a3d8c6e70f611de62998f648dcb1b943bc46eb8dd61cca7b1c035006600bc0168f6319ce3d946754729903a1ca27b2c31707020cc23c7c5310a6637fa0f4c2f903d11bae375878e9ec714cc673472790361c9a398c80b0e613d8606e80e100553d7e06f80db00553d7606a80d300550c2617983089eb701640d24f5985b2058c1844f578e9e20bc40f4f55877e32fa7a9c1611ea3035c076418182da0602108c1750a2208440d34f4990b63d2443c4f4f83ee24227a5cf4f1e9625b420283fb16253d3e4c289771e9b0ffc1f9898e9e97100420183f715fd3d260fb88449e8f014402a81569e8b07dc48d4f43850a035c0754323861e0c8a7a0cf3f1e8200bc0198cd09e833cfc60e803918153cfe0188037007a303279ec15f05fd) (q (ReplayFast.packedGroup 6 0x7ba893c42d08c9447688e81010429449620c91098b764422891c1e9029e099a88ecfbd223a085a890c6db09e1447e324866ea23b179c24c511b8f361f7a88cc0f9024d445e1028fc6a21f0344887511581c6119a889c4e322234094336510f89a60bb43098205049e44363a5882ca04f1ae4813510ba0ca07ba884c0a703dd441e309824ea17b42f43cc51058db613ca881c1491ed143e613f8fe10d3a1a7c87c50a1a142045a389c4b10e2544060e481eca1ff036480750fd8eb61d5287dc14909350de61998378a1f306540f7814f04c943de2168f82a18b0b5c862505d814e417287ac08721e71c1c3ba44558eb603d4324813b08aa120a107c1cd041d43c68598326a1df1b5c2cf50ed8d963ec2862d0c7038e0c2409e8141218943ae35290a4841f083c01550858d9a4212874c1c72069439e0df90c381e6430a07dc0f901f600aa872c0d908cd430e16590c2a1c7086c85347978f921e5a870c61d0d61437e1c390dd8b520f4286dc5e30d6143660b190d78db20c2286ac7650fc2139a045c03b0115434e2c481d2a1a310b424c86a308c9433e2618684a19b1b6483550cb89621ae427250c98d9e41aa863c1c70d361a7c15d81492149431685286a50575430e32582a29ecf136c7b350c18cde42fe403875ea17b1ee422c50bb8db6428a85cd023211542de216902aa16b09a407550b38e4a1dd2858c64d070e1212072c26901c942be04e83d2a15b1b6485150ab8cbe1272851c167214542a60a0814f01c9429e06b82628c23184410550a5838e07b2414c5950d6e12cc07a8649070e19bc4148484a1470a2c7f050a18e2e20aa84fc0f70c9a0a8a84ec1d303b1426e0df81d8a133050484bc14f01cd409e81384e4a12b15040d1509382ca167a848c5a307a1423e2a5835ca11b192424248298eb620a2845c161024d4226083865f0935421e1a683ed0d52119a842c4c720e5420e06b8292a0fb3f34272507382ca13c282fc5b103d941762dd81eca08b020c0ec502f8f621dc2813c66f204b201c3ed430b85e60c2a378c7350de140763f487d8a03704ec3f6500f869a119a400c649100116e60f78f710b7215ba804c09f03d1400e2d881ea9fef1d5c3f24fdb817a17a410d4fd18b6207540f54fcf900e19c27e1c1752089084e17b82129f2f0c3c7cb4fb982ea41f27d3c2f9205d3e760b99008822705740894f9380663ee27c2c031018d3dde01b8f769ee714b47c94f3d8a4a3e9a41ccfd11f9d20de17a9072906b135c82e48338762409a418c3c3204920be3288fc2856f0be415b482385d6403a410c16d20352076187901c90370c3c7fb48138b02400a405c6d90b9920062688fda8fc7050c7b947d7807a3e121c8c52d1f3905f60b6817c838705c40e1431386260e42272c4cf09c90d0e188834286930c441a4425185de09420c9c16f032506460b78190831f05bc0c7438d86260e32126c2ef0499092e177824a853f0bb414f418382da060a0bfc16d02fd07060b881c0830b05b40c2420d82e608323e5c2eb1e790bfe17582fe864b0c3c1924769807e0c8a190c30f06410ca6187832888530c54214434586220d121a3c311068d0d2e188834a884b0c542124427862a109a240c4d109011216268848487a313541e847678ed21d9a3abc7690ead1d2e3b4874a82771f8c09d47158fc61c523cec7e30f391d6e3f187ca801f1d6c007473d8eb61cf2392c75b0e491c1e3ad87068df71d6c37d47418eb61d02374c7d70dd11f4e3eb87d28f8b1f5c3e247a78fae1e9a382c7d70e091ece3eb87b28ddb200437647ff90021ffa3cdc8010f351e1640087848f73204c3dc478390261e0a403c82310411f2641187c88ea3208c3a847e9905e1fa23dbc82f0f6d1e5641787948e9f20bc3a74743905e1d0a3fec7fd100d1f463fe87d08f871ff43e1474d8ffa1d323d1c80b0f451e2e405878a8e73202c39c470190161c023e0c81d0f811e8640e87a08e6f207439b471990361c6236fc81b0dbd1eae40d87aa8d3320d434c482d90721a623f7c8310d311fb641b86988fd720cc34c47e9905a1a62281c7eb0a051f9e3f485028e331f9c28146f18fde140a377c7ed0a0504ee38c813a809f1bbc02746ed8de2013a007c6ed001d1ba6374800e8dc71b8c00746df8dbe003a389c15d099e13943ed88230e2603cc08a88210c9619b43ec882f0e9e08b41504f9b82da14947cd429d85da0a72150c2ed05410a8e17682a289071344241445789a6115a22cc4d308b10f5626a83d4879f13541e743d389aa0f4a1c5c31307150e3e189838e87130c4c1c4442b862a10aa271c4cf09c5138626784e0a087057c82f44f589ae13d2185c16b061540fe26b903ea057136c815503982ee410a810c2f520713fee2c090209fdf0c6c7f74ff186363fc27f2c5e91ff53f5e18d8fd69f4314a47d04fc182ca3f027c4c1791f113f1e1768fc69fab0c6c7f24fbb86223eea7bcc3171ef1136626c8fd49ee30be47b841eb85f207aa0f8c2f903e10fbe26e83ee86630c5c198449589b212521cdc31b07350e6618d839887d313741f443e789ba0f9a1f6c4dd07d9098617b826084cb0bdc132426785ee099a15ec2f505790ad617a82b4834b05d40d241a182ea06820d3c175034d08560bc8214843305e410c443d863a10f20cfc175033d0d7618c835c88d3136c234446789b6) (ReplayFast.packedGroup 6 0x2c460e8c4d187202bc292817100d602663989190809f0c543d586df085610a40678099031a0d047e38751009d02c6376820300220054016832f065a15dc2c585790ba20c540b6852d0c1e061405780b10e361c845a88b4f1866308439687190ffa3dcc80581c50bee17d42d3864b0d6a18243f787b38ea20a82376c7b30c1e02cc0578c228c1f14b40088015005a0cbc19685770ba2162c0c287210ffa17d42fb86b502da15e418a871b0e321eac287842b08521344228864906ba1f9c3078c5f08a6318a307c60f02da01ac80586df05e2169c0678099031a0d0437686988fcf3194657806b06821b7a3d9c011002a00b4197832d0aee162c28785790ba20c5460e8c4d187230ec057852502e201ac39881c303c231242e784290f6a1ec43a0800f0a06082c0c68243034e30da2e7c45108a6173a398c50f0af20c5439987310f661ba43f3842908a20d042e745778aee1c2e385822b045a3072385cc23048230ea2bbc58b0a2e143c2e883150436086414a82f50aee30746268c39015e08e40b8806b230230f439982530f661ba461b8429009a11442e7c35d188515de2c585870b06143c120852d046e2d4c6198c21184a4604396871b030206a46584339865a0cbc0168015002630d46278b6f16d602bc19c8cb9199e14a49048c990b9e1c6c7d08181045208d40d48c7b190e15dc385850f0b06161c658470b83522dac5b7839d073e16bc7c4900520b21fc22e7c02d186a02bc6278ccf0a52482464c833919720054009872d0f5648641148c7b18ce0e7c23e842b0b9e1c2a633c5170b16086c6338295230148660168c35015e313c3738ccea323071414a821a996340142b943398672333a3f8c1ab18b90ce661a8c4f065a0cbc01680150022333423b83391f4111de1d89190867301b41d88529015e482411a8c87045231ec64c857d02da2dac5b78315030206a42bb85bf0b321fc43fc87770dbe1f141c683c9243215cc1ad862919620ce423b52198a8214fc62e804d196115de2b885770a2214ec10d82a92009464603691908e17086c14a82a50e15485e29f835a8e17460463347038e161c0a90acf7f1f411c263d58708a4270d6c6215211852a0a9461d822d0419483e1ae8c2aa41b30ac2298c30a417194c24a52098476043c7bf8184a40f05b43eb52058b160e7a901c2e703bd48062808312a3ff0ef40464f8d8afa0ec41c68f8d0b3147f603683b1010d47ee07f849ca3f30a9410d438d80da15f41c651f784360a541529181184146560b69194a3eb08fc7c8810f101240647c351f384a606928f8c6550d050e361d8838ca3df094c10c51d1a3a21ed2373c6e71f4146568ca87d6a3db036423151eb87860c928a0c625228147a6283850507ae0d6c00d839ca3cf01040c251e58a5e01040c051e3815a031a8f0c6c709c9477e36082ff23bb474c31851db8e7e1c6a8ecc0ad0dcd475605991d4a3af19fc17451d58bae10aa8e9c76710311d6639f8758a3a31c3c06351cf86fe15b28e6c7270321472e0d58180a39300540118092a38f0ca47ca8598a38b008c10a4f918ba23e428e1c517042d47062bf8f3c82ff05fc8dfcfa90b3146f68de871aa37746ec3fc51bd8eee0e328ddc705235546967fc83269ff700d48d246f18b021bc47fd51b9810a1b7a8dbc5170c0946968d283268b1f163c38c51b5808243c40c151b38096018a8d8c217042a144400e81a6a35f01d40e951ad8246075a8d5c06b010d46a687881809f6b012c7da51a78b1602040e951a58eea468e37d8062a34300cc7db519f92ba243c0fb8984a33b143c1ce519b885246663d8877ca32f3ecc0c04f8d87923e328cac7b30e452cde59b8f4d12e9464e2a58059034d46463918705010d463e1eb859aa31b121c7eb518b80de16041c75189817a17a410e51878fea165a8c2c0c720d217d2545c2c31515460e03b8092a30315fc0e2517f86e60c9a4e6c9cd13960b144ed5179807a45e28bec53f06b945ee2eb80b3085145e63738182a2ef06148bac7210ffa17d28b9c1510286039a877c41321dd45c61678822a2df0bb432587e8a2db0b140688613040a09ac12788230e861d72190c041064245ae8598180a2d305dc0ba81eaa1b7179c86d51678c1a0814136824ca2cb192c3375101805641948805163807a05f28b0c5fd0c0640b28afc69d08cd4576305846f0c59456e0a3849ca1bb027486e51118946192435c815d21960b4c888430582ce0c128acc06322af3ecc0c15155820e197c24c51138d72444a8a9c4c50da641ca078c08501e2045a8a8c0f30c960a8281ac2df206944160b59104a29f188c133514d85c20c22128c61301a209428a2c28d2289452e25881168ea71d1c3a951499bde06d464b51478ea21fba812c52f064d19c68128670a28b1b547f051439ec2119a897c0f30596192c897514181c611a2793c649204d3b9630586308177346c4198ee507863c9a05bc0bb016e055a89fcf251a5a0eac77c513d895a12bc2508a14a27710b42305139885a112a89bc165098a13ba89ac9ab07ea264a899c69b0b992c8e8998b23168d44ce4d583fd132544c62dd80a707d9441e0689106a25f1d3c151512d930e2cde1fa83ff12dd2c8e59183f5166d44ae4d589af0806261a894c26b128915d62ba85050aed43a607e90e88e930344309813b0e92093a0cdc0a30336))) (q (q (ReplayFast.packedGroup 6 0x307a8b5c0390301173e01d85cea1bf027486f50b181ee42c28a6c52f2299329e36c8fe081bf037c653404f81ae013a042c5af010945461659150a1d30b7c87450cb82ba432a418c6cd10690c3e1878830902705c440947cb8d8e1f2a8a6c0410649169e29785a6a28f01ac0e1c57f03854486295917ea237121c1cf51158c4a4452879c53b0a7a1ac2859c5331ef1423e0b1914c9fcb13047f250698c1a093a81ac07500e207b2805c4e522360f4a7f2c42d1f4303fc24c4f9382ca13ba7c4c6a90d4a17ac82b4f878a26142c2b64f7f9efe0dc41b58eda9eff32ac1b18ca09efb051c09f81269e9b150c1ad4f3380a6055a65ccf4d13060fe44be4cb1996210141ff8984996326a42008982994f06641324c87990e359c1118d44990f08ec1128dd498df31bc11482411d2931be6d1822b1ac9319e633822b0452364a633cd6104823a0a632c1ad232e0172630d0db0435317e25284e296df11b45b74c3d85820b0c4ec4c3985820b0c4ea4c379b3e385c1208f328b6716cc2904c2d8d4a3da2612c16b2241169e02085a698431a7c352868083171b540c54c1f81ea057408b4b6f8d7e3b92281c03d0482140a105c5d304152dae229917a96b3177421e4b558bbe18125a9c03d1efe060a3dbc7b710192d3e0008326963f071c81a48b987ee29623f8c03123651fae1fe91108fcf3df401e80c68faf1c740c0474182e2078c40947358df61e0238bc71710591cc60248f928e0343cc19246f1940a129458f46ed8a5e479a307c8110fd50d1e0268539068d140e2e885031f0d182682986348bc715f41d6847f0711173e1d583288b4f0ca485991e68aef145c21e409b8bbe086a04bc09701361b7a29bc04122d60ca2281d0690bed10ae23a84238f821db20a2c153028a039a1c7c7010ded0cfe1738684867719348a39116867304ac273433782be1b1c32484a3059e45c485f866c865f00bc108d19700cd071618e8fe4838309040c1419189ee0c9a0c6c57d0a4e471a0c5c167051e3f82058c059211d021620883ec809f0a14132400d809e31240278c1d067200340c58239187a08fc61f870b015e2d545ac85d1002a004c008842108920214622839d073e11f424684c1091612fc21587b50e6a02c414a82a5187201ac0e0905d03c630dc1298211043102c610a82e904ae0954180830302ae0f943584085983a062c11c8c3d047e30fc38580af0ba20cb4016801500220c5403680850f6a1ebc3d887410f163134292857d071a02c40b78171186e30e41299211042902c61e4800f0162140a042cc1d015e1744042418b983a02bc2e8802d18924744042c429010a114c29f8c42816314dc19f9212809f0ce4410804e813301340c8404f81620ce429685d1065a00b4008804f0e16061438d87ab08521144618845322fa30aa027c3390a5a1744016804f184a08dc0c287210ffa02642fa404f81620ce429685d1065a00b400a80110316060438d87210e5a1eac3fe842908a230c42298c2b06ba14440278c32831706a40c591f30219062e288821904a604360d58c1e81630ce40168011016602bc61180b10e36043209dc5710ae616bc802410d8a5a061411b8c25030206a40d58c1f019f15048f940b18026003405780b31846002c19c852d02da1744196801500220c54210872d0eee1eac058823d184e30cc8fb85110bc6033c1cf8c2d0afa0ec41c6838f0e320f24211835b1856118419b8af2819f1744196801108fa1094228835d241902c6057852d0ba200b40c287210ffa17dc058866b186502c62e8852d005a02bc0c287210ffa17d40588099184902c600a80af0166308c3968c270e4e002405891f7186502c661385d10a5a00b40c287210ffa17d4196832f0086005400985110c5215cc0d481bb183e076415281d3042a0784121818e813318ac618404f9ee647dc613400d86721744196832f005a005400883150af2143c28b80b1009e003405980af18463074616852d01321c6c390872d0eee1c643fe8c31019e17d4314862b184a15cc0dd8c1f0a7230ac1ad83c9071a30ca067c23d0436309c14a82a5038a308204cc52d0a2e061411b8219184a094c8e58c1e809f0ce405885170af21744196802d002a004418a804f183a30b40b6852d00da026438d81850e1608f411b821b0432309c6128295054a094c6108c1f038a0604378873303161ba204cc50f0af20c543d587190dbe10a42288341241d013e19c850f0ba200b4027822d01324744042409990420ce2027c821009e3132042c32d002210a42e78c48809f02c428b850f065a00b400a8011084214948fa804f010a05b46228c39187630fc1d882a5043a31247c185cf1171021629285790ba20c5404c80850e310266027802d0a4a47d428b80150e361f5c61c8c3b23f230fa042c04f005a14948fa80b10a1e17441968011062a1eac215842908a20d7404c80850dbe0d0462182410dcd02160368c4518de32346308ca704824854152833b010a2b2a04cc4d10eee0bb47e3864d01ee1d543ad80990dbe01b462284850482044490a4099819e0d046218ca7048248541c6810d013604ea027c02d0a4a47d42bc85d1062a05c404c804f0e3102660358171005a149428b85790ba20cb400a80110e361f5c04c8c3a809f01ac0b8872d038a013c0e140b18a2e15e42e8832d005a0054008858b0dda) (ReplayFast.packedGroup 6 0x2c62558c603184129fe3058a7e914f488c4538ab0968f144c95c4af18d5e1a94356869f25c92ac65a3922315e129ce2c1839c914f07dc53b488583ee29ca3dccab103ee29b219cc60b06711e664538885059a226219cc33507a61e643ca87b90fb20ce490952e791ee0fd447a52a391fa0fe447b526581720a9c10a521980a60d6a22cc60b066a499422c47bd88de04b685e92a3025a48643de528f8d5243942a1928ea5cb40ec0d352e38b5e105a970c46d24d94b7e2389284a5bb43e422552db8bda18ca8b2cf5722c94b66257895ca5af3b94306893ea54f1d4c14e501d899e407462f4aa5895a128c5524113895e044a891c4c1254d36d60bb817502f2448a62bcc57036a36d296ac53b0ae14b4e2d685af0d5218dc06c929f08ce415c00f835aa5a302741fc90bca59f48d4886836b18cd4b360b484f50b5a16bc354928f21c94b2e0ad82cd05fd4b260ba81bc887310e42f552c7836a316292dc27724b54b161f990de8f93144428b85bc8eb31354858864d0f910b563ac82d4a56f1abc35286ad0d52415c7e1817702f24ada961c7cb0c1645bc3ae52b7a56e099a960c42f08c94afe09e8308a50b1ad494252bd89c6444c3ee8691102218b240ac6bd0be2165440a862ea57708143ee87d90e8e1d3c8b381e305394a160ae9284a57314642de52b7828e0af295ac6a50d3e1324959c5fd0d014a161699284a5633f6c7c15285896217c494284e28f931f243f752af8a7615ba956c53b0ad916ce2db85b2a55736246c8836718614aa60b59144a54f10cc7d052a5a2c2483a951c0d12425184e40886130bda3b92933c26b24cd4a8694f852081c3119423080e106b54a7e18e831908c143e60bc831d0bd214823f1c27f21f206543f1468d84e20232309c61301a21a9435487b90e8e1a3294ec23f1c494a6e1168dd499d333a43b552998702112c7de910ca52f34f46a083a91a8d1a3622b91070842080c2f54637885e40aa319c6370d1a18ca94ac42f08c14a4e2178f82a52305a427a528fa0ee0d5a946c46f21794a1e35c9286a5170364924507d82ba235a411c4ad059e41f4411528981b241ba69fc15f059a34fa8ffc8110c5d04ae306808d040a47fc406812b0e8641a2943c4ad09c131760d581b518b94a163ee87db1022201c318869120654a0e85887978f2e437a940c49d028e11a293fc09d217b034419a8613217949f67ed844aa4f7180c90752798962128c46b8fe512c5203e4078630a26b44d44c3527792220fd448b429f89a20cea125c7430e9e092c0f1829ea4eb05ac27a527381c6099a338c6bf0be212c486582d30ce10cee177833aa0b7416c2725271894a402a91acc6f1c36350c1168dd0a21b1c2c91a472b8e560262128c2ef0c264434128526f827a126285ed0bd07a549b625882d11f991b8e03086f50dc534fe2578d3ea4d71b1c69fd07d0f95203e403880e98cf319c69f52698976126a933c2cd2445499609b83d2a2af455c02e526388e20fe4911526180820ca2786cf0d1981497e05c81569f9f3f3c3af525d8a6214cc65242118066084292dc2cd1f99496678483671dd5495e29c834aa4ab0ea440e51bd80820ea48de818084cb038c13251cda39a1c6a8c3d1870e3d3c3677783671e19026629c8098a4a703f410c82b89edf3dbc12847d78e6e1f5a928c15b05a2208a63ccc33045231e2657d24f199632bc1b28ca2a49f493c76e836d1df1493e1b383731e291c2e3858c35045231ea8a5c03d03011c5e2678717229549361f8859ea49717c486590530c5d492619984668b4f09042d350678502085a389c6b90e253fd68338ff503d1491e1ad80a303d1298691b80590b763d3252dc93704da248a528ca5b14a22982922c0550349490e1168d349a7f381c69f822d1b99490625c8c24a47f3f6c1334cf39bfa33cc1d58e0ea3cf479c6fe83b719e548f635f91fea47748ec91e837506de310291ecdf706e6311a91dcc491c2a0dc46fc4ae395b62bac1fa8ae2a473041c15e40898112383c6fe83a71c4d29461fa8a50a46f01640d14db7989206c46db52358e16313a919c99113520fd44c2523185fe474c31a520f8d4a1a7c907522f8c96443a916c6b50be218c2915c25902ad48a60d88dbca44f1e7440b52258752206a90fc28b051e15d2395c72b0efe3eea622c3a9188937ce90f8df318820d946214df386da0dcc6f9522382be4352910c1690b3d487e6248df906ce380a7fdc04b1ff548763708348a43700c462052198ece0bfa90ac15f23fd484e19a8458a4230b6c10d504382be11c486a4ce98e5a204a40acce910293f368218fcd0f95435636390d50f95483e2618680a41b16ec20d501d8c9a4072904c4c5083547fe23891f98c12139a8fbc195009d37ee1ec859a811b183431a4089811237ec1d68df481130ea41df8e0c800702340018088a3eb414c2734ce98ffe171a673cce91bea0ec46734ce987860ea467451e7876a0ef46734f299dfe3ca41d58d30a38f174c056820c841702b410551978a12141412991f3003a087207cc0f9017d31960198c6482ff14a40bf519180724852373c0390dcd44068b491008e93134c3a451338d4a44ca109c51d04253e5e2938f96865f06d41974f91847e3e428c0c02f23fd06361d4818c9e4f128c793514b82ba452a389c2c90e253e761168f9c98bf057462f4c1f894a)) (q (ReplayFast.packedGroup 6 0x49b416788d29c9725ec4a388e7126a0fe49334b4792d224cc4728945135644b49334b0991ba0b444ca44f3827a13ca4e3cfaf06b5215e36086bd12cd199e43b81f710b1146e0fb8906898f241449881f712450f2e26984c6867b247c495893512421834269916e841314ec0d4869f04120244847833d0ad215742e485ab0b5e0cc484983cb110a3f545a343cba5120d5a19ec69f0412423c29d851b0cce41cc19e83cb2125199e34f908f0b3a2b042369289116d146e34f8209211e1674047809104d20a140b088572512199c5609093081e146a333c69f211e3d2404780910cce21647ae906e8ccf057c17586bf099e1a7c84786a50b42392c45b8817101a182c3f092310fd2138c15f849f0cce1a14462c91d03ee26c242bc20902c21a7c8478f49011e024429d856d0a1a23121e5c40f024616f42c281d684131a7c1e582090b924882104c28b04111d0620792208ddf43941ee859e841308241e5853b0d4a1a7c19e828502d2167c20791c90b7a1f2410c85852046075c15e883505d10cf62ce869f0d524bac309846f02d2167c1ee90e5116d08262ce83cb037609a429d81a90d3e1aa414281690b3e42048e48e4f1e8a0d841bf840f1e2643942de8fe70f92271c2bc85851612086430581d71cb60afc03286f30df21cb43a0820912ce4bfc4714209862207dc49b8857124625744af8593067a084437782091ba93d162ce8e4f0d3e05a42cf90810a761aa4975856d0c260f7487289c70c163d144b3893111c63ede0ad92b29e8b493c0fb895d0b2a49ec4b54e4f921623444838905197b056c30692b28c27256c3098976916f271c48943cb81060f2c14582690a7622142b4859d116e2b068de89a8916f1684354846d0d7e22dc4e3902b21ca0ccc1a685bd0b0a075c15f8ac111ae259c4af815d085a02741fe927112c52b060fb87cb11c61d942168715183e268a4e3c96103ee266a45bc90b120a234448992cb059a40ac2168765122a1c5460f48858f72157444288b712ea11bc9698998916f11b423892d312e122163dc86a912f221ec4d5887d08d6415c31b899c8f7316743dc89a908e225da3dcd1bd08e2256c309c1f7121916767a289ae87970a2c2ce85690ac60d840dd82690a7606a43548f490f720df41c0828521ca221489586130b7a3f9c2c281d7057e0f2c2e28ac11352259c0af923087973c5445b83cb1e49184e1e488b70b8a2bac45388771286266c3b086130b6522de7278f15199601249748346910b3cb470a8cbd006614a472d8fb68f7316742b48361037609a429d81a90d520a143dc89c70b7a3f9c2c2888503ae26bc15f89a912ce250c0af88b6938f0e0c142836104d206a41a683e1110a26bc5608aeb0c6a20643b388a792ce24c496588e28f730a142b4826907e20dfc87288a72602271c3dc8964a6031afc72588170fc2139c83ec15f20f9392e31a808d1393182c49f48a79392229c4b4459d851614ec0d48e4b0b394bb649782cd11c14ace1669230a37b245c0fb89649e8b3d144b44e4b8aba17242d585af1c95380e624836b1c05392e7d78f791faa0d6c5a3cb4724b22cdc4b64885910a4aca53ac1d7061201d409e91bc916f18349184885a6023bac79683a91e35167629d81a925d64b74976856d083e148c2ce8977079222da2cec1bb04d206a42ce88852566100c725459d879229d492c923b07c21672959d2b32603171478952f9802e009404952e588360e0a72cc35100b5084e354821304c64be482b47419c863c0c3a08e58a5673bac7968e150a4e0c827d7c0111f5d32c68e4821a916f496491d83e119621672455c6a50d3e4aca454d2e5115222ac1ff88b6a5031a943549280a5ff056c9184ac3858e2b0a92fc6af0d5a02d492f44c78c1617c48b7880d22b90cfe352869f098e0cfa97ec07d25dd4bee36082fea5f300a410d52f78a860d7a97ac3ab1b154bce2ca90269e13351c1168dd8841f083c78492eea5e3177c10c4aeb8d7e1b045754d69845635a2918c6c1246146f635281d505724bba789ce231df214bc7894eb780964682725ccbd1e5a385475b85290e6206ec7254b09989232d46658ca10a522c22578c05515e1396e02580491c85167665e8eeb1e5a3c6c79780330afa0ea48de818100de1c7c72d87f503aa16747674a75880a100453a81f715b13c4e6658e230e62393a560c60b0c1a2b02664cef719920d9c789524fa49e332a977c58503a549667bf92591979271e4e389eca5db14c495652dd8a664ab28a1c01321393c26011821a8333150c1ab401f803e006c00881991ebe016a4e4c9c913dd2d1e70a8f2d1e123c6c65e8eeb0a520d9c584c3a9064104b6306812c8427037c1094ae3a53e450a569c2c1059a0b3c4f24ad18bbe4b7255fc17703b1146e5a386af0d4a1ab434f90f30b7a146c462cf5d01cd22164428ad0916722cc456cabf118a11b445648b39166232a462c471157d22164428b089167231423588b2957f230c23788b08f731b0413487b925961d84408868d0c6a182c55f4a1d95c6287457083f715b128761fe840315a5229e1348933059a229a4e4c9c903ee28724e3c9c7142d4bae35786a50d5a1a7c87992ad0a0e16f24e3c1f7138d2b3e07a80f3159d4ba63c086fb00c922a61fc83f511514b9645d88bf07e622c296dcfcd0f96127c3b08c2110224b6a95cc4b30956) (ReplayFast.packedGroup 6 0x4c0c09c481f8ece4b2a40ac63725411d5682a84e68673058488c41398eaa082419c869f2146077c17481610271092e3ae874f0262092a3aac2090d521d543d9c285103d1d563d981350b5e1a7c851820914b61d544b292e90d3e428c491896b03be0b7492588d68eab1d5434f90a314b61ecc19c81350b5e082440a891725d224bc2d7898f0d82168435481df05ba238496587650f3a492485748158eaa1a7c8518a5b0f660ce409a85af25ae0afc16e92e90f961d943ce87e102be1b042d785a10d52139423383331a36247485789948eab1a7c8518a5b0f6604d42d7875512d6259449189610be211b45b788170fc24ba4943895c8eab1a7c8518a5b0f660ce43608755102a26b44cc85f10c164b5c16e88e124f24b2a40ac69f21461ecc52d820902be20540ef82bf05ba4bec911876508da1f844cf90cb11bd205609a85af25d11d5652d906f0ea91ece09a85af04121a7c85186a9104609a440f8a5a87971afc23691f516dd0cfe236863086731a7c85180d901ae0cfc3d98a5b026a08242d081df057e0ba440a80d701b216bc34f90a3041216847be849f0ad2221419c86c1168e3f344cc89750796254a40ac92f126a248c4958921099e1afc96147b3935626cc4b4893312ae26744a2815f22d91d56497893511a6248c970892a867f035c578826901ae036409a85af0d3e428c10485a103be0afc16e8569110a2c2419c41358eaa05a434f90a30412168426388151066443c19f88c50592192c09a80d7027344640ec41358b3a215c2638a5b0a3608144168139026a1ecc834510f8d3e428c40a875502d2082441a88330b3a215c26385a1118a0ba432581db2232036406b88b714b6443c28d48158eaa082495d930110294aee0b488a7850a3d4240ac69f2146167426388c5041249c442b875514b6146c30692bb114e05a434f85a10b3e467c1f88814a577167428d860d14b6131c46285f110ae49e68ff8760a2331abc356858503a64bf403c8156905b0bb4306826d040a20b43a587571d7b41a4098c1310541207e85387b983b20a940ef47558d3e428c5608209257a1ee446292030d3e428c41984c70b3a08247a7881f25b2082455f869f2146167426388331e9e207c88c82c701e641f42d086a91d7a429c06f875503b144b625f86808eab3f6c101869f214620cc26382c701e61afc7a48abf0d4a1aa40df8585234e4bf414e9143093a1d5410789630fc218dc62f846d116d3af64b3890b098e167435f84cf14b6146c30692bb067613944b185c5097e3af288cc69f2146242c4198f4f058e03cc83e82ed0d7e133c7a485a104d20a1428d860d040a0cec4b184bf25b62ac42d9895f013a1d2445b80d92259207e34f90a3058e03cc35f86a904ee4b2c3b0875d0e8e1d3c40f851b050a429c101909b0539207e3068205222e459c1279107053a032c45b81e3224e24523dcc69f214620cc2638ac10b3a082435487b90592192c88c9279103e40cc24f84a312c64ac607f908aa4f31a7c85184c7106649e435f84cf0b421aa48b7860b0c1a22dc28d92b1214d49e632582c90d7e133c34f90a30d4a168413482850a361834887916f116e207c93c9032a233058434f90a31066192c26382c90be21afc26785a10d5209dc0af91710ec21d743af881122de201c5b7860d206622dc28d849f0c6e0a14853911904354af634f90a3098e08243549303118a1ee4938c1610fd703f416e81248f7316742f88ac10d7e41f47a784b105a64af42ce8ac124e2259c2f8846d0f7222dc06c90ff224e257c3f58962a4e312c42f88277066e496c23688b701b2449c93889a2a6070824980c2df03bd424e306851a9e9f424c4714d1b896212b446d48339e9e255205dcd1b017620cc1e283c11dcd4bfe43383f510c50fe649483f91249208e4d5882312654bae2f88336a5d315a459b52db897e22aa96bc20903bd3f3e2598fcea3a7474c3195227866a11bc9138ee4a58b474c91652b392d60b4c4915227a44e42ba925c4b105a6432c3ed880720661a4435c924aa4f73f6c8a04193809a064a938c96303ee2452849d09311ad439e3a790e69e9f3d3c4a447b38f661d128b2d1652185499e03a81d693e30b1c16489f091ab0b3416088d48f7b1b044a38995133e25ec30687bca4c710542765257824641ca90ac23b1b4547e62598982a37b0fd44c44d3f82be139a318c8df12c225fc69f892a867b1afc35285a102be139c3ee8811067a41242f692d70c610cf635f815f09ce1f943b387d9067a43548b882c112b12316462896aa25b168435488d71292449c163833b12c5208e26f89691366261c89a815f0d8e208a895c6c71a7d44a635f860b08da47e2104c20901d52bc657881bca12707dc4685013869a44527f3c95d12b60fcc4af4f4592f2264c1f9898681db035c0764f1389761a0219cc96912b6242c4af896512c202741fc86bf0671296e7898a5b12d13c4e789827704e2247a789d12912652cde59b8cb912d92d1e4bd89ad128e26541fc860d04e22d1a332c7e90cca18b272dc04d24ad146e49b851b1285393e1719012997b25c4489898b12fe4b144cb4b478d824852584cb4716124b6c4978941197a2382725ce4b059e0b444694e4b91ce0b3449a4b099612392c72788d911c2498c46e4e4f82b649b4918860d1281392e4ca8e4b13592c269768b091c96)))) (q (q (q (ReplayFast.packedGroup 6 0x347c4f98a0713a2192c35a9033104a2044317915d0c0e119c4ff4a55893e0afc2df85590aba07640df859b1a3e12e40bd8a5513c227445028a010c9640cc07b8f57054529564a6881da15e261a0bdcaa914aa13e43fc8773103a0c3c0bd8cf4a15f1ad432590c31eae19b2853d011061616c40b581d503d641d612c80e6a0ab1e8c3b7501d8bb61764358501783764162807c6d11f613fde30b86150a4103a606b8169051203a25a3c625168d3f8e26184ec9f9f0d34807814f07d9081e103824e9f87154c2af864e9f6733441168ce49f23490c6df4f4588ba015c1ae443b8c32119a033c43b09390196033800100c9391672288fe9dcf151c3584e4da1e615b268dcd1b0ae9392680b90f29c8b23c40fb88e89c1302c40f785bb0331347636984f083e305d40f84b59889e2d642234d1b837a15042b64d158a22486267fc587073104c63b0875d0e8e1d3c098824e997b0b8c8644c658a9e156c3274b4781c644547c1870d247d2d162ac854d0c9d2c2606b826695e315442ae864e900705a4369859e82fb05f402e4485836a2512099c3870b461adc2ca84a70c92171c401875b0f3a121409983d095d702bc0568e7094c7298c25589be959f00c48bf45038a5a140a55ec5251f21298630e92c094a31af45754a4f8ca649a2526c61d252928de0b48834929f00d489049458a5245aa49fc657224518de30e863684cb1894132470d8a9648da26ec0af0e1904ee26e813a8f7b1ef44a2893f15b92516137827b157924fe1398ab48a8b1514530493d87ba3d32442cd15110a0ed41de83a319fd138e35f84e28de31bc458d48d58a7614cc2b848b98b060e62442c885074a0edc77348859a120e8468e482d8d4a1aa42348823828e12623d9ca510f66100c45c47f38f421fcc27c481f8a8a06823deca53148209c451b47b79c9a3f8c66047b3949e0ff45264795877a0e8c68c417d9f6605f2376c6ed0a5e010487841858066017c7d981848eb332cc1d083b5196d1bbe1d08e488d5f15140d146ad9c320ea47044385835a0e12318c5d30bed115e2e885f688ab01246324385809200cc8ac433f80960124722433d807a30a219cc52903050c862938ffc81c31aa42a180e103310aee2978320849b1834126421386320c5c1c14209817a112a07ec1c701fa0b7415d41db838e0b7c0eb4139959e430c151864d168904d68658ff7218504b689384ca81bf05a434f86a90ddd02761678fcf2595013e0278169114e04d4096804f0ad24b3434f90a301be16bc52d809d1292248c4af893712c2256c102860d01a211bc8839075242502760b4869f106a05a434f924d0b4216bc360813902d21a7c7e0809c827324a44ca894f131648bc49e412d84121aa43d980df2606013c09a869f2146082452d8569259a16bc34f90a3025a25ac491895f126e25844ad860d01a211bc90987b7245904b60b4869f249a15a496681690b5e168409c81db24e202762d085af02721b0434f8e4b0f7a17c409684f1013a237c96587650f3a12e465e409d893e135436082eb08de236448684b902b64b2c04e897308aa1d92096c6c1025a084c49f88df0c1a477496542138d82489c77288d9041f207c40c412d8d82241c489812d1219076e36082eb132a262c49e896f0be2134c30580d108de3b9440b880d10321eec3f4876708ae19249658421131a237425e9154827324a448f89051256249404e928c81bf013c0b4869f106a04d42d7869f2146264c48d809d009e4b344ce89690ad225e452d893313661aec7a283350d3e16841e9879f0ece4b2c7e088e4809f082409c833d01ae208c0ed81350b56450c14286a9214e080c06f804f0d3e428c35786a50d5a18c4109887512ca24bc4a988e125da083c7e186c104ee056c17f875d0e9e3f1c96d89a0842718c409a833d01ae1aa40278285214e208c7ed8f83041204e40ed85ab2286037c34f90a30d5e1a9435685a10d7e084c485885b1292235c4b082f1041e3f0c236860b203a4b6c4b142138c6204d42d7833d01ae1aa414290a710463f6c7c182090272076c34f90a305d6084c19c827725d241f435f833f21a9084e34f90a3041204e419e80d71046076c83e86310d7e04d42d786a9050a429c7ed8f830b56450c06f8abf0d4a16844948921120a2134469892b041e11b43058213203a24b4974810509ce12743ec83850f2a4372318c33d050a1aa4853820301be035c0278139026a16bc2d5869f2146082435786a50d5a21f44d58969126644d43dc86c702be450c19c8957041e3f0c2ef8681093e13943ec874f1f8e4b6c4d2420f957e142410781d883b70584173911903b50cf64118139026a16bc1048abf0d3e428c2d0882d067a21d44c78965128224bc4a984d50d821834160833b1342157496d9056867b20b44118139026a082419e869f214624dc306894912160bc42d7895f10b61afc55f85a10aba415c4ae88ab097e127c3ac8962867b20b434f90a314b6208c09c81350b5e082497485ad0b562afc34f90a30d5222142ae881506790ce615f88d50672076a19ec6bf067a11b48378630910b1afc34f90a301b2157419e846d10d6415c95a8630867b057c19e82bf21a920b634f90a314b6208c09a85af0b421aa44d58993123625a44998957128a44d404e86c702be081416082ff0ec21d943a3879d220e0f4c945899c9047) (ReplayFast.packedGroup 6 0x430e29f84cf09aa430457f840721860d6a860c143218210b466350c98b660f9c1f68393029e20d429050c1a182331a861c01106621dea616c147029e30b424e50c182860fc47f190c10d521a941f0915b08c9430606c83f11fc6050c23286a307c63da41f88fe3080e11940a183930632133c4388abc87c705241f1849c82871344267814313413f8e2318461029e1aa41f64fd389a2133c2698b390d5240aa0a1c143131b134426989968287050c4c6902a9347430417f498d87e21a74910414389a6050c26889968b3f1b347f1414382860fc4857859f09aa0d344c6459f82d213bc21f8382828742bc26881430dae268a0a1d0af21920fc420384d10b3e268c0a190c30b5e3da41f684cd0e6e0c7426884d310da265c22d83551fa61ac2861c4d5131b13444c649a392e6430c4d150c987e205042cf90b18dae1344858897309a2430e2008980a16313444d150af899e13444d050ab87ce0fa435290faa05f125424b86a52205293e08390aa89e71b3425d84f3149d403694083e68cb7195c32d85209f5b16bc7b44f4780962e74698d19906892ff62958bfc998f134c2678998994b2c642008b3c980f4ab42b6853f07d92ef635483e108d12ec62ca8bce957b14f430e852090371b2c2e647f38086460a3e7c0a500551ea636984ec8edb00ec3d087870649160626a84d100de1604189470f89aa134426984cf16720d34596440987121f3c25a44078a66141c23c876d080e10245e783bd07462dd45e2918d17922e743da87ab0e1e20145d0850700ee46345e48abd1762024a204c76d08f21dec26a84cf08121ea43928ba1240e2e32203c76d08f21dec5e78bcd077219a426a84cf0b8a1fcc203447387722f3a211c327084611ca3d0c4d509a242ba3b6c4790ef6206c3ba87250eda2d5c9038b508edb1db43d0852309aa133c01a8bfd180e0ed4204481b8a46329401a881b17fa40345de4ca596d22d5c020900c980f2eac6988bbd87660edc1d08bbc97fb0c9c8178b9c977b141c6028b8317d246345fd4abd82462e3455e8bbe976300b47d68b8c973b174426884d3084912d626884cf09691dee3bd8bcb06ea2d6a3bdc37106de2d9225ac669096911e665284790ef6331c5e847a588ea012c3df86e106891dee5ce877b17fa300c3d1c4d3099e11d485387ab0f7d1dee23c843f180d11e65b68ca509aa133c2048479177a32943d486fb037201923b4c07100ee3da21c4c4d509a215f41c44479973a2db40188ca509aa133c23c81a903762ec4024840900c21bec3d44479994a135426784790ef61e8c204447996da1da45e88ca509aa134c7a3876917a214cc65284d509a6133c85885bf080e1e943e18479202e15cc5d8853f1f762f8223cc4d3099e18a423c8c02a16342c42b8853f17c11da66018ca5173a134c267842b0ed142c626a84d3068a012c5b650af80da0e2a25bc111096d429e26884d3015e109a84bc38b0f9f1ddc3e74f4786fa3d1a652cca516d9415636b84eca02b18648154f578a660cc27a3cbe11c93012c1a24c07980e0ee46044d3189aa133c8a690550811331e1da8c08994b0dd46014c758d9e0c1a636c52f23952c9e017806094ab1b4c81f4a158d861392502c15f24d527fe17b861b0d61279604092048a9701642a549a582d213ba4c9c5590a9a14824abcf47034d05ee0bd82410456357a2a5c54b06b52396147830a906b188423346ffa21a0a8e1b68c6682f734f41168dca82d7143c283857281ef1b6485180f68273436c10b40f7861605ac27a86d9211e431461284d705e603dc29983310972004c00a81090f1e05ac84b40f78db216c40b584f50dfe03dc1858259211e431480882e3184a05ac26b82f3097204e40e481e502ae042405b844a8273150417981ed1eae028c80a81a504b61ac207bc5b102d643bc36c908f202243141718c25093e1bfc0bd82bf03d606fc41a8559097204e449a892701ee24b44948921216243f486140f793ae272c4e9864901ed04e615185f1130e26944c9895711ca42c487e8138854726244f289a712b2265432680f5054527964f28a15141e193407bc0f7054742c487e82a2906b404436c816b218a0b8c18584f5184a135c17984b9051e39242b9481d8a5a45da3fdcc7518da0d94635478fa4563dc239ec59b03fe0e7239dc5f1130d1cde2f285e10d611bfe18585b102d6135c36c82f3203a18fc29888350c0907fe04f81ec82f705ac27a817b0db216fc7d884130fae3c640ff8e2b199e07842df82fb0a5e1cf20ffc1e105f63bfc84087fb1a62012c0178e2b036a07f439d86f900b905ee0bd86d91f62104c20a830b0b6207842df82fb103a1e3c6ff8f572102166c67a8f411c2247f40ff87370dfd207636c817b1f6210540f085bf05f614a439e87fba4ba3294840833118360034663843f18491cf6019873c82f71b647d8841302d605ec27847d7a42e14fc90c80591ee11cf60da87d703f905ee85386d91f62105424f9011061616c40f085bf05c643148478a551eae06fc2cd8d1f13fe253468f9011057e0c2c17d817b051e127c40e8b2682f7127c15f90af09f21fec39e81fd035205ea4ffc5b106161b647d884151eae166c68f9011057e28144ff89e09eaf07ac0f680510376150480b8283034928161858d1f051e28124ffc2690b6218a480b8f7103d6053c051859b242e)) (q (ReplayFast.packedGroup 6 0x34c2347c3bd0d1e1b9c1c08c708dcf111437383bd07623c6c7a38dd08dcf1a3c22280af077a1b9c1c08c6e8d1f111405783bd0d1e3e4e6e892350dcd1a3e22285330662003478d83b11e8e2084746868f1d053d1e6e7868f1b993c6e05783b100963d1c75e8dcf1e3637527a3c04b1d1a3a7c78dc39f073a114c1b6847d079234c669884269a5f34bc6e94ebd815e0c5401b816d0482481c8c891b90e353a1612086e69abb3a3488d8ea29a5f375c88d8dce9a131bec02f4cb99d263a1488d8e8e994b08ac11e82411ab930b66168229047639a2616cd81044635aa5dec60b08de18d25a1c28b06091c462598b3b0e22439c0eb4b3b81e60b2c08b4b398daa3d1a59ad27b1f1d2cce48181f912d52c6e1d383ad1df1277680f8604939b273456989f113b92c1e0f1914695c31444284857289b7136c8704a4d85c6435a50ac0f3053913360b184cc9417113c88d844a880b17440579184854f0a9c10e412b88e21b0c202812a91bf1a4415043078db20c1a460c2e318e922fe164835287770eec1dc8d088c030ed430048bd82f639e41148d8c905b0edc1e18e188f2b3fcc1de83b51a090e961d287951e360ec469143a59e5a34b41d28f248f9f143c283856e8ef71454286856e8e07143c283856c83e305dc0f846d3a22a1c3413246a185f21b5c2d886b08d2f186c13146958a6614fc1be85728d1f0f5c1ce4601863e20e41db83b31a5d17662d4927e88e71c0c0634469880628521f2c04301250f8e8e6818086a709b4102860d0c961ad42f88353101a18ba1cbc16901cd0d4e3a1874f1d790d4638680a70a950546258815d2225050e30085fb0a4104be0a88143088a04ba0a8c35302a213542688b1106a23fc4239412f87e22694097435387e204bc0b484b909dd04be0a8814309aa134c2678b2b08d20f9450583970bb20d4c26a84d1099e2cb445f88bd0cb6134c5958695025e1a3c21685ed01b240ac30c8b332046126424f84bf01ce03ac59a816704d20f8c570447388e629345e74105820a430a2ecc4cf02a2135465c8afe872f13542678151072e435457f4397899e054426a8469117e22f42698b2b09a22cb42ec832d072d17661f88382899b0b8486b43e589aa133c0a884d1165a13041f24473877a0ed45ba43e587ca11a426a84cf02a222fc45e84d31656134459684731ef2010c7f2839706a6196a239c4d5099e054426892b116590f9626a84cf02a211cc58943e1a14219b20a8c1510d3a0f9485b83e087cb0f9466344698a62050a1f2c3e109720fc44d243e385a205521f0d0b502a2134426984cf07e20f8c59c83e109da2c121f0c3e108d20f8c0a884d1025e133c65286cb0db22d041f28ae888d3050c2f686970d1e18ba1f2c8190ece45c455743e3931a0fc40a884ed21610f860a883e109a2134c2678b390da62cea1f0c3e102a21a8434f869b0286134426684cf1ef62cfa1f0c15109a20fc436986d7168613b44608b0682ab19b485f92fa82a3050c1f88b1b1f2605542ee85d907c20544616846482a3050c2ee84cd1fa605421f0c14302aa17747c984cd07e205441f08fe282ab050c29883f11f2611a41f183e51636050c26684cf02aa10b42228fe3069a1dea1f1c31d06360c6480641558b6611e4864865b0a420e4c7b4815507c61ac2234cb1b215d0f967c98b1b09a2133c1f883e508d20d343e78b0488d30fc42688b1b099e0f947c981431fc6110c2398b1887cb3e4c1f883e5085a40ba1f2cf93163620b40a483e508d21a8c2168498905b0e4c7c98b1b0286133c1f888df105a176c438831b028614c4290482d87e23e4c5de834d07da10b44164bbd899a050c7c98bbd07e2237c1c9831b21de148429a90c0a1df005c286833121812ef62ee8499028e052c5de901ca1833e4c0a184cd085a12640a3814b177a40742988f9307e20fb41a688df07260c6c58d84cf0a421dee3bd88aea157196c290839309353f3e8b1803d23b13e4e58d8cc68573176c2ee8fa0820f041c32f82b89e8f0a3c1834b1b87e24882526c3b717050f8e351845b07c511a60aa814f099a0fc4358846906320d540a184cf10e214c432d446988d2123c1f3447388e62f341da8c0488e70ecc23948df8b6e0d541f648c188022c6a3e7cb1908023dd459e4151a03a17742ec815108c9101e0b490ee86a323045f483a1179d050e1a883f124420fc40a18351080e1a743e748c187460ed45e247cf8972449c09f84ee89db1a7c34e8fce88f3144428a83552191101e1a8814309a60fc425c859f09da3e4c36b897f09a6267c4cd88df0b2a12cc602435186a2112c1a890c107e20e0c18e8a4d2182050c20384d3099e0fc41a6834f118210cc2d98521072642647b44351949a43040a1840709a6133c1f8831708f21f3c1a68351118210d4219832d005616cc1ca80a11ed11f3e18b84d3099e10b4460843508660cb421f85b321560fb41ca87ce88f343041b0847909aa134c1be90f116ca2fdc7a38bd8a1e3134c26790c108f20df41b084d521e21eb45ce8b630f4a2f5a878c4d3099e43041b090dd8f8211d2526ca4d09aa133c45f88bd09a62cac8608143080e0cb41be8396a18704040154a4d8286133c26a84d322722caa1cbc42d149a44ec23186a30c42051c7b08521072e1272860c4d5099e430457f90c321ab43541b4837516b943565ec836b16c9) (ReplayFast.packedGroup 6 0x1b5c9314dd582be0b147934689814e1a2262fc23d1ba9098e141861b04c604fc7ec47db81e6057435f846d18be1f743ec87db10221d3c7f48fc7022a087c1168ee49c5f0a247a84cf39eb64422072c0d901c9339e6738cf295a70b444e64a8b939a2b4c5454dfb82ce1b641408fe09beb1b641744dd78b8a04d26e9d0151fb641826e6cd7f1bde090476a4dbf9b7e08f46164dbf9b7e35241138d369b7f089411f8dda9acf44247a681ee9ac70b145024d6183ea2432394c72912b9292e2388277244528ee51d88bf1495357e258815d204d0aae2c482ab03a5123e247844c835f05ec0d74d5da4da233a56ac52f15a934c61fb88f69a1334244984d2f9b4e35141158d669a13248c0fc88ea99731a6c2f54c778d7212c48b243a198de37f41d08e0e98df0ed41d18df488634424539843098d707e44c24c238a0e46da218c59b03d50cbe21880dd81ba0cba5dcc2e903bd2c1e04981de95b30b848184ad5808246a2564c69d08c9259e48089af03f225a24abd1090b3522f61698ac88f030374232477f8d9e47c23bcc3b700760c92187c30f007643d23a9c48709951cce265872f890e112a043c06d010d01ae28b806a8d2f400434b89188e5307cc48746e995b211b456a469783e6259a2c7c5b1009d10a693381de87b714bc8da434b8b5e4bda197c61908c9097e0ae84a509c904ce1fb813283c7189493941af917a37fa035c1cb1f4d007e1648205222e1d4c883400d801a0f0c6e58529001a0f0c635801f06c20cba00fc00d07860ec473683bd1cde01ac717834b1cd60f1473a81af0a82357c041825f003e006c04081a3085207b200fc01f03c50f662c3848b073d078e1e1800d1abe01ac71783b11cda0ef4737834b1cd6097c2a081a303c60c5212fc037035206ec6358dcb1cbe012c12f434b87ae152a00fc00d078601ac7178d5f006e011c635801f035206ec6e58e5f04bf08d40be401f803e00341e1806b1c5e016473583b11cda0f1473a85411abe068418a848704be39c218ac9e520ba0e6a00fc00d078601ac717805900aa0ec473683c51cea0ef473781af0a820c6c8b9801f03c60e6c1cf85070b0e05ac09d869683c70f0c00683b11cda0f1473a83bd1cde01ac71781af1abe45cc5dc84871ce2078c1eb8e6b04bf39cc1a48c6a83c7123424585410b3629cc20c841703da172c27589570d62097c0ab41af87b601ec25c841680d70f0c00683151cd601343bc806b1ca60ec473683c51cea162c040911b1ce20f2429c8dcb0356251438d86e10b1e0d2a035c3c3077a003473783b11cda1de41ec83c9062a39ac0268539062205bc6af803722e62ee41e28e7500d606bc2e58b070e661dfc374834b01562bac22884870f0106be03583c3077a003473783b11cda1de41ec83c9062a39ac0268539062205bc6af803722e62ee41e28e75160e078c399872f0efe1ba4394834b01562bac04c8451090e06a40d7843d0aea397c32087368f031cdc21e477987860ef40068e6f062a39ac20c800d07860ec4736859b1ca601ac026831102de357c01b83bd1cde45cc5dc83c51cea172458381e30e661cbc374872915d6026424381a9035e0e6467f8e5f200a05aa18ac16f001a0f0c6af8037077a39bc1e28e75076239b48c783d7242e394c023801b00d60e6c2438aeb1ce20c543748733160d01ee03d83db07351a3e28885090ad9163e2298e7289ff122c67f44299bf607621a0c58b03b100360068c23068234dc6b3836d036a00e47da8944868300341de83b1068210a41bd8d6088530ef40068d648683358c6b08d65030b47a41eb83310022004c8ce835a801b0ef40068013030a3d5c1c0837d1cf506161a08185087e374c6ea834918750d0627f8185087e0c440068013077a05b412092070e361c843d587fd0d1e02bc2e88ebd0b1e0d04214468f8ef23a3a2c7c5250ba2163c22b44ff830a10fc2228e9f1d360d2463d4185801a004c1de83c51d260614751853508860cc463b8e9d09fe3a620c2c3c518ee0f140258dd71d3a0db40c2400d877a0ec41e2868f0a1e00343c0843f08863a2c7498ea31d3a32e4740804b06da375c0c2c52503091e06347850f076231bc3c08e871a1239f465cc37b19723daa684c00d18de1e041e28e991d2e111474d852506da0cbc6e94781801a1e04684804b078a3a746ea84451d7a3a7a684c7811cfe1a3c1e283b10f0234244108d2e9a13141c2878dbf06f60cc4008835b07ae3a223c0c00d0d1e141c28783b1078a34c427f833100220d246df835b07ae3a2c2228e8c869300dc025836d069113fe01b836106f636fc025834988a6357427f83491a121e026dfce81088a3a0a698c00d015e1a3c01b83b10ba23a146978d309abb02bc01b804b08a610a468487b49a63373c6e6858b1b7e05c4035800e9a5f141c287837b0662373c65cc01118e70f5c1ad4c6f877a0f147498e8f088a02bc7c9400f862a012c229800f0f6a10a2006c3bd18e20f14347850718ee10fc2228c73001a3d92347c3c50d1e31bc63b843f18e531be3478c6f087e3a5c1e283b1077a32e4743839d07ae39f41b684451d3614941978d2e98df0f141d883bd0d1e32e47458e99073a110c6ae83d70a4a3a74740836d0096375c0c2c24103091a3e1de83b1078a02bc3478e8b1d260e7c1ce847d07920f5c63b8e811d3a1b9e025836d08a6))) (q (q (ReplayFast.packedGroup 6 0x127c19b820d104a20ac3a38767220e494446184c5110d083632486bb0cd905360a686b083ef186c13041938a5e14da0bfc23d0476369a0b6cb3910b502665698a8a80df44fc0378ee307623412037c3a900dd00a601c91fc80430c5c18d80211dc6084c01485131df215f4285856d0b7e05b40d48099194237e40b1c0330a5246fc0c04029862e00846fc816d0ace084c28e8029216a3ab4146863f050e216c77d8645043214b4739822b114607dc0b14173804e0064049416d862e0084650816d036a37e20b6c88d01330c5c18d80211dc60c6476d82130a16144c04c816d249e0ec468281730ae639c40bf8319062e02640108ca1036a37ca0bfc0270032224419a888f1cf6024c73a84cd10b505ce18c8317013206a4010831b1dc6493c1d88d051636332418e8ef3004e0064049810b02463b146c480af1be614a411d8b5282db0c6418b809924b2084c28585130ae23e1c20f8419255239ec7a4416383520c6418b802119423b6c02581bb1be638fc019853907c5008601080998426217a04bcded036a324a037c3c31a3100860108319062e37cc316806f09ce025c1b38c5903261c9c38d8c6c812f01bc2738317063237cc04c8097037a3ac40b18888813301bc18c8e4306363c0c18b8df30a5e18b4109850b0a2615b42df924f0afa0ea48df8c6c812f0c5c18c8df300de2f6c18e8f1109ce18b492c82130a3a00a428585130c7e190478b85d1013208ac11e8e7f1d9a086410d8287055215c42e489fe80df18b418b83190426142c289831b00de06ec2b885bf249e025c1b3818d1e05025e18d818d196901be18b83191be614bc316802104260c6c04b8367036a3c0c75881631112225c0bf8183032a3e1c39088950e9a01ba0b1c2351b21025e18b83191be60c6c65a8c85012e08d46184097862e0c6492783a9113501be44486290ace09f40fb88a280430c6418b80210a260c741218df3012e32ac03781a5034e06ec73d8163190a09ac138889d12660cd480a889e80df0c6418b851d048600a410c8df3012e1fec18d8cb50a5e18b4109850b0a260914037822b02da333204bc31d06320d9c788851d048600a410c8e7f0bae0c6c7818035062e3dfc109850b0a2606d404b8245013208ac78b816d8c7e15b42df818d249d0266297831906363c0c109817f03063e1c39086290c7e1ff404c4097836a14bc18e831906ce3c4428e82430052086473f80b302e60c6c781803500420c3428981a5034e06ec73d81631d6209ac1388933113a05fc0c188a30e3640542d18097217a227a04cc5f51e2d01be18e8cc50166175c18d8cb5063232ac0b68519061a139c62c8183009a1c6c36f87270e7e01bc0368099041a318c60b81e1052a46ba122c3190dea0d9c73f8eb1048a390a37ac31706321fec642824518b105fe2df8f150afa0ea40bf4665889619fc2234645862e226428e8029043239cc1148d888c5b00d40208c488c130a1410c45938a4e4892109c5930352084c0b1906309cf36dc0d592c68427084c2c984e703f221e2273c3f1082a10442b2887d0fc621d443386bf09ce09ec3048d3e89cf1afc26787e310c6009c18b80190636058c42d884505e216a42668093107a44fc0ae84e70fba1f6440887e90cca18b432288830bda0b8c82445938fda0d8418c831710c61bd42c9871d1db6328402591a11bf11c7618c831b075232d47fd8f028deb0d8418c831719963c5477c804b006a018437a871d1c4614bc0c04851851603aa426cfa3064d1fb6420856910f11f8e303860b253e21aa1fdc6a30d36190a0c9c53903250f36351868286a71284941433b86320c6c72f416390b6058c19d42e5994a30b216cc25b0349058e0b1887520220afc07b88790db639ec433908f05c620f444184b910c620a443741638042144c18c831d02c620f40ae82d910f20b941a9888311820b8c13490d702823dc40dd81a522820a0c435912910f90d4e17290c510aa1c4c42642e59cf64bfa16cc2d9031621f216cc6c3093e058c41e815d1cf6219c1fe84e50fc2168c26a8319063a431442a82ed05b21fb4306860b10a2450443542d986360c74322864b0c9a220c43786cf05c64afc24e41639cf6219c26a849f0a3a00a40b1885105de0f3443e86bf0c1a0b9443c85a307fa0fec3ec87e90c8a0d4c42a82d924a50fee35f84e108da10721a9c31b063a191432691fb10dd0b9636c82e51eb241b41a98882879b1b54847416382c60f347ec887c879b213418c831d228221ac305846d0d7e1f8c4208e7b10ce09e46fd887907fa1824270433b90b60fec6fd88511d36062c43e860d07f603dc43a86bf1cf6219c26a851d00520c6418d82e51d2e20f443784a5219a0afc90882db109a2154102833b1d020f347454e9b87f61b648358883031621f4862835288ff38a41148ea286a70afc428885506a621321fdc3fb1cf60c5c18c8c2525c91076736886a87f73e1c43c8e7b10ce217c1fd831906360c74738886b066a3a6c41e841d220a3c2c7808f0710ea11fc258886f2416220a20ecc2508393a6e285851302c645142b84e9987523c7263bc2cb18ed3a5e18d831d24153a3e17181de9d131b3c16d92bf20413a1e0138019098a024a73ec6d71f8128de3668a369cf716ec18c831b014e0fba73ac84103e62112738c619253d39b618c831d23d9397e2d783e69ca7) (ReplayFast.packedGroup 6 0x1d34964877a8e9b062c177412b84da04aa125ce931c2e08a46cf417390ca092c43b817310c20fd41f9887125222172125c1730f3221820fbc42d08c505ce3a68797118e1c7404a817902ea21c442c81f305ba0b9c41f885311022124325824b109e078c0fb886910f617c40b9424b8e3a0afc04a826b040a092c3e548c785c21c72461c83f03e621623cbc8c30e9909f63cb827c9187230c55f86d724ae1c72461c71d05c20bba45dc86b01cd22e602b8f328abf157c2a9852088d312b423448b584b6189a459cdf1045a3722458c0a5005522b6201912a84e309c497d4129898204a228ac3b5057511de299804306fa0cc2063c03308ee1212000c0010012031a286c5150a1a15ca454cccb1df20dc479648a59bf2312401a8e23031a382a2ecca67151a2a4453e85d91525228e35b8595223d228625c84f1027e449a44fc03100c5150e2a18ee6913b10dc2ef80be913709dc962917080330064885406b803201aa0a1c0190285226600c90aa8cb7006432d4479803211e244bc0191579041600c810481f7006407d489580322bc2449c0191689224600c8ff6911f006463245b3803216ca446c019256d222e00c92a4911300647c4488780324582441c019220121f600c902c90f3006482b487580323e9a437c019200d193e00c864e90db00647af486b80323d72433c0191ec100ae00c802a8a43006429044ed881e13b43a0424f8ec21d743a3874f049d07fe2cd8315117207fa431cfb319e917962f284890879217e00c8f7b0b12050a42dc66909f119160f381d88ba700f40a6c5d30c89052e0a5814c8f1f14243c7420d85a2083213ec4a704f9026617d809890ab0afc6df460187e218023b6c6bd17791a861d5876c840f194c89640cd819a081a06fc16901bd0cee235833a854f02e4153439180720e4226bc6d91f61040626b86a080cf0404033418586f60612097c12f172521160978bc6908704bc5b04841825e2fc241ec12f177520ee0978bb4906f04bc5d2482b825e2dea412c12f17e520160978bec900304bc5fa47ed825e2f523f4c12f17dd1f8e00c81e1012a419204ec6bb01391f6e0ae905a8f1f1444568445988de11623acc31f0eb1037e06f928e8e9309dc7db425189a6094238bc2c113e11a360528e588ccf1b04346450ba0ba3fd2177c66701290a6e35c871685331b5c91041f782f205d414381f6849304bc5e0424781fe1304845412981fe058409441f181b210ea04ac095108607c43c787e90835025642180950fb61fa443b409584921f8c421817902ea05dc8b4900303d220fc35485a10d3e1a9443b80950292053c6da82bd21461b0c42c815f10a6213c2678299048e0bbc44088490a1609ac50284a305350bbe0af82ef05ce212441d826b040a03cc5028749094a21a414dd12710d9091e177817902ea05dc7328e57048e38da14cc177057e075a124c78f10e1091e14c829b048e092480d47e982ea05dc80147e3908605d40bb900303521dec0c5887703f221623edc78f108607c443883fd10c91e661fb886483e3029c2dd81f08f1f210c8b4874d0d3e41cc55f817723591d3697c8abe841b12ac106471d82ee075a127c8df049d023635f808c8deb16ec53946df920223e423688fc8beb00647e145d7a4b217d42eb836f06ca32a2363c2cf140d1a5e00c86590cba264a322c22b103918b6316836d06ea3c2a316ccbf06d232b22fac5d719360da464f45d786da0dd41b98ed88a730b2c54b451382ba056c4b2450b909e2164424888110a645b443444e18d2e391222bc95d18d623d21e5c52b064d0d4e8528149106d0cee2d492d0866b1afc270431d8caa0b7c824431b9e52347c77483b11a150c661fa8352862f059c5264213858e12943ed417382be09dc1e5416d8f56201422b41539a6a35541158d58804f0b3c13b87ca804309ec93640198042006418b831d088d006673685d702a622b4459886b06360c6400c88b11142062c42d8173024617d426484c1209a2294466816d118e17b410983350a160d941148de6803300642eb8e6d02a622cc435846b0316216c289802707e20cec4544513913209d42b3888a804f127c42d86c702be13943f28767113228148b88799099222d200cce6d02a621ac00c846b10bd00662eb8e6d02a622cc46485130bae054c464841f0bae39b40a988b3052222c4450886b0636009c00c88bb0802191404985f5031614e442d45138a26224a0a9c1530c5a21e2289c18b0a2518b6316856b0316144c420464586320c7475784531d6918b62eb8e6d0c5a21aa0a9c31b004e006404981230232047c86b815310b518b643a846d10f9054e837917301d6054c0a785690f1e39d20b9c173063517d608f8e2e8baf3a1c18d453984d6229229bc3731915144e0fc885a883b0a4407543e383be076416b81d286371074431831706320c74289853706360ec41f18d028a270c6418e85390a260eac69584531a210f8e2298cfc86370c5c18c831b063a0f8a29bc3c3075214da29cc31706320c7477a84531db914de18c831b063a34342298d168a3b0e1c8484519949e132a0b6c8cb119a2284167816c8a270c6418d831d1e46114c782421384d6084a285c319063a35d42298d7a87c73b842298ed6866b0c5c18c831d1d86114c75f430d88a60f3a13ec3871001091630d8642822b056c07a81148427)) (q (ReplayFast.packedGroup 6 0x1ad40aa466585be3f6c3324e0d84ee09b455a4c879f2a165a61ec36d1d512c3639b8464857b073415e4af985be074a57bcddd036a31f2565c0b902ad2ae656e85f115bd190e368864293c7278c55c8a95058e2b1a55ccc3d059a2a224f1c9ed187a278a53bca9915ee2b2c57c88bf157129c61d88e0c93471aec4d14a6f990e35f46f682291ccd29b653c8a6f14ee29b445f8a7095431ad42f8862e95032a8458648bd8cb617aa29cc53915011c5e38b88bc9c9b145c2c48dc90d6136464338464996f21e46c84c198e3a224c31f9048982732dc60983a9183132de1e183ab196d391e03e81d28bcb179422744898912112a722c8950d61136e26d86b09c87224c5034e418be211c48e980269c7f497c10a46858d961a1271bc5b1103d380e15482169bf301fc1cd4d898ab6148262dc3a31939312e6c48c5b0356312a6f0c2a91515322e64281b51bc12b3613a827b12652ac68dd8f9894971a8c5664a319462322c1ba836b1d9928c66478ecf06da3b2a455cab1115528b60d09173149522ae45588788f331e640f14a1f86be039a18cca2b144a28b45198a1f063228c26f8c2f502ad324e019915686bf015c06c835e816f02dc2254a2f945e380470a836d188d322e645836919251bbe3778e409bcf1d646514c439c7a0ea47234a2f9c060dd41b48c4294470e74442433b945e288c50f8a33067628b22f2c5e50895372629e86269b8f2d540d783732219329e0b38ca69b7f15047e84db9829e09640f74db7a21a2d541b98375035e420491a4db58c3e099a6cbd0991ee136462c685209b1306d40d88db88cbb10cc26546598cba19642af4d7b94c23f726b4d059229d21b62a08ad110d9356e35e863496931afc35a8b48864314ac29783211c5529f6298867514f9337e15e865919bd35562988a670c0934fe03b83ee9a6b319c0d7910d1ff62c2e63381af06ce44324f8ca670e6e112a41ac53f1069188617a86b113e21882566c58d112d22a64548acd19460dbc6604acd86e60dd47774abb8cb20af232fc65f24712a865668abb16162a82697c14506b919f633b867c9a57187c3584d1f80a2069268ccde31b8e08b469c4d178d9227fa448c5b103c2025417c86d111221ac2688ca4b034934360ae88fc9a17096c35846218cb2148226dc4db0c421482682c4b113a1340e73b82291b152d566978b5525363892585c8bf1615337e32e85208873196c21c4cd98832175a33ec67d0d61335e97a8d96999b335c66f83a919b1188e2a1835a8c3f188c30f852099973fb491945878b0e1ac2664cfbd23d933167f6892e996b1ac415e8a4d0c4d316662c8cb519160d8c6444cb586d60dc475f4cad96862a32655c8950d0932a62cd8884994b1c74650c6cb111e1a0a16cc54905b1291e364868290db069407d886d02ad290e523846d1485326e08f811902ad31b60dd905098d7417420d4c65940a2a321edc24107b5318e0b08f6698c33a9c1208d6c97772eec7684c599d96323c1b38ec0986322444374c2d847237c21f0c0f50c920f8260bc64f0d012fd622184628fcf1f9c8b144958cb612525f9c69d0d5217325f8c59d116e11bc3094bef922e07cc4b241c18a5a00f40e04bed9f52216a4c9c5290a5a36b2043c039010d231e46389328287050c4c942738c1a09ca5edce151e5e08ac7484bd5911217325e3c5751783062c2704bbd9ee223540f7490d921a256c0f988f287f30fe44974bbb848235e25dac2411da52e96526821885670acc0e94b9385ea1a5c3584473806e11cc8fe487188a602bc2e8919b10e1231e463847108de2aaa5bdc28f0daa190a5b0c2f30db229825aacd2f048208a474f4b538b5e4b525a2c371036a145258ecc9306ce3b3258dc0db017d09ce0c482731edd22ce17b80d702ad0b9617288b31a752bc61528fda95a714bc9304ad180aa01440ab4abd817a17a48f74aaf8a5641ea105c22d04152a9603e8156953b192c1658150952f09043764a91873a0e6c2c384989173079c9774145828a22e22a1c1450a85217e0a2885e8273051409c4a8b828a318253ec1451c991cde0a2873694cf051480e49ff828a27fa530c14521e529360a290da816f051405b482f828a20ba525c1452075281e0a2900490df05144374a01828a3dea4f8c1451f891ac60a286b082af05140ab49bd83e625824c9c8910c85237e0a288b906b5058e2e2816290bb44f442e48cd95c21812465c2d11409232628885090ae1231e550846d153915be284856e8e6b1cd4438489b806640947fc889a85770f0c15d48c386e62b5244dc033009206b403140cf8376033a440c53f06bd058e0da816290f715042b84877894626f2438c4531f7518c6296822b0c6121a6011843c90cb057c236860b113521864c484a31301217642c8a070946280242cc4a509622c72247c6f9113d122e245848e90a721e42e6484f858a3f32424cf09048235a204ec2770be2165404e483f895a28123ccc70d22291e5e1be8a6103311dee298863f16a914367de8a4e85df2a9455384a7155d05ce424877b0f3214341778173082216bc2e6877b05de1b643cb47998ef6062c3cbc8c301291dee177856705de15a443d82ef215a1c7415f885910ba1dec4388a4b07fe21823bdc173080e0bba3a6c2411ab50bbe3a6877b0f2e1d3443d871d05de09fc42782e305ae220445f88528f2f) (ReplayFast.packedGroup 6 0x2961f5870d01493c1e0b4907696672ccc4d84c39a13207b2549ca8718722a4a782c1e5033d0f9e1f38292957721d40f48149157530c68848c309e07095c15486b09d9335cc1208ec8949329246fb4f0185ea0852082c105093939fe0e48c54986330c437a46ab8d3a1aaa739c7fb1ce60d9c73f4ed39162464a53fc60d14fd39660dd887a9c13396448148b1a0ba22c2051ce090146029c1ac48b19162152c28292469d8b05cc45d4ebd89ee48743794eb1912e4392590cb2109522d02286c50d042d3a4e0d881ab188d39ee8d38e7a9cd7069c91a405b80b600aa6e5d05d09c1255e4ab91a69acb372c11d82231ac931563f181e8816f02dc62a4d15812222ea665d09903d131ae6f686ed1d8930c62cd9008969723cc4bb81f912b52a3682e89e50d112a0e01a803f1839065e0bb819703ce30c24e7c08f012200aa4e6c08f0122058445d49b795062a3416189ce8d5f31ac270461f858226da1f3c61f161102961f483e7014a1aba458d05d0a9621d468a81e8834f3a4c66588b08347069c14381a2916b0dcc1b68e6a8563095412b82b10296055a164c2d305911c5e2a488b48a7308946a140998a72273404c8716903f1c340cf881f00a20fba29cc0990a722732164c2c9136d22c64c783f724651ae65a486b90d862d2a050c0a11161399e83784890995277e54789e9058e2b1246ec2c113bd0ff61fe88dc96132c2414946ab8d561192033c0670429398e74683ab19f5389611d823d1b19381e20088fe98bf37dc71e81ad193d313e6f28e6304563b22158c15705623af261dc01d23e5136e34e86a30d52136a113cc4f044e30ea1a3cdbd068e381a5ddcbbb1c4a089c62f4e259d3e088c7124bbb9da6399c1158dec8d571a8c35486ab09b502e605c821890732eec49345998b3220e25ddceb1126116665dd8e1b047e350a192c3250b3126d651289b50586289a24ec65b09391d5635f87549dfb00748be4efb8c9e1a0a77cc6cb1955016e435805a9c1b2b747068a8e954b01e45524cab82e632aa766c8951f550d8e1b18c2a8153007405480b48c2f185c7664ee7855e3b9a77bc6d102e62e4c5454ecb8b063f5a69fc0711a7d357647888fd1aba240a725ce4b2566235a641c3ff11f90ece64183b3076a3ce26efd2a311e50c967ca8324886b10d47d04877896221da301c5fd0c06148222ec44b08ba3b2a3c0c8f1140a23f210ec21d23121e02586cff1196d20d641a8521112e2c32640c5b11bbd31fe77b8092987b320461e8c7e963b2c747624ef780ee07442c64d079a0e25720dcc1b30372311a77ac65f0995321e2938c87064d17e688a85f8885f10bc2254bed8a522fb40c04ef3a5ce23f2774d18703013b9e2c486609dc73b741f7485f82ee217a770c3ef082d3b7629f8d2e9db70fb405290949da329842904ecf8a664142766c61906b93b2e225844f08b604b2761c0150661150e35885430c4d098630f826080bf00d402f4ec18b0a16245004ddd8e1a0e0a2fcd24508cd17ce2fc84fb0be515267c18f5b08c2118c2a4924499030dcc1b28c8098c331846ee4ebd816a086a06ec2191f7a0372758c403125d39562d983e69b8b08a4731415382a6371411482411ca93a8e74e8da504523882732d1551d45372e73282291af12eee11e921490732eec6f546019fb60b921ddc8390c020eea683c96507ea257a1ddc3bb1dfa0ef46834acb936226b41fe899494933bc41158e6e8d8f1b1c54789d105a22aa242ac855047a088c73c48559bfe089c6e542e590aa0b92363c6c715be0b4c4f446c7859a1b1a416d1e71059120607a8480824b051c0924a3b823e3eba3e4c21b0f922a2a05ac0b5159528d651a8a3b149137167c88dc49b0b2a8c5418135139d335e0068d02999b333466b83b107863612708c1d91d0e077a6e7cd411c2208b46e74eaf8f720ba22bbc44b089e282c24385769be34bc42ef80b9817202d46f882169d53132c5ac4ea78b060e7a751cfa105d13a6e505844b0a2e0e4c21e482d9bee20b4675472f8e5e113a74bc2d7234d161e3e48a668b07160c2c34e9393063fb44c24e9192620fdc4944e8b91fa100c47f4cc5998a24c2688c9ff1a213a1e0e382e89d0323ac49881f5120939ee1f483e7226205040a791189cef19742254e318f72086a67bccf7001a38c273ad139099539c60a083ee9a570bdc6954cf399e644c20e2c1c5089506760e5819c9cdb279408391a69cbf476c105456f8a2215ba2f2c5e5140d395e72b89009cb326c40fa891c9caf26bc0fa891a9c0716cc1f64de790fa07ba6efc19b110506760ce85209ae3113c22584b90879204e6e58d3d044a3792375c8130dd6462a092c13f02492e4e3688b929ad30db48d9417d836a05f242cc4af10b1228e25388a2803345a400c406b8a0e01aa23cc50508f11e3e28b878e90eb05cc43a45e78bce380a5a4c6bd1691195e020902480cf195c033417d806605f2394c72911e91e5611d823d1ae10ede3ca8ef91a5a0edc7964cb782e632da374c6e915b9320e77c8eeb07723bda62ac44b089e130421e4acd9f5e0762529ccbf036a385a24dc49d087e126a520cd690ae528ae5158a4104ee2b345294a41948209e456e4a2b94562b345474c4383b21ee40e946ef9886315437781b11bcd310e65987b70362310a637cc83036a377a62acc6f074606d40d58c5482ab))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31451242638de221ec73c85231ac907f651381fd04c616fc2ba47f185ca35ac63d87f11cd2376c0da8a290376398417e8cac8fe3376c63d81b522c61c8c37c87731b0239e41be87f11d0536066ed852f1acb2b3c74f406188a6012c8d08ebd00c1031616180c49abf0dac8d04d5d890e27926a2c69d0db22c22568cad11f712cd632582cb1abd0996132870d1669155638e86c90aaa158477d4a1394263da2173d20305ce347e38e89cc879b1a741e64d0b8cf219cc5338ed09a0b40f48374cfda2664122433ce2510cd338e2948ee88de314cc43d434b9c7636bc1158e2c85630d2c37840b9856202e261dc5090a0a30ec8f74cc99f7a455488e4cb9a2121f5a651c9b71eea2cda16cc1bb05b113c665782b306da0dcc76b83b119f913be27784f10dae1062650c4171cfa106264ecf79217131ce14186d28e030b7484e408b80761c040454c5b83b210a40e682e88cdf1aec3374c579dde3b7c1d68eec98a70efc74c4c4f9e563cb2450c53f06fe31ca351c4b9085a228427886a324dd311635882570271310611691c6982727c46b840bf829202fa52cd02302d2051452c4c0f86aa205252cc41302d241dc1ac4a3da21216ec6854a21947a2964510928314b92e9634e8cb894330b840ef48679d9237921a5c34b143102de2278c9b10ce02da561ca4d1dce1ac2371c72f13c90c46188804b0dc5178622d85470bc2189a4f3c69f0d4a1a0a4dbce9318ad237632a86cd0d051ab64db89e7059a2372249c6ad1bed0ace6098ba482970fbc03fc07f0926052a03ec07d029616241594ab3835e48d41da884990923a9471582291b590c861908ffc955347447c0449389260e7a553c0a31519279e56189e6844f0d9c6c74223844e088c11e8c7a948f45f42eb48bd9b8a3792440ca47117a2202523caa91a0a2a9a50fccc3188e08ac638405f80be00d48d249db988a313221ec3830a7e10f2246c48d1bf117d62fa8a468bcb18fc2f2489b9bde3b1c64b889b1c71272629691a09103276c2578ab28d570f141d78f248aef1ee48e18c4286770cec51445399b6636ec1d88ce2873735946e885391bd50d2e26f86ab0de1099e30689c8817f053c05f80a0825b073c0eb40fb873615942b480fb0d96112c0b985cd1f62153c2ad85ab1bba43e444083e681f703ec4408293222a18948099047252204b422740fb91020a4c06b844b0736287c34f80fb04ce426483790a505d1099e1cd888117e6035c1c1906f0e1a0ba413387b9054a0d2a07dc1730736112c4408293143e1a7c2ad8bf32522113c2bb90c703363f6c58481df03ae067421980fb099515de1cd855b0a9e44cc5f980d70896077c1c1870d04ce426483790f90aee31fa50fc55b0a9e2fcc2e68fb10b5643e46ee8b0891031b641cd8f750a9e12260b3843d943e0e0a083cfbf04ae041a1cdc44f0896220424486cb040e13242b2839b239215a42e4837f052645cc4f8911508790e6e2258489063a3f6c36582070cc6220420884150b7e0d840b985650ad2156c2e4837f111e0a4c8b989f1222a1ac412d8d2b087a01ac2bc802307363d046078b1b035e1ca4643884906351226440844f082a05cc2b285690a9e156c2e485cb052645cc4f880d70a42399c83786b10e66122412b81cb039e0ba4172865c910305cc44082e3194122062b284cd0db20bcc0b98281188115de0088013002a22042bb8fac8947258c4b284a312d531062e4855b0a9e1054227844b13e21ccc2658521091210b46164b0d8b3642223b4cc5b194510be6d88c410356314a1a5c55b0a9e44cc22591c91f5e0d2c217842d069a2c321a5c44f11020d2c7ba87691d361b5c2444c0f80de1ca2244c54f0ab639dc2658489196d2e966518c9d0762303a548d1151991215642a8c4e93df33ac694824119b521a6434839e86bf3c045d2412d86be41bc09644979522125a4f6d05f1a3e07aa4f5c9ef13da11b44f54c6f9dea0ba2595c4cf09a6135459541b9837231ba58dcb1b126534e606b906e9423260c236897e940712c4257898890c318fc83c485d91c2236c25688e690b31b7c6ae482790b221745018a1b094e28423c9c9bd1225128625089a10f26260a250c4a110c11e4e25389ac878f0f1c3378793104d2c6e497846d12550fae1f58926917b12b425989d88cbb23ac49181f3120910de265865d117903ee048808f01f600ac21b8b1a894312b425089a6996b22041c1434f869e380a590c6f90012018a40ac8971029216642c8b2098eb05cc6f34b3f8d362cfa3bfc0511e091ae626f86b8886b130421a42db85b61dfa035c17300d5318617a8cb490db05d4436400f8ba2003a525c6a9149530b62c28e4c94fb19ec53e43e189560f8260dc2771c812cfe3528de0947f155c29043fd91c60ff4470445f88be055a3cac28b18e90496092906e84671f8c118c87d03d908be3ca822f046230b469d4231846608c46a4479598c21e546f1823f1a71286650c84a9167d0b261648a3f058e270a509c37f07dd1aae25784a1142508d66c888670d5508be11a822f046e36025dac1c709c102d605a821482ff2ed40bf929d1a892c8695c8b20976b35f45da8dec981b131c30982a3a21a0a8c5aa4c0b981a302c1208c1a88ff11fc6d545198a320ba24e0d09907dd26fe1728d08937726fc4e0846d1375207e7ad8689103d0fae46984af125d) (ReplayFast.packedGroup 6 0x24d449586b508de18d4406916f144a29ec1398a6484a324cc13490ad0db20bcc2f6907f1aaa2b8431b85a10b5e4a445958a7f126a1ad4317880d22de24820fec60f0c5d052e26690cd05ae32f40c5807f0db237ec0fe83f10b920a9412881d9037e052c153425183fa0fc486682d7197a062c03f8ca704d242b436c8dfb01ee104c490893511d624a448f890509aa24cc306864b05da1ad40c485a90d3209443cd892b124e437c351892c854f361454042a583fa329c1c080fa8497166c0ec41fd899a433416b8cbd00fe42b436c8dfb02e617347d88bf31eea44cc2d685ab1c6e07f4948855b10f2092c0ec83e325fa3a5c0118215086e220424d8c4b0631092e0fe86d90b9a16ac7ba8fb1219a0b5c0b381d907c6446400d80d9196907f66fd90ad0db2173471b8f751f62433416b807f02ce076488c80d90532328c19d407f997a062c17986d9049617246aa90ad00fe0e04299857316c21a540b58ae1219a37ec2f3818b02ce41dc5aa86ff05ae198492081fc80ff062c17986d9049617248668dfb02ce01fc09c85e724ca0a94530907718c101fe12585c900fe0dfc856818b02d62b846fd8f5b197214fc36c90cd02ce0bcc83b8edd22fa150c313807d055a198407f8acc80ff062c17986d9049617246aa8b0b03160bcc36c824b0b9235548568dfb194e059c2df80fb15c205ac03f897b0be225e203fc1af0642031430e8229007e38ac193818d0ed6373c370807f20ee372203fc6b100fe122c5688cff07920d1a125c6d90b9a0a9c2d68f7509120bf436c85cd02e60a9c2ad88790bbe17749108dfb215a38dc8998f75088a408c24c824b211e209a125cc4b1de6092a17ec2a70ab61b649108dfb215a173471b8bf3031643340b383150d2a439417e82d7213238fa17ec6d90b9a05cc43c8889211e2d5436f8433087e0bf218ac2a701f6329a153cdfb215a1b642e68e370b5a3dd40c590cd02ce0bcc570857320fe14cc18a85d70332237c06f82a706de377c5248a1f06e62f6a1b7c9b7085e0dbc2734315a15a062c36c85cd1bf638dc7ba90cd0922066406f8ca3062912466fd90ad0316433418a8dfb215a1b642e68e3717e6062c14c84e721ca07f218ac2d7146a28a20a5c361082e37ec17990ad0316329c0b381d902d6052c4ab91091c8e074c03c8f671dc5052e1b0816b15c2105c12c8541206e2b443bf881f1eb62a9418a84910e2e052a3d3c563147d151e23284630a8e0d6a362c033007a30ba35dc7a70d8a1aec59247a795b61adc56f477983be2be40ec461d986a35243d387790c3a36323d3cda70ef236341b98c348ef31e9c3bc837d1b260e046d18c351a92012c4c98d5e8f4f30d40da8d488ef330d46a487a70ef2368c6d38375132608423bccd490f4e14cc1988011186a1de420f83971b4e03ac12c80d91aa645f44c980491b260db48d047f189b222623d3cc350a661de40d481ad10f6354a3bccc350ef233840178dad0b7e1e9c6c687f11ab235240da82bb018e2d141b38d991b46463c6c947f18786149c55847a7986a35244c98da70f4e364c025836d03051e9e6d6877919c230d46a480c71b32369c1be81851b460ef41ba896c8ef3352461a8173036a1de46c680430fe2366403b87f30f4e420423b85650ad22fcc6d38ae3226e1b7a3f8c7791b1a30d40da89930066060438f87f51b5a16fc7cf83a32102368a3d3c779216636323bccc350ef20dcc6d34779986a18760da8ad48a1b0e040f641b7836e4682033c375234101567de850d149e019a028d1731f5e014402a8c9a820b004c03b81048873187421c46d59f5e42522bdcac1116e11b42ce452f82e6273228ac28f09c113e60b9808f1a29136e0b081732096345409244619cd6342222fc16102e627343f5440d814644c2205c45f0d6102e652680b886d71a7412b835e86a739440d68e2a848b1b541418244856f43ac15b435193be0d444f082c113a10d4616182cd15090bf64138c4a84c7136c23041fd92f225c4236897483f70be465c80a30e6e15220f6c1bb0de1060e0da91a082a314b40198237036e060a062cc7b1bb603147198ea50a521152062cddb018a33ec63d81b502a21c8c4a28ea482a3031467d8c7b1bb606d437c81511d06012c593836d1d3d05463d3870503da39e40628cfb18f6376c0da837d0a960f240fd8e951d4a003424291810b8a058c205871f081a15ec1ba87390fea080427c82d102a107ee0f68e79018a33ec63d8ddb030a3a340638ea483db031467d8c7b1bb606d429791e50e461be4382877303da07ec74a81fd1d06016445041fd80960d9c59341fb86e21de20f6ccfb1bb63a347318086818b31ec0fe80c51d06012c6ed81b51d4a14a48d040c583fa376c0da80c506fe0df474a8e790a2a3a92062c059018a15041ae81ed037607ea0fec0c506c2098c74181fd037607b638683510a8a07540f641fd84c63a0c02c854106c20d7406281fb9f1e075476940c58a82376c7348d6b05ca1fc41b08c7b036a458c38f873904c63a0c02c835d018a06ec7308f8f05fa464c0f081fa818b1fc41b08c7b04c63a0c02c82e51ad6376c0da91630e3e1ce4734870d1eb60d442a280c503c2429404881fd05f626d2131c36706d639e48408e94818b376c0da91630e3e1ce4391877320320d8401e8e69212a3ee40f081fd04c616c464083530156)) (q (ReplayFast.packedGroup 6 0x4bac49340fd81d203ac314829281c703a431480eb05261a743658adf01b6260c074862901fa11c4374896d21ee038c87f8ad7151e341c8378ab9222227a207ec6cb15be42d406d898301d234e44f49285151d00864c186cb0d3609fc13d89890042236c07e894d109e127c250843501fe3204048908a83f712c44654177a2e609fc2d880e90c5205cc2ad854f02ee01ac0758521149a0f9a0bbc27f1f6210442d8838106fe153c2ad83610b7e07ec137826102ee3aec6428ead006a0bd42bc857d0e7a3aca0bbc17701d109be2d88173222a17e44f681cb112d098606d8a1101d107ee8b9827f0b62153c2ad8fb101d218a40b981fb14ce14840e589ed04b620bc25341fb84fe3ec41c084110912036e13f86d701b605ae20a8fb081b7101c13f80e90c5223d406d816b0fae03dc3de896d058a09fc074862901b603dc149416b8a6641646cb40db82d6036c1cb416ba2e609fc0b980e90c5203dc0fd82950dae16c4515816b0fae23d44b68a8b04de0b14299905904c10b1661e8c8a84df45cc13f85b10dae07ec14a8a8b01d218a43eb8db9148214c4299911522e609fc36b85b1182507ee13f85b1129a42940a7839682ef18a451540e991ea184c4c384ef08ae15342ac86d104fe16c40b9895d01d227b449d81bf0396071c1378891129a196c1628981213e1d3c3ae87cb24a2260c7e088da81d309fc2778457130e15940bb86d11f6203a420b41778ab205cc2a686d10b6227fc32d856520ba442454681fb02ed184e4c484ef130e09fc0b984570b6215642a688931122345c0e589ec89df062c4c342a5954e105a13fc2a500fe261448782a503ea23d427782d705c62534493898901d60a3413f8987117e24ea277c1f511ea2d0c152d19f0cc2257439485690cde236c0ad8613130605a451b840709de262424f892704ee17c415246138cde236c394856904a219844ae81730c26013c2388691131218d43038749124d1a46394856904a21984307c60f12b919be394856904a225743308e7d05ce260c30789888cc3184c4c34635a2e61b2c7224613a33e159c394460f9836249a29bd1730aa205cc365882f033912ae8b9855102e61dec2ef864f0d9621e41568c44890717fc2274477838e475a239d221034d0e9e32e807f1d010e8e6b0897685fb01fc14941b785fa3c7c1d38f3083072c740c1836d06ca32220c1c5371d7d058e2d791311db5019e2398d7300ce42046bc8d7f030635dc1d1857d1a76058c6134183830611cc6b980671afe34ec29490b308ee1fcc1b08d75184e012c0db8d6d04b241ba0c1cd4b08e635cc0338d7f1a7614a4613804903060d84859406799aa309c69d8d7f090a1c8c3828d7f090635e469d8fa5000e14a425580671af912ae0da8d3a890734ec0da84731ae60e0438f87f50e361ddc6bf8d3b0a52120c6ba81851f1a35da241c7230df234ec01c8d691af911ce6138d3b036a230c6be41178a6614fc1be857080c300cc03040f58956192407a815b0eca1d7c38a875b100e045408b908d090619bc81980af08e50ade16f88dc856b071c15a8149056d16f604c82bf0b7917d61c088d48b7b14ec0eb812d038e16f22a1c5b12419147e971841e89bb004400d88ba879314b412083c8870b14a41c240a181420fa2253c5cb0b92355224dc2bd0bbe1dec978809b0cf219cc358888d1af5126633f877a852f19ac14b449187ae3f52245c46d09c50b561d88f9e852f0a5c16a4489882e03ec20d40b78e123e1203dc11f00ee121c8c6807b0a2e02da16ac2d5188110e60578aa886e32dac22990dd0f590d8e7908f35076234a2113c36306e2089a1b1c363185d10de2ff85f488671b146a18031188d0bde17b8625105d067677c855d1a1606721e4c03d038245e4590872286df10a4049436b806606d40c043478dc21eac1a28387084900060008c92864b324c00487e6863346547c043158e4600f412084dc85fb0ed462942f38a3e0bca17cc2fb04a109ce3668272857b1aa41b540f981a603e2081c103057908c63538b3e833f069428881750a0a08c40cf419785f2065a17ac527064908ce0b9823285e7144421c419d8e3a3bea0bbc17703390bb625c8d1c84e7194c789425192b609cc128897484e709cc51b897a855b157417a82df063a32ac0968d0a84e7256c309890d04e6159c4bc42a78dae0a6a152c2d10d8249440aa87610d2247fa139c61304a225d436b827312e60a6e25c903e84e724942f882cf04ee184c128897512da1b5c32484a702aa056c7e088d884a32494486861304e6163c4bc8277053625ec16785f110ca0cdc4b88973085a094450283f117e640aa128c42d12f2137c492849f22aa252c45f825112710a6e13b861310360b9c1f888d9225625b2139c90d0ace184a128c95b12f225d449282770be2219419b897121ee25ca03fc07f0297059c83b407f9bf6433436c90ad194e062c03f8cbd05ae1334128814b03aa0a9c04182bf04d20bcc139929115c205ac6e4892b09a60a942d086b124821982139c93504e616842e683f1125624cc497912902ba234a139c93314fe0a6c2698272854f16c46df89ec85372a1c4ea8aab05da192c079829a84e724cc35a82a7144a29ec5448a6508da09ca153c9330d6a29fc8b7880d163618d2152cdfb00fe062c4998a7f219a0b5c65e8ca704d242b494880f7124a) (ReplayFast.packedGroup 6 0x134c5b3804b06da0d123a9c02f018e134c33483c509fa1f543e887250fee481c8e08b9f13ca1d4c13983ca8f1b2e8c5f38b9109fa2234903424b8872031c1258be3173a1ed43928b91240e2e8a125c4b7030a1e3412591ed198d092e0c2824b10c344ec34e86a2849709cc01780830496134c209897f133e16544cd478d89a2134c4cb818523d91dbe1eb91ec8ea710b458b45cf885a2caa25bc0c7174200bc21c8bc5004212dc5e483c5179a020c6ae81d8896f134418c8b8c887300bc1d880208797134426984cf162a10b458c438b89aa134c72d435787620f0c5e2402f805e3002036c06d09aa13441d79097096d00be5b4802f17be022e26a84d3099e0db43d2402f81162f3c0c28be916d201b40458bcf018e1354268802f07161e343d887d1173a2fec1ab8b9a805f00bc06384d1075e30145d58b9b087e090421c8bfa86af12dc21f8c048117022c063852b007630042e78be907962f7c1ab8b6917f60dcc5fe43cb818e134c267836508560f2a1abc4d509a214fc1eb8b6906ae0dcc350c42d15f9022e0458381179e00ec1bf8bdf06c2031c1e5876b0dc22432045c381011513f61e284b481170d8426a84d306fe022c5e58b5b1786012c1a2877d0f86134c267847481170dfc063852506c21344267803b11be0f0c43086a10ee21f440458bd311ea12d42078bdd090e2c62045c361007621843b787f50ed61b8406385250d420f0c46f84d509a60d141a18801000e13f45af808b1f2e3cf4085866316ce23d42078752923f2ea421f8ba6921b20045b448f589aa13442698b0f085a2c4246fc361018e00ec5fe8bfb10c21dac37088df06fe2f5a46fc80116c523765e588db86da2d6a465cb4f068912de26884cf075e12da2e7c3ab0f421e1c2e74897912e44ea446c7250fa9031e0638c0891130ea401048818f62429a063c0c71759218629391ea90031354269804b06ce0d12063c0c717a22db40da88c318050e261d48388818f200406390811709031e5b684d509a6031c5f0804b10c21c6c370834506da300a430c48516d9031e5b68801030a031c5f540e990c219ec074487b8cd218c2437d09907d921b669c829290470b8440f47e382e61f8c0e4882290bf420c1cb4851a35a0762427cbf116a920d6262882f8a5e42e2411c86b02ad207e838906e901b01bc01047c98b1e17323dec0bb00411e6e1e180208eff08a47e7475b99ea044471447499a321d2430e874d845203123a4c22b0e990a8607982a0833b45cc0ce449ba2e6126a253d173094d01ee8b9807a881745cc2054743a2e6342a131d17304c51cf68b98a588e7745cc62240b9a2e602e239bd17314791ca68b98ac2816b45cc05a4717a2e63c0a2f2d1730bc91c268b98ef68dd345cc41a46c7a2e63b2a362d17319351aee8b98edc8d6345cc42f46a7a2e63b0234cd1731d4d160e8b985828b0f45cc2c34691a2e63442345d1731c8519f68b98c2c8cdf45cc33e4661a2e629f2311d17313e1184e8b98d2e8c1f45cc6aa45b5a2e621b2279d1730c4513be8b98c62894345cc46f4145a2e6051209cd173027111ce8b98a8a88af45cc39b4435a2e6299a1f3d17314c104ee8b9813a87c345cc41743d1a2e6281a1a8d17310dd0bd68b98a00858345cc3584157a2e6055a14ed1730d96194c5304295a24e10b4411427fa2e605cc7d5882f0c0505de36885651eea3f9c2b3900f0da223c489981b911e20a2451689b681fb12c40ae90cb1fd62cea054d1730f92008c05440e9a2e635ec33a8860804305dc074829501fa2ad401082e715be2b7413f826f158a22fc54740db8026036a14ac17701d6249c1608989053a0a543b0881101fa09a44c3893b058b183455042c185ce008214ec27f00420b04167898921d2253214ac02101d609a43e58295210a260a14ac02101fa09fc0bb89871312249c49d88bf129a09be16e8261838e075a010c8db0042198c130892680430a5449380fd131203ac46d802112760a444c388bf04de253214ac29501d603f414e80e90d961b1c010827f0ad215740dd85cb200632e40e38a7705d2077c7bc8c58853b0084075827f0b6217342b481bb1b7244241cb8416852b159c010426f84fe098433180eb038e008413785310ef606ec55d426f81d2098439d827f0cc6071c82e8295058a1a7c35d82d303c20764041826f07c20a7423982f4853b09fc130873b20ba0a7420d42f59cba1bac79042c58b6a1bd47ea8c5a853b03a434f90450cc61aec169826f07c20a6c4c0429584fe09ae84c90a484c309fc4c481db129a262413080fd12750986074824302ee09bc130826b1c1909be0ad895c84c303a410282c701e609fc0f0826112ba261c306906925f6459c09881370eca1d740c386930c9a1e743a7910913020a744be81bf0dd60f4480181eb07e2069c61884f284c3081407487450e861d443ae82a10d160bfc4ae417781d60a4401040fd9e860082074c8510041038e196804481b7008c73f402181b6008422b827f11824314074894d1312249c45f8fc91275036e010845701d209fc14090c5197a24ec4938989117e2532010c07f004205dc06d827f01c6105c7d840e381d200840bb896d01b6260c075826901c6183c4c440e384fe41740e3896d130643b417383f106a2410c4ae402191ea1b2c06d80e91306038c13d898901fa008450890f71302))) (q (q (ReplayFast.packedGroup 6 0x2f6351869d021d02ce036802f07860f046024087805e01b43cd882480db01b41a0800b010e14d403680b306c2110c2228f570026005c05e8119073e45540ec839d0b5e0e7c4ab854103be40e43018435127e37d205ec63d0c7217ec2c186990a4245542a080bc823302cc1b080871eae004c0058535088a110c036856d0e0615041cf9155017b255c0ec406d810e00bc0368be900162e442228be702220f145af80030e0a1c8c2428ba280db002c036844502322e62036c00b09aa1114221806d17f2429c3d7878b071a3012043c087017904661d78020821f1a6c14a4087979e043c5d0808702322d6a093c5310b960bd41f385728233211426a84cf036a23dc20988fc810f00bc0878087108a002c29885510b92172c21a903903b1043e059810f108a0d8420c410f908a02cc1b0802f0016135420f84b908822e344c68bc9214e1ebc3c5838d0ede2f12043cbc506ae2e8426a838d0f221c1c04340b381662f3c01780b302da04640b2810f024e0614208823f0496134426784c109922d042ca8b3c8497134426784c1163108fe059816502da06141a68119024e00bc0878bcd1efa118c5e783c507950616093802f023202cc0b68165021e13542678b13099e13542688b2d179e0f142608bcc824f00bc08c80b302da059408784d509a213b420a9085179e049c5978b110b2a2cc2087cb8d09aa13440c284ed082a043c4fe8b11022212e45e6410f89aa13440878a09141a2f3c1e28595179a12ec507410f80161354088810f179a2efc4c8867f176226520c2c4d509a2133c0c28b2d179610b43d18bc8830b0084208800b099e061450b8bcf078a16545e68a1b0cfe2efc5d0823b13b10616208800b099e04440878bcd177e26a433f8bb1135905960b6811909a6133c4cc84d509a6103c4c54127897a03fc0b2812682db02cc5c6802f02da08fc5e68111030a27ca11fc23f0493134425c8972847f133c4ba416d89a2133c0b6883509822c120b6c0b3179a00bc268816d02ca049c07f8af5030b0f145e7416d89a2133c9588b048167046400584d509a2134c2678535016605b424f8185049208fc5828aff160622bc15c80ff113216cc09383551ce108fe24f8f7d00160dec11f424981663df426a84d109a6059409380ff04920dec207907322be2ca2124c00b09a2134c580844315923f020c2c0b3093e3df400584d109a606141248165024e3fbc07f840f17ea2c02124c0b3030a127c7be800b047f2fd4663416d801611140058b99088605b2059c02f070202ca08fc7a317ad0326064808b0efa22045fb40b3801614d426884d3088a0cc42218015002e047c11f8b5117322e545cb80b31716177c04d821922aa3e0c58040b389aa134405991d50dce1ebc5c7878b030a2e441d787a0847f04440b6cbff0f462fe208fc00b088a14d426a84d109a6133c4fa89fb13ee27e44308355030a125208cc8450fd204bc00580c78f46110c40240bd979a00bc5e783c5004100be5b8802f16fe1dc43e184d3099e031c23a402f96fe00bc5c080bd16ea00fc0638323077e2e0a063c0bd096a2dd205ec00b09aa11142218b8116fa429c3d7878b017a2de42f18b82817b2dfc0b6882a805f2d340178b7509a6133c5bf837308ea1f0c3b88acf0a4e2e0a017c445001700bc08c8b8300160924063811f16fa10fc5bf8b81017a2de40b6c18516ee022c5a6411f805e04645b880c709a20c645b941198492420400540c989aa134c724400b8016113a05ec3ad0811023e1df802080f72d9c1df8b688017092c5d0807b04920e447d780c704962f2c5c68bcf09aa134426984cf0482481c38d87230eee40643e28b5b1f0a11d4005836d178622845e2857d062501ee12580c7179e14941c884d102462e345df866b047e01ec5e4816d1f0101ee12580c70722048c5df8b8d179e08fc08580c917660a5c5db8091011e1c7408c811f049201ec05e8bc50056160402881450f122ebc5e186e50715032611f866b09aa13445d0803d1f36140c38d87230e422f243bb90190ffa35740648f73178a002c900424b87220924063824b16ca00d45cb84b709fa2ff45578bf70ed6121c3708ff110020f5c5ec44fd86c20d9c27e8bd88c6300d401f8b5089430d841b9836516ba0f5c29f848d094113f61eb88a1091a105c27581448497031c1258b691112031c29584fd04962d741c8824916be0f5c3978ff089fb135426984cf06ca11d43df87c30dc21dc446544b798022e5c5f2803f08710e46017839116e9092e26984cf049512d61b98b4c88730e243c39254872300bc5bf802f018e134c2678b4d0497253c1b9842a8493031c124824b100909261248391087e21121c8c0c7106e04bc54b884306e61fa2124c0c7104a21041248845077e12d43e8877115a620da124c02f105614cc7bc836109aa134c267837d0fd2210c3d287ec805f00bc06388250872210441b824b100a13f43ea87d10fa61c943fb88090722470443d824910762bc441e4439805e031c41287e90a4a10e4422803b07860ca43b887c309a6133c23a8373108510e6125843f1009092e0978821106d00be017879b049612dc01780c7087e10e45c38b990cd213f43ea87d10fa61c943fb880907224704318806717122bc45c54439818e00bc21c84b7049610fc3c684210ea6247c903871b0dc22ffc0c28bdd09aa) (ReplayFast.packedGroup 6 0xc4c8be83df081605641a08a6f058e204c1b989da858f0b1c681837318f10d06499923d125d0ca67d785690aba3de407581bb042e159c2c78551035205cc2df81d520060d0403f82510bae37cc65782490b9614a48a5871f0fea0ca433185970af2188c29043298ad215747bc80eb0376400c12885d70b9647242b3858f0aa205cc1748621057a0ca213eca6915462a6c13e8a9e8683159c2c78569242e45f4203834108ba1264253880b18dd0d062b4917d0ace163c2ae81730c6a206c4508a4a867b101c22e43298ad215747bc81a91be609243bf83238ff622d47394249a55609241b9836d1b050ac60ef81d917e6202c743824a842f03ac0dd8d9700fe15a410b90b303be3d5c00981d9055600442ae85670b1e15440b9825105620c8c2218af11d9a0ca464e82e9039e148440a845722fa172c316432983523a746d2877f1c410c8e2b482172166077c0ec8f57005a004c008855d0aa206a422484ab06463ce41a082c71c410c8e2248551035205cc19186030b160ca47508e270efe36a2194c2c714e233c2191c55d0ace15a42a88173094e308c316917d181e0d6a158c569042e42cc0ef8f5700260764155802d0ace0cf422483230562129c6118e6520aa1c0441342b18ad2157422482510ace15440b982e70c06162c24a8a37056211c44d084a911c10c8e2a881a902e60c8c1a08603058e162c19443418ace129c6118e65073e0e9219ec569042e42cc0ef81d90aba159c2c7855102e6110c7668173193a408c17481cf0a42115c26c86d7104d0ca679c86ab1a590c8e71183c519dd085e227821701d606ec2b3855d13ba159c2c7855d0ad215440d481730d9622541738ef90c0617f43e48faf18fe0754727806b005a32dc12888a1062732bc1638df2842f159c10b81d8859b00841df83b51c2d0b1e0b985bf0cc6180c2bc8ce2857300cc19e424b84960762048c09100890a5e1af871708e50a5615f8923216a488a130c85d140647e44d6424ba072162c62185ea836f06dc62b424998520d94615423f8786064a10bc5510a620eec05d858f0b9610d481c41fd8a560ca20c8c01106fa3d5a0c2c93313b211b44ea4179836a06c4699416d84c213820b2c1c7098d05164da814513720b1c51c4145859a187a097c6cd219d047e761821a8233199408c85df05be085c33a867b07ce3d0c7ef41198bbe0b7c29a867b0cea05e443c873b01d5043e6628b2304ee2872064c17310f102560f0809510f9031e30c83508173223c3424005800a07f2059c00522dd023e00287ee811719ec33a82c0810f279c1e6853680f70a1410a406d8a8e0d6201dc0b905c900be36284ca801714c421a8520800b002c002803b005e1fa40368bff180200841d48be51142463c4288fae80db008401d83bf1801001601d800517b1002e01d800b179614d401d8005005e2f643f4808f179500ee00580eb0c7e022c29f85310076021c036803f09a6133c41b8b5706fe0dcc2b980b308ea06a402391a30f8d00ee075808b007614fc005853110860dfc043806d007e00bc31f857303522da40c98ad5087201ec5af88a11476128201dc06d06e600ea059c08b010e01b401f88371756228421c8ba2811700145ae8005010e01b401f84d3099e0dcc23a87c30ee20c9c2938bde80db021c002802f001601b45e185351ef20d84221811e80db01b45d0853f001614c40598845010e133c075863f011615cc39e892f095608a45db40b380da0dfc422406d810e00bc0058535011e01b41b080c6810f0014017800b010e04bc5c68b8f0a6a023e1bd8f78810f021c0058441025e023c0598b9b081e021c5cc83bf11e902ce0478b9b000a2e3c38780870b9e00145c7812f09a6133c1eb834d17220ea458a408f96a20dcc047808709aa13443508005171e04bc1eb8b911736164c3c38388811f00145c7812f09aa134c57d83d717222bcc1d48b9a810f2e543188b5106e6021a045c5310a7e473a01dc4d3099e00ea043c4d3099e11d426884d30f7e1f0c3d58771084a13ec193403b8856195a002c0051802022c5b44005807600145e5808b16b50016293808f010e00140058631064e1dac370880116c611045b34087807623741b3836516c901b600585351ef200ba01dc00b000a110c0874005805e002c210803b000a14d47bc8b9706c203245b24005807600145e5403b800a134c267803b0f5a1f0403688db08e901b601790810116210a01dc005214e00bc5c69081025d001626a84d109a600ec1b2806d084e1094002814480db135426987ad0f621b943b88343068a13dc5a7402f80da021c0b280b3005e00ee5cb90a70f5a1b944008b64805f02cc0438165005e01b401d84d509a2134c1b28119084e10940a2c00909f621341a2411980da021c0b28365005e00ec26a84d30f5a1ec4372877103220d0a059c08702ca002c0598441021f2fdc0458b62810f021c08c80b3021e13ac27483d7091a13fc0a2837f09e505965ec806d171e0594043810f005e05b42078bdf0f460f0c47a8bd682db043c12480b282cb046404380b3021e13ac250806c821f42bc010808700da00bc26783ab0786043c0b6841102ca25d2087c0870016134c267817302da266420f834d021e0e4c298889682db1354267898e82cb2fa41eb8bdf06ca300208cc021021f01b401783ab07862fa2059c0b30041)) (q (ReplayFast.packedGroup 6 0xbcc2e583e70662005411880290a660bcc29e90170235005e00b863f01160e042998331002642040ef81d9018e0f442e4851f11aa396420c9153051a44247578c0c818f0aac07b8e592249005e32083810a660cc400b80130022420449e917d07a2077c0ec82ab0b1236e4374408b870214cc19880170022022c29f893d22fa031c179408b870214cc84082730c7e0bcc29d853d0116077a139c3810a660cc40098017066a0ca41798273146e0e04299833100260bcc287839f2102105c344877884e70a74139841e86531b241e88329040e19441cf43358702483c28f43298d16107c4188e7108310136026836d0e6a227a036c3df00d90c961728924855349dc487422f85820aa4239403b807608ba191c0a3235d08f611d823d0c390c4e64188f285e715cc014856c858f010c1b742b3a26239ea152d1b31e1d0a0e7d587bd0ca6279207bc5b102e61b442a68559201e00bc07b8143056627fc2c481d881ef153401485b107a20b1c07b828313da162415242c782e616c431d8b930d16403c0178bb90b620f44807856522a60a942c4905d19410a962a6855902e616c41e8865b1b72403c2b286d10dd20a92159c5590a9a00a42d889ed0d620fec0e58890801345e43918009091d0ac61de8020855b0ed4010429581b610c2093c029024d09f62ca802082f3288c010410d82f2043460e4263a1661ee2124cfff034d08d66548020842f05cc40a853f1d61073e5f788fc82fb41fc29886cb10a500d616b88ed1cae382445f88ee805f00a401786d102e615342ac90810b92159407583d10c7618fc34b865b0d8e00d420b8d3f151a0fbc869814f087617942278851239100d684080eb0c7e0c840b9854d0ab217241e8865b0d2e1a2c31d8565005e18a41f884df22a6104c8e485e50e12113c228843b0bf2127c6dc817d039e24948868035035d073e6f9803d049105f60e78217153209f40be421796aa108c0d741cf9be6092419185d318ba1dfa0bec9d3138a275c94189ca82df2c2c32e411b80fe2c22017c37f0a9a00bc8a98413138d00be2a681730a3e105c1ef8559210203ac31f868b07a2113c225865b1e8a00ba084c583092102de05b8c1506d2304205bc37506da343a02bc17310f216bc90b80570f2d02d69698198805300a4010405d84a2017423584711339021e6b78eb910423ad2014c0eb037615a408d8cb9010e077c15f81d9021202d41348217093e159c2c7855d0aa205cc014858b13ca166c6ae80811d2e463c3bc865b080e0ac42228045076e08d402e847107fe11ac5028ae680bb266423789aa8053046c19980870212085c24f85670ad215440e78263063e3d5c222801106b6101c01483a516aa0fc449983770f0a1f7c19a892e8053046c2a8856904c63d5c008835b080e085c22281cf0212159c014910d126611c449740298ad2046c1318f57002245f4228855106b6101c10b843f088a073c04381df057e042405a80eb1e8206ec134849f03520dd4014853902de01240be805d19da339443180af016e45ea02ec5bf00ba1bcc37b87390402281449788e110e603048dc417d99a2351c1d88d4080533d040be899303021c6c39187ab0e0a00a466e917b19a500a622a8d51005235320bec77f018a33dc120804902f9098e0e7811b010e076407585670b1e15742a88173101a22146668ce70566172c13184570a42162416082850bc1098e0848373010e06a457582630fce1dfc66b42638efe33e20e7c0eb037615a408d8cb9010e077c10b81a90932073c6668ce705660c6c19082410649073e2b48f570022004c00a917d0aee4a4c718411b810e076408480eb037615a418981e1039e1ee44ab811b1eae004c00a81d30a2e38c20e7c08703be042410b8567039e19fc25384450bad073e131808703b203ac0dd82170ace163c2b48173039e1b2c40d82ad12ae130c4e0841684c7021c0ec8109042e357421f811a839f0c4c0f0808703be076408485670aba15a42a881cf207227942cd8e9705e62e9420387c9058e0fc45aa8295125d073e04381df016a085c0e786d90dae14620e7c31303c2021c0ef81d90ad203ac084811b1eae004c15582bf016a09a410b85670b1e15740b987c905820fc43038329039e0b5c1318d2b0a32101c1a08b550bb224cc918834382b6234a1a0c6ff126611bc4954329810e077c05a807f05d10c4e04381d9021203ac0dd85670b1e15742b4817321323dc4194858b0b36020475887791886101c1f684a7058e0c4a194c0eb037642647b88285010e042410b85670ad2046c7ab843f088a004c8f6857706261bfc499846f14d50c4e5aa8904833b0d7c5aa410981d606ec2b490ad033902d607585670b1e15a42668109042e131405a411b89e2203205ac08703b203ac0dd81df05ba255c10b85670b1e15a42a8811b02420a1494490990c2602d41f78417110a0e9422282c78dfe231a084c2511b7241ba043c217010e048c68f4087865210a4049802d23923ebc2b4855d1ef201fc07581bb042e15a40438109033b365c128410983ae159c2c7855d0ad215440b981090b96129c311844b0a42073c2c480990582060c22d917c82132fcc3e48a470dae42dc26540878852075c07581bb04d2085c2b3858f0ad215440d481730d96225431a881b055a021c0ce873b0c0e0fc44ab806b098612fc12884170212) (ReplayFast.packedGroup 6 0x5bc57081990d5216bc2d680c906aa14cc67e80eb0bae038418e82e302f10666037881a82df01bc36585cd02de01bc1b090b306c2156406485af0bae18dc0cc40c78d9614c41108675018d08860b9889305e905e67ed8b0882df01bc1b086cb0b9a2fcc7d88f7502de3d5c009839082df16ac1b085d702f2006c7a6406f83c600a42e482e700de03ac0b78faf212a01740ea8c3882df03ac1b081e302de049c33a805c82df03ac0f1805d063a0d8403780eb2102078c17385c90d9600a40ea82e303d60bf45a38faf239245f4239816e80df03ac1b08221002e0764141806f06c2088418e8e8f03c6017401482fd002e1724337862504b607641b089570052008418d8ce7199a090442f88c680df07641b08221063a078c02e802905fa005c2e482830cde096c010895700dd08860f181270cea087e02e80ea83c717240b9868b01d5074e10c865e83971c5c7de41a196921ae44d5419b8a660df41a0418589923412096c1a70131002629480090671043616b8b38820b3fac082410785c62ce2082c15b094a478205cc6150bd5029e65481d8814b193c3678fca813306dc010409380521c34082405d81264a4402e409380520bf4049809900520bf406b8396812700a417e81df04ae00a4570829d0852075c049883505321b5c2e482c123920abc10d409384ae002c016809303a6172c2e481070e510266005802915c241fc0ef82e5005200b432e86d90612436409f81411f5e290484a850503c6075c049836706ba0e4c7704093801600a402e8ae120fe075c0ef802d053a46bc1e0807f06f6073c1ff802080bb136c03f805d17e6077c016800b00520b1c6ee80fb0ef62c2202ec1df0016129c84080fa805b002c2d88db9005a017404980f7053a077c0eb9081038e113c225918d082e029c34486c508ba0c8a049c05d005a10441c0848880bb16c46dc906f03be0b1c02e802d01f5017602e910901ee077c01481050d2a10340528bf3053a00b42d88db908ca4634227405d9b2e1f5c07b90170a66175c7d890c70052465c192802d801614c407b8029119a05cc00585b101ee153c30785cb0db21acc1b0877b056a14c42f68db904d200a40ef81d703960ddc6a281a12526066c837902301ce026444e815900ce220c02189dd093e0084016839b117a0ed48a48ad51bdd00b6010809903be020c4998c6b125e0f8c0c28aad0e222542005c1730d9601742a78ca503ae00b42d881cb001500b601682e703be00a436a402d80ba32942a786cb005a05cc03585b1001500b60ef82e72392075c214817300ba02e4652855b183200a4016881b17e64bbc24d8e89161100b60b9805d111e1b2c2e482c10c0e153c652800b025a15e420883f105ce077c2148093005a472405c82c70042127c2f6855b06c230643318269005216fc24d84bf043e10bc0868c8722920e9c11d82251bb1087e4808a210d7e18bc40b87e109ca056486b907c80bb30640148ae1043e017420b421f82e605f467e405d85ce077c16381d718320a74365821f0a620c7434386e3235e112c3449109068a0b9403f805c843f0a7406390170caa44248d7414582e618ec5c9409787f6008202ec6cb005201747d8865c80bb00a425f843f0992130c220849f02e616fc1f885c901d609a407d868b1266087c02e83cd012e05144f186ad20fa1afc89484e503ae11c454987dd13ca22948728783036a0de204bc097144e28145194097812e24bc2388c64843f195410f405d9fb6110421f805d098619dc075821f8d961724014817309121a2c1498737074d017626181730d960b9491a821f16aa19dc07d84890a3e19bc014868b0526189439b805c843f1d2410f82370441101684c8a1287f70fec1738405120612b447e4405906a0fee46783fb0966240a1fdc40507f623f2202c49f20810fee25788ce824b058427c82e7106a2bbc1238ae901d609a4092816105ba2b1c54a840515da38bc1fd8ab6880b20d409282dd158e2a5445f8d39156d0fee00f907715c90fbe376842e87c711b4772905309150f860b984dc879723c40c4890a81ff03fc14643c18b320e9a1dbc2e109b5023e403808e8657145c6e4858285ef411c17b88150c060cac07d41638cc20d62082c02902c50096012810487671c7421b425d8a0a0972045c5ff01150ae602082b8876317242fa43af8b0e1482018c0310809041600d8104875b14c43a1434f86c2291a12ec511069d08e61af825d045d088611082391a6d087e30e80c5043e1d220b5c6d702d50eae25692f2873f14b42948f348727075473641278b92049a1c8c3e10ef10e362c2858907a10e2e71885171885065e0e581968713186c2b0835086f7071c12843778a9e36221b7c7f116b102860b980a086d30ecc6274297852e48d21b3c69f14e90d9635a880f0cd90d66347907e817f39541f485dd0bbe02fa1abc7c308f50d5629882f28343068426b8292868b016406741518a5a08dc315917502a1046608c877a868314fc179433590063d2a194c41b196900fe0208a82807b00fc01e921a817b12e405e429d8a1e141c179428d81b24342139c195040f47dc35490a903dd046e0da9228818f0f9c1794017802e03aa045c6c9040d005e0638381002e14cc840808b05e6143c288853d0a7e405c89286050662004c62183e321ca213c26340c7a102077c2998381002e)))) (q (q (q (ReplayFast.packedGroup 6 0x29413e8b32827f04bc0778c9f0a7e02d40a385231bee0dac38d873f0a623bc465c80eb1eb604fc6c341478ae203dc17940efa16a3aac0dd8e3d193e004407784551bed02d685a8eab002202d40148147050a0a2c148868f098e29241048218828f37dc755801101de02d464f81bb1c7a0d8439840b59d563bac097870d1c7a37dc64f801101de1cc41b08c5f0a7e2f1c03f82992266073c23889010ab20f4409d80b4825f37dc76c8eef0a52327c01981b500960dac39186f9025d04fe1218253041639ba097c5d700c504b60da83610421043e1be81170322185c32140bb87860c3a028ce8f09c22afc008863b03b2072405d82950dea1504028835081770a247478d0903b20724010863b0d9200440ef82df04d202ec9108cf3034e043c61081392469043e16f82bf093e19bc45c89b70f0102ee0ef8abf002e02ec337888b0a8503a601a83a6817f03ac008c63f012614c408792af009e043c0088173110d004631f80930a62043c957828b01d202fc636844521320044096910903d211dc0b09209087904b631f80930a62043c02792ae802318fc0498531021e4abc63680112212013a008c63f012602fc096844520fe18dc07483290022006c26d8b06825b18fc0498531021e4abc05f9099088a308c3bd828b035214ec34f80e906c231b40b98741106a0a6c1cc83af0b7a07a423b889b00ce00840f3820e821f03a405f863f021e41fc61181e50c1e18dc2228397097213a484c80d5196a284c7eb8166821f03a405f849f0a6218fc0498c6d02e609a42f6867f0cf20eb433984350a1e1f3c09782c108820a1414586070c4e42648f6907718ea0d340ac81a7158204642ce40e9817e024c0b9863f0a620a741ac92ad075902fe31f8093017e058c1ac8185146e14c414e82170d1e487c63685ed213231d4074841f180d03a65f8810e817f14c431f809318da05cc81180bf0bba15bc2fe844706fa0e041969099036e269406d804f03c902fe31f80bf05ce41fa05fd0230a6218fc3028a37027e02fc04980e903ae0b1c09640e98a6218fc302813f017e024c636817301d2075433d8675050a1e9c43a814706560a347f841478c7e013c2c6413f817e024c0b9863f0a62088414287a701c6181451b81d903be074433d886b025a0df45fa867c817f05cc29880bf027a05040a382210aae1fc409f85b31426059e4f281d8827f051c05f80e30a6218fc0498c6d027e1a340b38161027a05cc2fe889d18b600aa0a3c0bf02c205042988147044a1774223837d070205f2112c1730b66460c5094147817e050409f813d02e614c400a832d028e0974843836e828f02fc2988173065a00540b3816902c204f40ac863f012631b488482690bda0fc41bf814706de4394303802115823d3c2ce84af0231051e05f853102ce18fc0498c6d2212155c27040bf8a6218fc0498c6d221205cc05f801501c60cb484c907720460dbc45985570a76101497880e90726075a05fc22501ce05cc2988147029e034c06c886b00ee284c2db836f06fa0e0405f42258a6218fc0498c6d221205cc110855701ce41dc81180d306de0df41c0804f10dd088604980e903bd0796049863f20f2183c14586dc821f043c2708ac10b3a0a1483e90930ea905f63f983e882331afc317905309c9024e31f809302320172049c07f005218fc40f863f005214c403f829301ae29040f2817d094e41fc31b8173184636d42ed85dd252209a41748103204640a40e38ddd0126111424b882710b2294c68381f3055105f631f81730bfa05f4112807f005218fc14980d720de42640f2867f0a6229042a78173111e09fc12d82f7057e4a4413483f11ee2073c0108a05244612bc110422580fe00a431f829301ae41bc84c81e50cfe14c4520854f02e6223c13f825b05ee4a447b881cf0042197446b84af1d46312c521420f917a083a110c9eb137607cc468420f991237941c28e3483cf0ea456a8de883cb18fc02e41b790d6227402d410f821e33145918a1d07fa18cc528820e833300f469e41978a62346a0bcc021118a12cc7a74175834e3f540db416f9eaa3302089c0f3022503262a082f300a30b9c28380eb0376014484a801b1f5e1de2028c05101d606ec61d825905c614cc284850702ea02942af855b0526096c0b7866f208205e40ec81e5019204b62cd812c82f3075481a905d073a04b620d812c82df16ec1cb841b08c102960bc80a501d606ec028816f20ba096c36585b11f6219bc820841682f303ac052825b00a214cc0ea81e70cde0a0c07581bb02df0a242ba40a580a203ac0dd82e30a660a4c31d80a503ce19bc24140a581d606ec7dc82e7159901661718d0880a302c4052805903be0b9c0b78687079a14242a080512392438c0d2416f83be1a1c0eb850700b246bc0f289e70a66096407384eb0016106c20f80c98dc6284a052c9e71036029465e89be814b016428482e71962077a02cc05903b605d428385090f4e425416f81df00a21a1a02cc1db00b20b6c1284059856e0c741b0841f0a820d84037817500b214cc37882f3014a155485982df03b2065c06483891f1622e2064d19323624b3c263405980b202c60dd80ea80b30d8403785750d92175c0588f5b00b2151434886551ba615d2037c0c9005201bc1b090ed0e1a05bc82c85330bad038665987590ed10326037802906c2) (ReplayFast.packedGroup 6 0x338c2f7804b08a60d1a00ac00f000216fc05b80a7017e029401c839f008e02d429981811b4230bc30e871f0fea0b546ca843f1b3636742e88151010e076401491a70102166c4f2913317e6092c2d78407028a11e436f400f9a860006010800f1982005405f8e191e6a0e7c0528241240e02d4391901900010056075800f198238640da8011073e00c2007c01503aa048c8998bf3001e14a40758011006202d409681b5063e43b4080873301c100c60918faf01d6004421981810e461be4018804715aa0d8403785d7069e14fc1ad84071ce900c60088bf3226610cc09181d5005214cc85987f307ca10fc1b085650a9e0df465b807100e60bf42f5905f04aa055c180865d04820a94661400f9b8205c405f800f087e48ec07580fb018d003e70d8e15188e10cc70980af089642cc1f2837d00d2003c7004015805202dc05f83c3008e14cc00a8e1b188e385421f8e130692380429f810f03360df402b86d101ba0a5c0184015816e0f0c05a8f3f0b7e14a40c087210ffa005467185010af215fc05580bf014e00a472e836301021de448140ab848217da00ac529016e0f0c05a8f3f03021c7c39c80470a6602fc05382bf005205cc2df820105f603ac13480ab107e0d840e783310dae10fc009801507162f52055c13d027204fc05280b5016e251418a8cbb0efe3a1463880ab0bd238c209fc13d014a02d405b8039001104e605f8029014a02d42948047198604e40148565145104f605280b5008e090401480bf027a1594063413d998614a409cc6951d6e3c3a052c0b70272029409e82bb07b6368209ec0a70259029609c8029063e029c05b813d027e0f0c2d382270e1a029209fcf0d0e1a1eda09ec31f016e08fc4544139817e02dc661813906e63cba09ccf35198606d415d40a7814e04e41be9131063e02d4014856502e60cb4010816b03b22fcc0e4859b15c61b7c1d24139817e029c07d80ea814f0084053900f027e365a053c029110a0eec0ec80a7052a35742a4840c816f33ac60a8d23036a02da098c383018d02de05b837315aa33aa05bcceb1a46336c05f8d29016a340409886290336305405b83c88263349c66d80bf1a5202d467581c113de1c843fe83151a4234042f98669087e349206ec01d065e0d7204ac2ef126901d610c80dd1df9014603a801914aa107c03a80eb05220a3c028906109c233cc0b18d09002248d203ac3e101d60a44028906102e6426407380d30262010c45d8075033e315404a413181d600440ef855301d605cc00c85330c82305c417902305220a3c02882e9176a337a07cc6810bce1a1a028c019213238bc0288fbd089101467178df0803303ac1488289063e19040088533002e488400c90b300a22d4c46a80570b6207c406880f907f24b3c06340f9816a48d419d40d18aee07640e691c480b7058427786ba80a303ac1e88051002e44ca028c0eb00324264148828f0de22ef4270401981d61904299863b05220a2414781730aca154c02883d106a2196432d813900b6006c0d284e10046004c00c405ba132408c00b922106fa05cc21f84cb01f20cb40b085b500b501461968050812b0a4428a405181d61594148828f02e601440b088bb20ea036c27040518aca03ac148828f00a21fcc27086451861014621f801701d61a9481185530aca19049108533002218ec1488289051e05cc24e84cb09c20ecc04a82df0bd608548e48050818f034403f80d104a203dc063821f01a1031e12880d101ee03ac014886d04a2034407b85b10262031c0648d968263034412885b104d60ba2068c0d112b6059c479818b074604c48628cbd02f904c60988977074643144a5830b11822b644ba897b11b204f40df81499bae31da09ecad911b223044bd830b12ea43144a5905d1e961c4c49240d185f62d2c20e8979124a0be40c280d1027a25ec4bb826f11b2027604e8020827b2c7c16f8655027a052415a90c71be21a0a068c2fb030a24945a5817d01a203aa0c2c2fb16960be40ca820702630a041428b4a81a30b9c0b3802904a2076c356826911b207840d4829112f224e44bb895b10ae252c306820502b60bfc07981850ec21d943ae8131049e25bc3a3879d0e9e1a4c326813701a2093450a872b07a60f541fb86ea830b442482e8187037e4a9c1264167a1461b3c5a182d702cd05f649c8979124a252c45f897a82cf062c4bd8925129625e445f8fc91271058e1f8833482b333ac70c83c51c2d051e23e8a6310ee12944e1413f8a661504179412fa342012c785410f821e066a077c7a920aa3b3a018ce190a4a18a401840b581de011c0dc89b70866004409780b5036a30bc6618241240e1c8c18a901919762af48f18c70825f06a426b818b1d9d02d60d481b9086626dc6a180111c3602d414980f70c820964008906f051234247dc9235003a3ebc322835e81df03bc096c1b5035206e44db8c2f002240dc661824304a6481c72f8c7081df06a46a181b9136e10cc00890371c3602d612182531f3a3742052cc2f1a8606b46a740a3802203ea023cdf7193e011c77785290259011e09780ef193e02d40f0853f1162028c0e381470a4614242988ef11bee00cc0da836b0e361c9c09f85750c521864052854b06b638f4023818f048608740a68e6e814b03bc0978c9f0a7e02d40a38df7036a04fc47f85751dde14c46799109048a)) (q (ReplayFast.packedGroup 6 0x6a42638ab306fe34d2038c2df00f5016601882df05c6002c012800903aa472402c821504360a1c34740598022031c6db84c720ba22c466c403180b200c2027c401126100c6012800903aa47247d78031009e0ba4008802900e2031c1a7841920ba131c6db878f1ae101c62b18557050a408c04b878f0431013e018802503aa4724174804f0cbe3aa2027c025001247240278011050a39dc10c404f804a00248e480110c1217a42264031801200a48e481d500123c1c03882e905220a1401280210dba01d482e8179118a131c027859d06be00440184075834e106c0ba80990a2e074c7f8407198de132c15e90b680d307a4014804f098e1b742bd8011033901661458008804b0024145802507ca01c403480430fe6008400481d52392020c00881bb2166005c0f483610ad60df426380a11e9e167402c861d0be2231416f859f10662b0452881a70225016626381a904d20304061828500b2054c8868c6702e20c4202cc51b0c1a131c101821515220b7c45b88c5220e3db455040318be211fa012c029001307548e48faf0012004402c80310fe60f9402190b30a66005c21f8071014202e40f480750016153c2b2802501ba132a03ac4e11d020c0418182d7049202a491a403180b20024018807509860322018c011006200f407d81d500620b5c00891c91f5e02dc2b7821b21323f247dc81e91c123a0472b80e9221a17c408d40b7802218ec5bd403d80fe487a018c1d501c2138482e81e1166600441908059004200247d782bf010601d405b841b06c2137c25c81ff006218a40779297007a04042ca88ff019e06340848e0a819f00442178dff019e05ec6844109864e0d5c3b841019c5637f46e18e0f19d22aba077c62906c201d41f8802100222ccc24f82b901de23fc56a85950d6e0f1c77f8647103a09046c540ef802201d40da80ef222a07148868d0881df0d847dc929907dd00c602c8075083600448e4856f1e0e00c2070c059001201d4017885f0b92004439989c1091101d62eb813080b3004403a837d01f6016206ed27510bd0166004801100ea0df41bf853f03aa47247d780dd20ba142c07080590b3e199473540e180223c1c73a40dd8042425427082e305ae3ffc7408e770e66086c3778e8b246901d60ea8faf2166031c90b917d1162037446484e10aea31cc03a8dc71d010376005833c80b3002c02c40c983aa002c17186ae817314cc0219095019e3ee481a8c8104661a9405c8ece801307548e48faf0042032400880dd0fe60f9403880e1008642cc1be801706c202840778f311b3e385c65f8c3708660022077cd311de6394c47f40e18086312c859837d002e42540508a5301de417c0d340dd8022113a064c0110192309417182608193113c8e48faf0fe6010c064800b1842220c27040c985d242244138a5510bd02de6e58418815f0d841898e0707e6101c47b40ab82e622aa053c173139d02960b98eb0812f05cc66f409382e6196a043c17310d500ae0b9802a80af051c52f887714b900561a98cce801f015c0078015070232241b08c3f0022326454b806680af003c00a838119120d8461f8c7d03662b5200ac00f002a005c644401583ae031c18f80870e3a005464c80110a6218f435381830a7e050a00ac00f010e077c64b80c7187e010418f862900ae31f4320863b03060424646814d075231a40c983450029015e020831f001e06cc8f287230ee6060c8c78056810f003c04381df210232242148c97053a30fc01083bf0752325464683d9231a3f5c0938c9100ce11f418c8c98810f003c00b8c89192e107c01083bf0752075c64a8c8d0972279202bd255191900c66b8841a801f003c61f401583563142007c00f1912323c1568c96801f325c64780210772325421f844500ce32444108c988017005418b8057001e002c075400f85ce3ebc01886cb0cee075400785b120060b0416c80ea801f01bc043800f01d502067798000801f00c433b86cb00520f9c00780fb002e00047ba8080801f00a400740878ab6031a007c13b001d02061548ef303e6341a039c07f039d015e2618030807309d413b8900806303ac01880930d0d00c6014817301d60b9c8e482e3006200547d5904f112608c45844031802a05cc7d5888f1126032200ac09301d5003e59b8417000302fc0008031001e42cc0ef400f80622fcc89980210002003c07581d7002a00e48d7838d053900e6080802c802b00040eb81c700520004866801480632fcc899800100620404019c02d01d500c6018856500020172018c001060e00a400ac5990cb9003e02380a5105900062df8001002a02dc05f80311c32056470b8c471c363d8c42d87f90e0a1dcc0fe8f77001d00c600a80bf016e00a4052839f016a45ac391870500620fec0078111000500c600a80a5016a02fc0008c37005223aa00ac001002a0c7c010816f0062031c1b98368806300040188021006600541df8a5306c22b52019c0291e620fec0da8cc08063005400082cd1c3100560008029016a005404b8e16802b00a402380b5000200841fd90b31e6232fc1b0837d0a5204ba007c433016a00042df8d9f1a8636845f6861c8003003c0008d9c801f0004617800f002a06d4019812303aa000401485bf1186011c85984450fe636844c9861d1aae0d842b2837d087e00846ca836b0afe24046c78d9b0e36) (ReplayFast.packedGroup 6 0x183408c90790b8a3b5201ac3a7003200d401c8051099a0b9c16e805703e625ac4a48969117e24dc5a3803500ae00e402884cd137a00d402b81f300720144266801912d2182c173896b05ba252445f893704f2192c2f882bf106a3d4c03e805906ca127c95884a280af00e402884cd006a0b7441a81cf05ce0064485891d1212246c43288bf0f262d1c4834051807200d400c805b00e6246c13c8057123a1ad402882d712164b2c3b0881100ea0b1448340758032246c13c891d0be2242c35a92cb0ec220443af8807041a245403a80790da61e4a03ac0191236247435a82fd00f243dc3c94051923a01441744057806a006448d8279007201fc16f890b0d824b2c0ad87650fc201d403f801912362d1c51b8913122e01f402b84e3093e02aa03ac91b04f201fc48586c125961d743a782df1212002c15f8907040a0242039c03503e601cc03a82d705be25aa03ac035003200e40f98073010a09e402d82bf011a01d403f800b129224dc1e58205049a1d143a88091a1362852046c019007200d40f9808500b601fc17481f300fe252413c8b47146e26f428981cf00ae084c05584bf12c501ce01a81f300720064039808580fe25a2039c03503e6016c03986b50be200d413c81f3007201fc4de8079102e1eec3ce807d250a073c203929112be031c2d4808d08b101f6237846d018e4a440e7407996de3b940e7846f2522031a039c03500b600e403f85f104f23c1c0e792df018e01ec03989631a0e4442039c0d9216e07dc1bf8bf280b700e401a88d103e601fc46b4039806a138417082e305ae382401c88d103ea238a01cc0191cae17c4270805103ea255445f8943050225541858265135200e44cd40518be2242445f890705020c2c1328917122600e62368a9c806b00d401c84e105c2233a01cc0350032240415f807f119e0b9c16e8835120623bc0e785f10c9623c401c815f10ca055419b88f9093e03fc47d403581d60064480805100b6240c2f8810b05d200d417e8269057e01cc20386d725220a9c81f80c70042127c057807911f2182c237922d06ca205c34986490f761e7422c8a5680f31b5c9668f8303961e62039c01912021ad42f882fd04d2073c68684b125be0f8c06388f9202623c477981fa80b70064028803505fa09a448082df11de28dc0398d0d168e23e4236821300ae02ac24f84bf24b6291202bc81b07e244a2028c07f006b006427082e305ae00d47048281003224042f888ef09c20c2c13288fd0dbe2a7200cc01f1782015c00f8019031602fc028844f0242016c0e480911d89016e428844e80af03ac008805703b2062c03c8e8700b501e6075863b00b6007c00c844f00ae19bc2dd81d9089e08d4261841a80b7077c02bc0eb0022062c00f801901d60164028c44b1a1205b4300401981d60a2400f80eb213200641d8850d03dd006600f805102d205840c580eb1a12016c00c80110c820c7c89881a7016a30dc91a80f91992015a02dc117003f02140f1805b1206062c01785c90ab21534075826907a20514144809311de077c47588ed11f60ba400f928911f1016e0758085005e076404281e30b92051401780f707a2077c0c582e90cba15642a680930c7600442b280c70da20aac394807d003601e40d184e700b61bfa042c6d100023ec47ba8565018e02140c5817703e62444046c3f3004102160008565018e02bc010407b80f6028c075407b8aca42640cd808480eb26cc04b808d00fe26c436d807b10321e7c3e6894700ea18346ad8fff184a49041f8849f134e0264783899e813320d4473876d12f61d044ca85a301320c34240408d812e01ec40c894700ea26cc4d6808d08da052c4cf4099870e262204bc07b1032251c03a89b3012e26b404c897b08e2023204cc96b012e26b44d986c100f61f9404c846d133e0364050814102c2239c054834d210e07dc1f8825f134d02a649a88e7135a251c03a82bf132a02dc05483f104c2281205bc9ad136222b44c440a9a37a0002050c9b3012e26b404c846d20ee267a04bc94700f625ac41a82e9012e0d844d9809908de267c06f80a1136207e448188c501d6071c0dd81ea814300a417e80ea813326cc4a3896b00f620643334097926a26cc03a816912f613d44d882bf106a239c0ad82710ec21d1c3cf8989012e41a48838137133e13b405e8995134e0fdc28e409792f605a44c484f513620afc41a88e702b609c43b087470c1a03343b287150f3e1f341018097133e02643a0869b020603ac762800901c50266101897b02d2262427a89b1106a239c3cf87cd132a07e404c89a70cbe12e458640998b460fdc0ad887f09520e1c08a80f109020f3c3bf80c308a60c44624409792f6056c26f84ed017a26544d383f70b4612a41c3811509020f3c116837123bd01ee4a3807513660afc3b3807b12d64bec3e5815b135a20d4473407b8eae1d2c4a3807513660afc03d89ad0d7e0b8416b8097126a239c4ac9069220e0a847e3815d026e032c4cf8693134e01fc21689b108c604ac199897b069a265456582612015025e16b8935040a256203dc9470db61d5c15f893505ae256488b829b134d01d64d9826d126901c61d08492807f00fc15c819880b3002408e84f8806320cc46284c70b3a22fc28d402580fe207a004c031001647240ea8009004a01641718021002206ec0388ccb0642))) (q (q (ReplayFast.packedGroup 6 0x2722025cdbb1a8e21c470e400383b2077c00083610b8a01740288b5518ce000c2f8804f00b60b7c159400380961874062822910c636f41de81b1009a000c70f843f0eb501462e281d90f720acc034804f0042166c1de8d12809f017400085f100b628dc03c4037802e00d62b580188063385479782411b39005e0188017002200d404c401781d6000401b863b0c82031c859801700a20a1c02b87b9009d015e5aa910d06ea48d2028c0170002021c1518a2f047a0144518404f8a66013a028c533012e3b0c117404f9d86085201ec017226100de03f819b0a6600f4000811f006d00f60cd800104c600de15180c6806b06f400c4031810203aa001c003164d006e6678c3304823132000c0010036295424f88e5146e20d472588d3100605a4491804f00c224d4176892d124e192441485951252268c02b840f01ca2a9a000c00100360c2c00d80010db600f4030801b146e24d43a08927125204cc14d892c800300c4491801b11a624cc000826901da296a000c01b00c228dc49a86b7000249443b08763006a20443ff892d017a12e449589a50eda24942078927125216542d185c6806320d400dd0b500e632f41db801b218a0b5c5a18004803724d40308001125e234c86587d90e9e12c40ae80511096211c36189210c96006c07982cb166a15fc3ed80310b221704059803722a217548d580ad0dfa1cfc308871880e701440418061000224bc4918073126a07ec4698161048e1fac04a8d63124101ce4918061000224bc173807700e6234a028c061000224bc04688d301160bec02881fb126a01dc039c92105860fac502405181160bec02b807300a201ea045c923011632f449a408b925e02344698061000203f449090c505ae24140fa8b4311d50146497808d11a601840008051126a03f4490892f00c200040868923216a07ea028c08d11a60184000892f020e01440458923057e24b40828c1e811b0b9c49783b71246057c0308935011a0afc16e89210c9600c4493408d926a24bc1db892300c200040948927125a16546ea845f124101ee134827314b501de16f808d03ad0006000893307e2200c03d4001800224ac305807b146e24d435e83f1124e3ffc49182eb106a269472584b9125a228c32485c3011d000603d8927000201dc2768924809f20d41a14025804a03aa000c001009d02660008196812f000446a4093800231b2048c00102d902360008164810f000408b408580023d3a040c00103d901fe000868e80fb0004462407b800220e203cc001034d01de0008e9080eb00042b74039800200e2039c0011a1101c60008ac080df0004528406d800215d2034c00113210186000893080bb00044d7405b800226c2016c001123100a60008418803f000420f400b8002002a001c38f0005006e49a892f11a604d4490400181d6007c00880fb003e159403d802101d609a402d802d0052005c1be81d903be00045f983a500ba06fc15f80050b62135c7d890ed02d636e40e3801b0d66341c89a846705fe0184470875d12a644bc4d6405d805a00a450c881e803f03ac00f807f005a077c0ec8029000a031c0e3806f05d1016e075806900ba0f5c014805b151a001202dc06900ba01ec02d829d002e00441ca8a0a80d3017403486d11ee901a602e85af00d2066c4374069805a017403d806900522b8400f85af053a004484c83ed0dc61cbc227844b03ba132c434845b0cdd01a6203805c80c30fd4236898a80bb166c01681d8805f088c007402d81d60164016802f043d00b6075805901d60a64014802d0009016e2b3801880af131c014800480a7016407540518bfe155400c402b829e00aa023c00109c100e600c8966806b0b4407a403386da0182018c403075500ae029806c804b0094173803302c20f84837881f08be14bc06980d704b200a401880e301b600aa019c0c706c2007c00582e706c2007c41a8161050a0a440dd80e72046426494480d301aa01a422f80a7006236e43f192dd008900961488018803f00a40128291003d006e289907d11c1004e0028013038e006c4758039000a004c0e382c9006623fc00d81d5003237342e280350b3100e68e4809a8067004c00d81d50066001200dc0050072006c26b8e108037004c00d88fe8073004c00281c7003200d403f8e10806b3f6c83c85750702112a00dc005038e06fc47e88cf12060524477401383b20014009905d0102001400990030b6247240eb85cb0471004e002905d0026002c1b081d907ca106c002905d0f66011c0ec801915aa1f3c0108fd500e1004e01a83610072001404f81c920be41743d980130036008c44180db0c8a01dc010841b00e22b540234039800a027c0e4905f01b600647674035800a027c0e4905f001700642ba400581d6002c01a8019002200e402884e11cae3a0465e82811c1240dc2f8800503ea238c4a182d3031238ea002c01900a2395c74084e1197a38242f8803520d61a7480881a101d60a0401c826900160bc447f88fd11da16943068005119e192494288fb216e1b7a028c0eb006a006402e4043808610a4043906f058d00e601a84da801700d400c88e90072246c0288307121609ec48283071216077c005891d059e2bda028c019006a017401cc03509c2404448b80191cae138401a8305076e32f413482811c123a042f8891911a2241c0ae82d30962) (ReplayFast.packedGroup 5 0xea005c009000a002c006c0110131002e004800503b2077c14e807f0006000400581bb000e371c00d8e3115e2008c00e802b004e004a005c0b10379002620e8018800f031c002c0eb000e0a3c000800900220b94003828b00ea001400a90668013001c17080090006001c02281d9060200b40068ec4800f000c008800703520004142800b1f7a112a005c003007e0c841b0910d035e0c9c3ba86fb00c9001e00080070022000c172809124f9001e00090990022000c002844b000e2af4578800e800f000c01f832106c2212488681af064e017c3b580070e5a02ec0e1800b03aa054a016c28b000b0784002402783c2310a005c00b10c5004e6b38012804b002c91d401b801637ca00bc00b0111003e0f48012801b0724009400b81d6003400583610022000c00b8001001e2b540d740178002004400781b50e15003607580010352003c0068003002206ec11e8855005e0c841a5836b0082012439180170df20dcc031400d80b2000400780110036212430e822b001a334a007c00301d600440008025004e08f40da800e804f00941908001007e08f44338181001e019c3918773159e05fa012c0bf00a60764578844a801b0034010401b84821d3200ad0c50027004c00d890a8027004c000802d05f6005451b802500fa02740424025804a246a00ac025002a009a009c025106a004c173801514f1004e0b08835004a00143318013114e117c536402785f601c2012c41d0009006e0c58015000a42ec48b401780222eea00ac013000a247400a82e30f29005648d8001005a242c13b801511a222b4487401580260b9c48e401380260054487401382ba057c00940159236000401684690fca1d9c20185950ce2009c009c8d1076e242a001c0eb002e0e0400880030036005c1c08003002a00441be8013007a0092009c003002e0e0400a80110026009602c8001246a3d0c06840138066004c0018011002e0df41c0802500b200040189235152225a44b0846d024a259451b8e10804b14cc0198093002a036c0358003002e0e0415f8013002209a41be9099004a0294142800103d207bc91a81d5038e168434f8e112442308424f8a73140a01544d58953134225040378267053d005629980330026000c00b8381008e426400a40338026005c314856b0071004e00b80350516005c1c08fff063e000c05a80110066208c1718001002648d2019c0170702000c008801b8b32000200ac0930b71000e00180590085000e00b838106fa00442998037012600040018c0b0562006a001c1d903be00041b0800310922bc402580151e763c6479b80331c55012e19f804d1c46012c702404d836a)) (q (ReplayFast.packedGroup 1 0x1403680010006001401280c680030024002800d00160024002829d000603ac00080070036124402c800f002e0082007c01f005213ac27483dd07be) (ReplayFast.packedGroup 0 0x12))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27769 : (runProg 6 (evenMask 217) (s27769,get4 s27769 0) p27769).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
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
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h8 h24 h68 h72 h74 h76 h82 h86 h88 h90 h102 h106 h108 h116 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27769 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 (R (R Z1208 u8 8) u22 22) 24),(R Z5160 u102 102),(R u24 (R (R Z1208 u8 8) u22 22) 24),(R u24 (R (R Z1208 u8 8) u22 22) 24)⟩,⟨Z2042,(R (R Z6683 u108 108) u118 118),Z2042,Z2042⟩,⟨(R u106 Z3005 106),(R Z7258 u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4046 u8 8) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u76 Z1426 76),(R Z5521 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2317,(R Z6820 u68 68),Z2317,Z2317⟩,⟨(R Z3224 u118 118),Z7601,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4782 u8 8) u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1644,Z5774,Z1644,Z1644⟩,⟨(R u49 Z2518 49),Z6994,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3375,Z7769,Z3375,Z3375⟩⟩,⟨⟨(R Z887 u22 22),(R (R (R Z4871 u8 8) u72 72) u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u116 Z1856 116),Z6087,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u49 Z2719 49),(R Z7127 u74 74),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1292,Z5218,Z1292,Z1292⟩,⟨Z2083,(R (R Z6733 u68 68) u74 74),Z2083,Z2083⟩,⟨(R u127 Z3061 127),(R (R Z7283 u82 82) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4408 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1470,(R Z5547 u90 90),Z1470,Z1470⟩,⟨Z2350,(R (R Z6843 u68 68) u108 108),Z2350,Z2350⟩,⟨(R u127 Z3252 127),(R Z7628 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z713,(R (R (R Z4814 u8 8) u72 72) u90 90),Z713,Z713⟩,⟨(R Z1733 u42 42),(R Z5813 u102 102),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2540 113),Z7016,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3493,Z7802,Z3493,Z3493⟩⟩,⟨⟨Z965,(R (R Z4894 u8 8) u72 72),Z965,Z965⟩,⟨Z1925,(R Z6195 u82 82),Z1925,Z1925⟩,⟨Z2806,(R (R Z7156 u74 74) u118 118),Z2806,Z2806⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3984 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1308,(R Z5259 u102 102),Z1308,Z1308⟩,⟨(R u106 Z2168 106),(R (R Z6754 u68 68) u82 82),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u116 Z3115 116),(R Z7360 u118 118),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z465,Z4678,Z465,Z465⟩,⟨Z1501,Z5640,Z1501,Z1501⟩,⟨(R u106 Z2381 106),(R (R Z6867 u68 68) u118 118),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3271 63),Z7690,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4834 u8 8) u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1785,Z5865,Z1785,Z1785⟩,⟨(R u116 (R u113 Z2624 113) 116),(R (R Z7045 u74 74) u82 82),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3561⟩,⟨⟨(R Z1044 u22 22),Z5071,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1942,Z6507,Z1942,Z1942⟩,⟨(R u24 Z2863 24),(R Z7195 u82 82),(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3726⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z4014 u8 8) u72 72) u102 102),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1389,Z5307,Z1389,Z1389⟩,⟨(R Z2236 u108 108),(R Z6785 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3175,Z7577,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4764 u8 8) u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u86 Z1540 86),Z5728,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2475,(R Z6900 u74 74),Z2475,Z2475⟩,⟨Z3318,Z7742,Z3318,Z3318⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4853 u8 8) u72 72),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1818,(R Z6003 u68 68),Z1818,Z1818⟩,⟨(R u116 Z2688 116),(R Z7098 u74 74),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3616⟩,⟨⟨Z1129,(R Z5129 u102 102),Z1129,Z1129⟩,⟨Z2015,Z6599,Z2015,Z2015⟩,⟨(R u113 Z2952 113),(R (R Z7233 u82 82) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3848,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1239,Z5167,Z1239,Z1239⟩,⟨(R Z2052 u8 8),(R Z6711 u118 118),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u63 Z3023 63),(R Z7265 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z271 u8 8) u22 22),(R Z4200 u90 90),(R (R Z271 u8 8) u22 22),(R (R Z271 u8 8) u22 22)⟩,⟨(R u76 Z1430 76),(R Z5528 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2327,(R Z6829 u68 68),Z2327,Z2327⟩,⟨(R Z3229 u118 118),(R Z7607 u108 108),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z669,(R (R Z4801 u8 8) u72 72),Z669,Z669⟩,⟨(R Z1656 u88 88),Z5783,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2527 113),(R Z6999 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3412,(R Z7777 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z922,(R (R (R Z4875 u8 8) u72 72) u102 102),Z922,Z922⟩,⟨Z1892,(R Z6111 u74 74),Z1892,Z1892⟩,⟨(R u113 Z2744 113),(R (R Z7132 u74 74) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1296,(R Z5225 u90 90),Z1296,Z1296⟩,⟨(R Z2107 u42 42),(R (R Z6738 u68 68) u74 74),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3071,(R Z7289 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R Z349 u72 72),(R Z4556 u102 102),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1480,(R (R Z5558 u90 90) u102 102),Z1480,Z1480⟩,⟨Z2357,(R Z6849 u68 68),Z2357,Z2357⟩,⟨(R u127 Z3257 127),Z7643,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z720 u74 74),(R (R (R Z4818 u8 8) u72 72) u90 90),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R Z1737 u42 42),Z5823,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2548 49),Z7021,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3500,(R Z7817 u118 118),Z3500,Z3500⟩⟩,⟨⟨Z970,(R (R Z4898 u8 8) u72 72),Z970,Z970⟩,⟨Z1930,(R Z6219 u82 82),Z1930,Z1930⟩,⟨(R u63 Z2826 63),(R (R Z7168 u74 74) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z3994 u8 8) u72 72) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1356,Z5275,Z1356,Z1356⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R (R Z6759 u68 68) u82 82) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R u63 Z3127 63),(R Z7375 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4712,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1507,Z5662,Z1507,Z1507⟩,⟨(R u106 Z2393 106),(R (R Z6874 u68 68) u108 108),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3291 127),Z7696,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4838 u8 8) u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1789,Z5870,Z1789,Z1789⟩,⟨(R u113 Z2635 113),(R (R Z7052 u74 74) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3578⟩,⟨⟨(R u86 Z1052 86),Z5100,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1977,Z6547,Z1977,Z1977⟩,⟨(R u116 Z2891 116),(R Z7216 u82 82),(R u116 Z2891 116),(R u116 Z2891 116)⟩,Z3735⟩⟩,⟨⟨⟨Z194,(R (R Z4026 u8 8) u72 72),Z194,Z194⟩,⟨Z1394,(R Z5421 u90 90),Z1394,Z1394⟩,⟨Z2241,(R Z6807 u68 68),Z2241,Z2241⟩,⟨Z3194,Z7587,Z3194,Z3194⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R Z4769 u8 8) u72 72),(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨(R Z1549 u90 90),Z5743,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2494,(R Z6909 u82 82),Z2494,Z2494⟩,⟨Z3325,Z7747,Z3325,Z3325⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4857 u8 8) u72 72),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1823,(R (R Z6023 u68 68) u118 118),Z1823,Z1823⟩,⟨(R u116 Z2692 116),(R (R Z7105 u74 74) u118 118),(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3620⟩,⟨⟨(R Z1176 u88 88),(R Z5139 u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2025,(R Z6623 u118 118),Z2025,Z2025⟩,⟨(R u113 Z2958 113),(R Z7240 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1274,Z5183,Z1274,Z1274⟩,⟨Z2062,(R Z6722 u68 68),Z2062,Z2062⟩,⟨(R u63 Z3036 63),(R Z7271 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u86 Z290 86),Z4232,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u76 Z1440 76),(R Z5534 u90 90),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2339,(R Z6833 u68 68),Z2339,Z2339⟩,⟨(R u63 Z3237 63),(R Z7613 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z689,(R (R Z4805 u8 8) u72 72),Z689,Z689⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5791 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2531 113),(R Z7007 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3451,(R Z7782 u108 108),Z3451,Z3451⟩⟩,⟨⟨Z940,(R (R Z4880 u8 8) u72 72),Z940,Z940⟩,⟨Z1897,(R Z6139 u74 74),Z1897,Z1897⟩,⟨Z2764,(R (R Z7140 u74 74) u108 108),Z2764,Z2764⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1300,(R Z5230 u90 90),Z1300,Z1300⟩,⟨(R u106 Z2113 106),(R (R (R Z6743 u68 68) u74 74) u108 108),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3094,(R Z7330 u118 118),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z424 1),Z4576,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1492,(R Z5581 u90 90),Z1492,Z1492⟩,⟨Z2364,(R Z6855 u68 68),Z2364,Z2364⟩,⟨(R u127 Z3263 127),(R Z7655 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4823 u8 8) u72 72) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1761 u102 102),Z5831,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z7036 u118 118),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3521,(R Z7828 u118 118),Z3521,Z3521⟩⟩,⟨⟨(R u24 Z976 24),(R (R Z4902 u8 8) u72 72),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1934,Z6291,Z1934,Z1934⟩,⟨(R u127 Z2841 127),(R Z7178 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4000 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1366,(R Z5282 u102 102),Z1366,Z1366⟩,⟨Z2189,(R Z6768 u68 68),Z2189,Z2189⟩,⟨(R u127 Z3152 127),(R Z7397 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4753 u8 8) u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1516,Z5713,Z1516,Z1516⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6884 u74 74) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3295 127),Z7717,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4843 u8 8) u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1798,(R (R Z5959 u68 68) u74 74),Z1798,Z1798⟩,⟨(R u116 Z2680 116),(R (R Z7066 u74 74) u118 118),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3591⟩,⟨⟨(R u86 Z1059 86),(R (R Z5106 u90 90) u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2001,Z6567,Z2001,Z2001⟩,⟨(R u49 Z2920 49),(R Z7220 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4034 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1401,Z5450,Z1401,Z1401⟩,⟨Z2259,(R Z6811 u68 68),Z2259,Z2259⟩,⟨Z3203,Z7591,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4773 u8 8) u72 72),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5750,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2503 u108 108),(R Z6913 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3345,Z7753,Z3345,Z3345⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4862 u8 8) u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1831,(R Z6031 u74 74),Z1831,Z1831⟩,⟨(R u116 Z2696 116),(R Z7117 u74 74),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3637⟩,⟨⟨Z1181,Z5147,Z1181,Z1181⟩,⟨Z2030,Z6639,Z2030,Z2030⟩,⟨Z2978,(R Z7247 u82 82),Z2978,Z2978⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1285 u90 90),Z5188,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2079 u72 72) u102 102),(R (R Z6729 u68 68) u118 118),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u127 Z3050 127),(R (R Z7276 u82 82) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4384 u90 90),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1464,(R (R Z5542 u90 90) u102 102),Z1464,Z1464⟩,⟨Z2344,(R Z6838 u68 68),Z2344,Z2344⟩,⟨(R u63 Z3247 63),Z7619,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z706,(R (R Z4810 u8 8) u72 72),Z706,Z706⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5807 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2535 113),(R Z7011 u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3465,(R Z7796 u118 118),Z3465,Z3465⟩⟩,⟨⟨Z951,(R (R Z4890 u8 8) u72 72),Z951,Z951⟩,⟨(R Z1918 u102 102),(R Z6155 u74 74),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2776 u22 22),(R Z7151 u74 74),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1304,Z5247,Z1304,Z1304⟩,⟨Z2121,(R (R Z6749 u68 68) u82 82),Z2121,Z2121⟩,⟨(R u116 Z3099 116),(R Z7351 u118 118),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4597 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1496,(R Z5608 u102 102),Z1496,Z1496⟩,⟨(R u106 Z2375 106),(R Z6862 u68 68),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3267 63),Z7672,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4828 u8 8) u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1772,Z5853,Z1772,Z1772⟩,⟨(R u49 Z2610 49),(R (R Z7041 u74 74) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3547,(R (R Z7844 u108 108) u118 118),Z3547,Z3547⟩⟩,⟨⟨(R u24 Z987 24),Z5062,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1938,Z6412,Z1938,Z1938⟩,⟨(R u127 Z2850 127),(R Z7184 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4006 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1375,Z5288,Z1375,Z1375⟩,⟨Z2214,(R (R Z6774 u68 68) u108 108),Z2214,Z2214⟩,⟨(R u127 Z3163 127),(R Z7456 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4758 u8 8) u72 72),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1529,(R Z5721 u102 102),Z1529,Z1529⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6893 u74 74),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3299 127),Z7734,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z758,(R (R Z4848 u8 8) u72 72),Z758,Z758⟩,⟨Z1813,(R (R Z5964 u68 68) u82 82),Z1813,Z1813⟩,⟨(R u116 Z2684 116),(R Z7081 u74 74),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3598⟩,⟨⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z5111 u90 90),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2006,(R Z6583 u108 108),Z2006,Z2006⟩,⟨(R u113 Z2940 113),(R (R Z7225 u82 82) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4040 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1409,Z5505,Z1409,Z1409⟩,⟨(R Z2267 u12 12),(R (R Z6816 u68 68) u118 118),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3215,Z7596,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4778 u8 8) u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5760 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2510 49),Z6961,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3357,(R (R Z7761 u108 108) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4866 u8 8) u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1843 u52 52),Z6071,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2700,(R Z7121 u74 74),Z2700,Z2700⟩,Z3644⟩,⟨⟨(R u24 Z1200 24),Z5152,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2035,Z6659,Z2035,Z2035⟩,⟨(R Z2991 u42 42),(R (R Z7252 u82 82) u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3831,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1235,(R Z5161 u102 102),Z1235,Z1235⟩,⟨Z2044,(R Z6687 u108 108),Z2044,Z2044⟩,⟨(R u106 Z3008 106),(R (R Z7260 u82 82) u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z247,(R (R Z4048 u8 8) u72 72),Z247,Z247⟩,⟨Z1427,(R Z5522 u90 90),Z1427,Z1427⟩,⟨Z2318,(R Z6822 u68 68),Z2318,Z2318⟩,⟨(R Z3225 u118 118),Z7604,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4783 u8 8) u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1645,Z5775,Z1645,Z1645⟩,⟨(R u49 Z2524 49),Z6995,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3376,(R Z7771 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z888,(R (R (R Z4872 u8 8) u72 72) u102 102),Z888,Z888⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z6095 u118 118),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2738 113),(R Z7128 u74 74),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1293,(R Z5222 u90 90),Z1293,Z1293⟩,⟨Z2096,(R (R Z6735 u68 68) u74 74),Z2096,Z2096⟩,⟨(R u127 Z3062 127),(R (R (R Z7285 u82 82) u108 108) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4412 u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1471,(R Z5550 u90 90),Z1471,Z1471⟩,⟨Z2351,(R (R Z6846 u68 68) u118 118),Z2351,Z2351⟩,⟨(R u127 Z3253 127),Z7629,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z717,(R (R (R Z4815 u8 8) u72 72) u90 90),Z717,Z717⟩,⟨(R Z1734 u42 42),(R Z5814 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2541,(R Z7017 u108 108),Z2541,Z2541⟩,⟨Z3495,(R Z7806 u118 118),Z3495,Z3495⟩⟩,⟨⟨Z966,(R (R Z4895 u8 8) u72 72),Z966,Z966⟩,⟨Z1927,(R Z6203 u82 82),Z1927,Z1927⟩,⟨(R u63 Z2814 63),(R Z7157 u74 74),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3990 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1341,Z5262,Z1341,Z1341⟩,⟨(R u106 Z2170 106),(R (R Z6755 u68 68) u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3120 u108 108),(R Z7365 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z476,Z4680,Z476,Z476⟩,⟨Z1503,Z5653,Z1503,Z1503⟩,⟨(R u106 Z2386 106),(R Z6868 u68 68),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3272 63),Z7691,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4835 u8 8) u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1786,Z5866,Z1786,Z1786⟩,⟨(R u113 Z2632 113),(R (R Z7046 u74 74) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3572⟩,⟨⟨(R Z1046 u22 22),Z5072,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1943,Z6535,Z1943,Z1943⟩,⟨(R u24 Z2869 24),(R (R Z7200 u82 82) u118 118),(R u24 Z2869 24),(R u24 Z2869 24)⟩,Z3729⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z4016 u8 8) u72 72) u102 102),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1390,Z5309,Z1390,Z1390⟩,⟨(R Z2237 u108 108),(R (R Z6788 u68 68) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3177,Z7578,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4765 u8 8) u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u86 Z1541 86),Z5729,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2477,(R Z6901 u82 82),Z2477,Z2477⟩,⟨Z3319,(R Z7743 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4854 u8 8) u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1819,(R Z6007 u68 68),Z1819,Z1819⟩,⟨(R u116 Z2689 116),(R Z7099 u74 74),(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3617⟩,⟨⟨(R u24 Z1130 24),Z5134,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2016,Z6607,Z2016,Z2016⟩,⟨(R u113 Z2953 113),(R Z7237 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1259,Z5168,Z1259,Z1259⟩,⟨(R Z2053 u8 8),(R (R Z6713 u68 68) u74 74),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u63 Z3024 63),(R (R Z7267 u82 82) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z272 u22 22),Z4216,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u76 Z1437 76),(R Z5531 u90 90),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2329,(R Z6830 u68 68),Z2329,Z2329⟩,⟨(R u63 Z3232 63),Z7608,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z671,(R (R Z4802 u8 8) u72 72),Z671,Z671⟩,⟨(R Z1657 u88 88),Z5784,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2528 113),Z7000,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3417,Z7778,Z3417,Z3417⟩⟩,⟨⟨Z927,(R (R Z4877 u8 8) u72 72),Z927,Z927⟩,⟨Z1893,(R Z6119 u74 74),Z1893,Z1893⟩,⟨(R u113 Z2745 113),(R (R Z7135 u74 74) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1297,(R (R Z5226 u90 90) u102 102),Z1297,Z1297⟩,⟨(R Z2108 u42 42),(R (R Z6739 u68 68) u74 74),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3087,(R (R Z7292 u82 82) u118 118),Z3087,Z3087⟩⟩,⟨⟨Z406,Z4560,Z406,Z406⟩,⟨Z1482,(R Z5573 u90 90),Z1482,Z1482⟩,⟨Z2358,(R (R Z6851 u68 68) u108 108),Z2358,Z2358⟩,⟨(R u127 Z3259 127),Z7645,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4820 u8 8) u72 72) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u106 Z1752 106),Z5824,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2549 49),(R Z7025 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3505,(R Z7823 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u24 Z971 24),(R (R Z4899 u8 8) u72 72),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1931,(R (R Z6227 u82 82) u118 118),Z1931,Z1931⟩,⟨(R u127 Z2834 127),(R Z7169 u74 74),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z3995 u8 8) u72 72) u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1362,Z5276,Z1362,Z1362⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R Z6760 u68 68) u82 82),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R u63 Z3128 63),(R Z7378 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z512,Z4716,Z512,Z512⟩,⟨Z1510,(R Z5663 u102 102),Z1510,Z1510⟩,⟨(R Z2398 u102 102),(R (R (R Z6876 u68 68) u108 108) u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3292 127),Z7698,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4839 u8 8) u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1791,Z5872,Z1791,Z1791⟩,⟨(R u113 Z2636 113),(R Z7057 u74 74),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3579⟩,⟨⟨(R u86 Z1053 86),(R Z5103 u90 90),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1978,(R Z6551 u108 108),Z1978,Z1978⟩,⟨(R u116 Z2902 116),(R Z7217 u82 82),(R u116 Z2902 116),(R u116 Z2902 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4028 u8 8) u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1395,(R Z5425 u90 90),Z1395,Z1395⟩,⟨Z2247,(R Z6808 u68 68),Z2247,Z2247⟩,⟨Z3195,Z7588,Z3195,Z3195⟩⟩,⟨⟨(R (R u76 (R (R Z615 u68 68) u74 74) 76) u108 108),(R (R (R Z4770 u8 8) u72 72) u90 90),(R (R u76 (R (R Z615 u68 68) u74 74) 76) u108 108),(R (R u76 (R (R Z615 u68 68) u74 74) 76) u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5747,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2495,(R Z6910 u82 82),Z2495,Z2495⟩,⟨Z3326,(R Z7749 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4858 u8 8) u72 72),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1825,(R Z6026 u68 68),Z1825,Z1825⟩,⟨(R u116 Z2693 116),(R Z7106 u74 74),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3632⟩,⟨⟨(R Z1177 u88 88),Z5142,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2027,Z6627,Z2027,Z2027⟩,⟨Z2961,(R Z7241 u82 82),Z2961,Z2961⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1277,Z5185,Z1277,Z1277⟩,⟨Z2064,(R Z6723 u68 68),Z2064,Z2064⟩,⟨(R u63 Z3037 63),(R Z7272 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4240,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1442 u90 90),(R Z5536 u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2341,(R (R Z6834 u68 68) u108 108),Z2341,Z2341⟩,⟨(R u63 Z3238 63),Z7614,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z693,(R (R Z4807 u8 8) u72 72),Z693,Z693⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5792 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2532 113),Z7008,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3452,(R Z7787 u108 108),Z3452,Z3452⟩⟩,⟨⟨Z941,(R (R Z4881 u8 8) u72 72),Z941,Z941⟩,⟨Z1911,(R Z6143 u74 74),Z1911,Z1911⟩,⟨Z2765,(R Z7144 u74 74),Z2765,Z2765⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1301,(R Z5231 u90 90),Z1301,Z1301⟩,⟨(R u106 Z2115 106),(R (R (R Z6746 u68 68) u74 74) u118 118),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3095 u52 52),Z7331,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u1 Z426 1),Z4584,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1493,(R Z5583 u90 90),Z1493,Z1493⟩,⟨Z2368,(R Z6856 u68 68),Z2368,Z2368⟩,⟨Z3264,(R Z7662 u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4824 u8 8) u72 72) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1765,Z5833,Z1765,Z1765⟩,⟨(R u116 (R u113 Z2570 113) 116),(R (R Z7037 u74 74) u82 82),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3524,Z7829,Z3524,Z3524⟩⟩,⟨⟨(R u24 Z981 24),(R (R Z4903 u8 8) u72 72),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1935,Z6311,Z1935,Z1935⟩,⟨(R u127 Z2846 127),(R Z7180 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4002 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1369,(R Z5283 u102 102),Z1369,Z1369⟩,⟨Z2191,(R Z6769 u68 68),Z2191,Z2191⟩,⟨(R u127 Z3153 127),Z7413,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R (R Z4754 u8 8) u72 72) u90 90),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1519,(R Z5717 u102 102),Z1519,Z1519⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6888 u74 74),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3296 127),(R Z7726 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4845 u8 8) u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1799,(R (R Z5960 u68 68) u74 74),Z1799,Z1799⟩,⟨(R u116 Z2681 116),(R Z7067 u74 74),(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3593⟩,⟨⟨Z1075,(R Z5107 u90 90),Z1075,Z1075⟩,⟨Z2002,Z6571,Z2002,Z2002⟩,⟨(R u49 Z2921 49),(R Z7221 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4035 u8 8) u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1403,Z5469,Z1403,Z1403⟩,⟨(R Z2263 u42 42),(R Z6812 u68 68),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3209,(R Z7592 u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4774 u8 8) u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5755 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2504,(R (R Z6915 u82 82) u118 118),Z2504,Z2504⟩,⟨Z3351,(R Z7754 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4863 u8 8) u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1833,(R Z6035 u82 82),Z1833,Z1833⟩,⟨(R u116 Z2697 116),(R Z7118 u74 74),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3639⟩,⟨⟨(R u24 Z1187 24),(R Z5148 u102 102),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2031,(R Z6647 u118 118),Z2031,Z2031⟩,⟨(R Z2988 u42 42),(R Z7248 u82 82),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1286 u90 90),Z5189,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z6730 u68 68),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u127 Z3051 127),(R Z7277 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4388 u90 90) u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1465,(R Z5543 u90 90),Z1465,Z1465⟩,⟨Z2345,(R Z6839 u68 68),Z2345,Z2345⟩,⟨(R u127 Z3248 127),Z7622,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z707,(R (R Z4811 u8 8) u72 72),Z707,Z707⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5809 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2536 113),Z7012,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3488,(R Z7798 u108 108),Z3488,Z3488⟩⟩,⟨⟨Z960,(R (R Z4891 u8 8) u72 72),Z960,Z960⟩,⟨(R Z1919 u102 102),(R (R Z6163 u74 74) u118 118),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2777 u22 22),(R Z7152 u74 74),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3978 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1305,Z5248,Z1305,Z1305⟩,⟨Z2128,(R (R Z6751 u68 68) u82 82),Z2128,Z2128⟩,⟨(R u116 Z3106 116),Z7352,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4608 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1497,Z5613,Z1497,Z1497⟩,⟨Z2377,(R Z6863 u68 68),Z2377,Z2377⟩,⟨(R u63 Z3268 63),(R (R Z7680 u108 108) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4829 u8 8) u72 72) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1773,Z5855,Z1773,Z1773⟩,⟨(R u116 (R u113 Z2621 113) 116),(R (R Z7042 u74 74) u82 82),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3550,(R (R Z7848 u108 108) u118 118),Z3550,Z3550⟩⟩,⟨⟨(R u116 Z1005 116),Z5067,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z1939,Z6423,Z1939,Z1939⟩,⟨(R u127 Z2852 127),(R (R Z7186 u82 82) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3722⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4008 u8 8) u72 72),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1376,Z5289,Z1376,Z1376⟩,⟨Z2229,(R Z6775 u68 68),Z2229,Z2229⟩,⟨(R u127 Z3164 127),(R Z7469 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4759 u8 8) u72 72) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1530,(R Z5722 u102 102),Z1530,Z1530⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6894 u74 74),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3300 127),(R Z7736 u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4849 u8 8) u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1814,(R Z5991 u68 68),Z1814,Z1814⟩,⟨(R u116 Z2685 116),(R Z7095 u74 74),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3613⟩,⟨⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z5114 u90 90),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2007,(R Z6584 u108 108),Z2007,Z2007⟩,⟨(R u113 Z2943 113),(R Z7226 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4042 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1412,(R Z5509 u90 90),Z1412,Z1412⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z6817 u68 68),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3216,Z7598,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4779 u8 8) u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1606,Z5762,Z1606,Z1606⟩,⟨(R u49 Z2511 49),Z6970,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3359,(R Z7762 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z878,(R (R Z4867 u8 8) u72 72),Z878,Z878⟩,⟨Z1845,Z6075,Z1845,Z1845⟩,⟨(R u49 Z2705 49),(R Z7122 u74 74),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3645⟩,⟨⟨(R u24 (R (R Z1203 u8 8) u22 22) 24),Z5153,(R u24 (R (R Z1203 u8 8) u22 22) 24),(R u24 (R (R Z1203 u8 8) u22 22) 24)⟩,⟨Z2036,(R Z6667 u118 118),Z2036,Z2036⟩,⟨(R u106 Z2994 106),(R Z7253 u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3842,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1236,(R Z5163 u102 102),Z1236,Z1236⟩,⟨Z2047,(R Z6695 u118 118),Z2047,Z2047⟩,⟨(R Z3013 u90 90),(R (R Z7263 u82 82) u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z256,Z4152,Z256,Z256⟩,⟨(R u76 Z1428 76),(R (R Z5523 u90 90) u102 102),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2319,(R (R Z6824 u68 68) u108 108),Z2319,Z2319⟩,⟨(R Z3227 u118 118),Z7605,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4799 u8 8) u72 72) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1653 u88 88),Z5779,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2525 113),(R Z6996 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3378,(R Z7774 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R Z889 u22 22),(R (R (R Z4873 u8 8) u72 72) u102 102),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1871,Z6099,Z1871,Z1871⟩,⟨(R u113 Z2739 113),(R Z7129 u74 74),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3876,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1294,(R Z5223 u90 90),Z1294,Z1294⟩,⟨(R Z2104 u42 42),(R (R Z6736 u68 68) u74 74),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3063 127),(R (R Z7286 u82 82) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4456,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1478,(R (R Z5554 u90 90) u102 102),Z1478,Z1478⟩,⟨Z2352,(R Z6847 u68 68),Z2352,Z2352⟩,⟨(R u127 Z3254 127),(R Z7632 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z718 u74 74),(R (R (R Z4816 u8 8) u72 72) u90 90),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1735,(R Z5815 u102 102),Z1735,Z1735⟩,⟨(R u49 Z2546 49),Z7018,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3496,(R (R Z7810 u108 108) u118 118),Z3496,Z3496⟩⟩,⟨⟨Z967,(R (R Z4896 u8 8) u72 72),Z967,Z967⟩,⟨Z1928,(R Z6207 u82 82),Z1928,Z1928⟩,⟨(R u63 Z2815 63),(R (R Z7163 u74 74) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3692⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u74 74) u82 82),(R (R Z3992 u8 8) u72 72),(R (R (R Z87 u68 68) u74 74) u82 82),(R (R (R Z87 u68 68) u74 74) u82 82)⟩,⟨Z1343,Z5263,Z1343,Z1343⟩,⟨(R u106 Z2179 106),(R (R Z6756 u68 68) u82 82),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3124,(R Z7368 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R Z480 u12 12),Z4688,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1504,(R Z5654 u102 102),Z1504,Z1504⟩,⟨(R u106 Z2387 106),(R (R Z6869 u68 68) u108 108),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3273 63),(R Z7692 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4836 u8 8) u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1787,Z5868,Z1787,Z1787⟩,⟨(R u113 Z2633 113),(R (R (R Z7048 u74 74) u82 82) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3574⟩,⟨⟨(R Z1048 u22 22),(R Z5088 u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1944,Z6539,Z1944,Z1944⟩,⟨(R u24 Z2875 24),(R Z7201 u82 82),(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3730⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R (R Z4018 u8 8) u72 72),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1392,(R Z5419 u90 90),Z1392,Z1392⟩,⟨(R Z2238 u108 108),(R (R Z6791 u68 68) u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3182,Z7581,Z3182,Z3182⟩⟩,⟨⟨(R u76 (R (R Z612 u68 68) u74 74) 76),(R (R Z4766 u8 8) u72 72),(R u76 (R (R Z612 u68 68) u74 74) 76),(R u76 (R (R Z612 u68 68) u74 74) 76)⟩,⟨Z1542,Z5739,Z1542,Z1542⟩,⟨Z2478,(R Z6904 u82 82),Z2478,Z2478⟩,⟨Z3320,Z7744,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4855 u8 8) u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1820,(R (R Z6011 u68 68) u108 108),Z1820,Z1820⟩,⟨(R u116 Z2690 116),(R Z7100 u74 74),(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3618⟩,⟨⟨Z1167,Z5137,Z1167,Z1167⟩,⟨Z2019,(R Z6611 u108 108),Z2019,Z2019⟩,⟨(R u113 Z2955 113),(R Z7238 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1260,Z5169,Z1260,Z1260⟩,⟨(R Z2054 u8 8),(R (R Z6714 u68 68) u82 82),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u63 Z3025 63),(R Z7268 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z273 u8 8) u22 22),(R Z4220 u102 102),(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,⟨Z1438,(R Z5532 u90 90),Z1438,Z1438⟩,⟨Z2330,(R Z6831 u68 68),Z2330,Z2330⟩,⟨(R u63 Z3233 63),Z7611,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z682,(R (R Z4803 u8 8) u72 72),Z682,Z682⟩,⟨Z1659,Z5785,Z1659,Z1659⟩,⟨(R u113 Z2529 113),Z7001,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3418,(R Z7780 u118 118),Z3418,Z3418⟩⟩,⟨⟨Z936,(R (R Z4878 u8 8) u72 72),Z936,Z936⟩,⟨Z1894,(R Z6131 u74 74),Z1894,Z1894⟩,⟨(R Z2750 u118 118),(R Z7136 u74 74),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3666⟩⟩,⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨Z1298,(R Z5227 u90 90),Z1298,Z1298⟩,⟨(R u106 Z2110 106),(R (R Z6740 u68 68) u74 74),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3092 u52 52),Z7321,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u1 Z414 1),Z4568,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1483,(R Z5576 u90 90),Z1483,Z1483⟩,⟨Z2362,(R Z6852 u68 68),Z2362,Z2362⟩,⟨(R u127 Z3260 127),(R Z7647 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4821 u8 8) u72 72) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u106 Z1753 106),Z5828,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2550 49),(R (R Z7029 u108 108) u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3517,(R (R Z7825 u108 108) u118 118),Z3517,Z3517⟩⟩,⟨⟨Z973,(R (R Z4900 u8 8) u72 72),Z973,Z973⟩,⟨Z1932,(R Z6231 u82 82),Z1932,Z1932⟩,⟨(R u127 Z2837 127),(R (R Z7172 u74 74) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z3996 u8 8) u72 72) u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1363,(R Z5277 u102 102),Z1363,Z1363⟩,⟨(R u106 (R Z2187 u74 74) 106),(R (R (R Z6762 u68 68) u82 82) u118 118),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u63 Z3140 63),(R Z7381 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4720,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1512,Z5668,Z1512,Z1512⟩,⟨Z2401,(R (R Z6877 u68 68) u108 108),Z2401,Z2401⟩,⟨(R u127 Z3293 127),(R Z7700 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4840 u8 8) u72 72) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1796,(R Z5955 u68 68),Z1796,Z1796⟩,⟨(R u116 Z2678 116),(R Z7060 u74 74),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3585⟩,⟨⟨(R u86 Z1057 86),(R Z5104 u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1989,Z6555,Z1989,Z1989⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7218 u82 82),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4030 u8 8) u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1398,(R Z5427 u90 90),Z1398,Z1398⟩,⟨Z2248,(R Z6809 u68 68),Z2248,Z2248⟩,⟨Z3200,Z7589,Z3200,Z3200⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R Z4771 u8 8) u72 72),(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5748,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2501 u108 108),(R Z6911 u82 82),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3327,Z7750,Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4859 u8 8) u72 72) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1827,(R Z6027 u68 68),Z1827,Z1827⟩,⟨(R u116 Z2694 116),(R Z7107 u74 74),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3633⟩,⟨⟨(R Z1179 u88 88),Z5144,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2028,Z6631,Z2028,Z2028⟩,⟨Z2965,(R (R Z7243 u82 82) u108 108),Z2965,Z2965⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1282 u90 90),Z5186,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2073,(R Z6724 u68 68),Z2073,Z2073⟩,⟨(R u127 Z3045 127),(R (R Z7273 u82 82) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z300,(R Z4316 u90 90),Z300,Z300⟩,⟨Z1447,(R Z5538 u90 90),Z1447,Z1447⟩,⟨Z2342,(R Z6835 u68 68),Z2342,Z2342⟩,⟨(R u63 Z3239 63),Z7617,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z694,(R (R Z4808 u8 8) u72 72),Z694,Z694⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5803 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2533 113),Z7009,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3456,(R (R Z7789 u108 108) u118 118),Z3456,Z3456⟩⟩,⟨⟨Z948,(R (R Z4882 u8 8) u72 72),Z948,Z948⟩,⟨Z1912,(R Z6147 u74 74),Z1912,Z1912⟩,⟨Z2767,(R Z7145 u74 74),Z2767,Z2767⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1302,Z5237,Z1302,Z1302⟩,⟨(R u106 Z2116 106),(R (R Z6747 u68 68) u74 74),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3096 u52 52),Z7343,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u65 Z446 65),Z4588,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1494,(R Z5599 u102 102),Z1494,Z1494⟩,⟨(R Z2369 u42 42),(R (R Z6858 u68 68) u108 108),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3265 63),Z7667,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4825 u8 8) u72 72) u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1770,Z5834,Z1770,Z1770⟩,⟨(R u113 Z2575 113),(R (R Z7038 u74 74) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3525,(R Z7832 u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u24 Z982 24),(R Z5059 u90 90),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1936,Z6323,Z1936,Z1936⟩,⟨(R u127 Z2847 127),(R Z7181 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4004 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1370,(R Z5284 u102 102),Z1370,Z1370⟩,⟨Z2193,(R Z6771 u68 68),Z2193,Z2193⟩,⟨(R u127 Z3154 127),Z7422,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4756 u8 8) u72 72),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1525 u22 22),(R Z5719 u102 102),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6890 u74 74),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3297 127),(R Z7732 u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4846 u8 8) u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1808,(R (R Z5962 u68 68) u82 82),Z1808,Z1808⟩,⟨(R u116 Z2682 116),(R Z7069 u74 74),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3595⟩,⟨⟨(R u86 Z1110 86),(R Z5109 u90 90),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2003,Z6575,Z2003,Z2003⟩,⟨(R u49 Z2927 49),(R (R Z7222 u82 82) u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4036 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1405,(R Z5477 u102 102),Z1405,Z1405⟩,⟨(R (R Z2264 u12 12) u42 42),(R (R Z6813 u68 68) u108 108),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3210,Z7593,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4775 u8 8) u72 72) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5756 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2505 u108 108),(R Z6916 u82 82),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3352,(R Z7757 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4864 u8 8) u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1836,Z6063,Z1836,Z1836⟩,⟨(R u116 Z2698 116),(R Z7119 u74 74),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3641⟩,⟨⟨(R u24 Z1189 24),Z5149,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2032,Z6651,Z2032,Z2032⟩,⟨(R Z2989 u42 42),(R Z7249 u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1287,Z5190,Z1287,Z1287⟩,⟨(R Z2081 u72 72),(R (R (R Z6731 u68 68) u74 74) u82 82),(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u127 Z3056 127),(R (R Z7281 u82 82) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4392 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1468,(R Z5545 u90 90),Z1468,Z1468⟩,⟨Z2347,(R Z6840 u68 68),Z2347,Z2347⟩,⟨(R u127 Z3249 127),(R Z7623 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z711,(R (R Z4812 u8 8) u72 72),Z711,Z711⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5810 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2537 113),(R Z7014 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3489,Z7799,Z3489,Z3489⟩⟩,⟨⟨Z961,(R (R Z4892 u8 8) u72 72),Z961,Z961⟩,⟨(R Z1920 u102 102),(R Z6167 u74 74),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2778 u22 22),(R (R Z7153 u74 74) u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3980 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1306,Z5254,Z1306,Z1306⟩,⟨Z2135,(R (R Z6752 u68 68) u82 82),Z2135,Z2135⟩,⟨(R u116 Z3108 116),Z7355,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u65 Z452 65),Z4634,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1499,(R Z5623 u102 102),Z1499,Z1499⟩,⟨Z2378,(R (R Z6864 u68 68) u108 108),Z2378,Z2378⟩,⟨(R u63 Z3269 63),(R Z7683 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4830 u8 8) u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1782,Z5863,Z1782,Z1782⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R Z7043 u74 74) u82 82),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3551⟩,⟨⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z5068,(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z1940,Z6491,Z1940,Z1940⟩,⟨Z2855,(R Z7187 u82 82),Z2855,Z2855⟩,Z3724⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R Z4010 u8 8) u72 72),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1382,Z5303,Z1382,Z1382⟩,⟨Z2230,(R Z6778 u68 68),Z2230,Z2230⟩,⟨(R u127 Z3165 127),Z7473,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4760 u8 8) u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u86 Z1534 86),(R Z5723 u102 102),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6895 u74 74),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3316,(R Z7739 u118 118),Z3316,Z3316⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4850 u8 8) u72 72) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1815,(R Z5995 u68 68),Z1815,Z1815⟩,⟨(R u116 Z2686 116),(R Z7096 u74 74),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3614⟩,⟨⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),Z5127,(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2009,Z6587,Z2009,Z2009⟩,⟨(R u113 Z2946 113),(R Z7227 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4044 u8 8) u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1416,(R Z5510 u90 90),Z1416,Z1416⟩,⟨Z2295,(R Z6818 u68 68),Z2295,Z2295⟩,⟨Z3219,Z7599,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4780 u8 8) u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u24 Z1617 24),Z5763,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2514 49),Z6992,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3372,(R Z7764 u118 118),Z3372,Z3372⟩⟩,⟨⟨(R Z885 u22 22),(R (R (R Z4868 u8 8) u72 72) u102 102),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u116 Z1847 116),Z6079,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u49 Z2706 49),(R (R Z7123 u74 74) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3647⟩,⟨⟨(R u24 (R Z1204 u22 22) 24),(R Z5157 u102 102),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2038,Z6671,Z2038,Z2038⟩,⟨(R u106 Z2997 106),(R (R Z7255 u82 82) u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3847,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1238,(R Z5164 u102 102),Z1238,Z1238⟩,⟨Z2051,Z6699,Z2051,Z2051⟩,⟨Z3018,(R Z7264 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z4168,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1429,(R Z5526 u90 90),Z1429,Z1429⟩,⟨Z2326,(R Z6828 u68 68),Z2326,Z2326⟩,⟨(R Z3228 u118 118),Z7606,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4800 u8 8) u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1654 u88 88),Z5781,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2526 113),Z6997,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3380,Z7776,Z3380,Z3380⟩⟩,⟨⟨Z917,(R (R (R Z4874 u8 8) u72 72) u102 102),Z917,Z917⟩,⟨Z1873,(R (R Z6103 u74 74) u82 82),Z1873,Z1873⟩,⟨(R u113 Z2743 113),(R Z7130 u74 74),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3877,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1295,(R Z5224 u90 90),Z1295,Z1295⟩,⟨(R Z2105 u42 42),(R (R Z6737 u68 68) u74 74),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3068,(R (R Z7288 u82 82) u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z346 79),Z4516,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1479,(R (R Z5555 u90 90) u102 102),Z1479,Z1479⟩,⟨Z2356,(R Z6848 u68 68),Z2356,Z2356⟩,⟨(R u127 Z3256 127),Z7642,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z719 u74 74),(R (R (R (R Z4817 u8 8) u72 72) u90 90) u102 102),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1736 u42 42),(R Z5816 u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2547 49),(R Z7020 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3498,(R Z7813 u118 118),Z3498,Z3498⟩⟩,⟨⟨Z969,(R (R Z4897 u8 8) u72 72),Z969,Z969⟩,⟨Z1929,(R Z6211 u82 82),Z1929,Z1929⟩,⟨(R u63 Z2824 63),(R (R Z7166 u74 74) u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3694⟩⟩,⟨⟨⟨Z88,(R (R (R Z3993 u8 8) u72 72) u90 90),Z88,Z88⟩,⟨Z1355,Z5266,Z1355,Z1355⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R Z6757 u68 68) u82 82),(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨(R u63 Z3125 63),Z7370,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4696,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1506,Z5659,Z1506,Z1506⟩,⟨Z2390,(R Z6873 u68 68),Z2390,Z2390⟩,⟨(R u63 Z3274 63),(R Z7695 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4837 u8 8) u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1788,Z5869,Z1788,Z1788⟩,⟨(R u113 Z2634 113),(R (R (R Z7051 u74 74) u82 82) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3575⟩,⟨⟨(R u86 Z1051 86),Z5098,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1950,Z6543,Z1950,Z1950⟩,⟨(R Z2880 u52 52),(R Z7215 u82 82),(R Z2880 u52 52),(R Z2880 u52 52)⟩,Z3732⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R (R Z4020 u8 8) u72 72),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1393,(R Z5420 u90 90),Z1393,Z1393⟩,⟨(R Z2240 u108 108),(R Z6792 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3187,(R Z7583 u108 108),Z3187,Z3187⟩⟩,⟨⟨(R (R u76 (R (R Z613 u68 68) u74 74) 76) u108 108),(R (R Z4767 u8 8) u72 72),(R (R u76 (R (R Z613 u68 68) u74 74) 76) u108 108),(R (R u76 (R (R Z613 u68 68) u74 74) 76) u108 108)⟩,⟨(R u86 Z1546 86),Z5741,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2479,(R Z6907 u82 82),Z2479,Z2479⟩,⟨Z3324,(R Z7746 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z4856 u8 8) u72 72),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1822,(R Z6015 u68 68),Z1822,Z1822⟩,⟨(R u116 Z2691 116),(R (R Z7102 u74 74) u108 108),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3619⟩,⟨⟨Z1168,Z5138,Z1168,Z1168⟩,⟨Z2024,Z6615,Z2024,Z2024⟩,⟨(R u113 Z2956 113),(R Z7239 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1273,Z5171,Z1273,Z1273⟩,⟨Z2061,(R Z6721 u68 68),Z2061,Z2061⟩,⟨(R u63 Z3035 63),(R (R Z7270 u82 82) u118 118),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u86 Z281 86),Z4224,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u76 Z1439 76),(R (R Z5533 u90 90) u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2338,(R Z6832 u68 68),Z2338,Z2338⟩,⟨(R u63 Z3235 63),Z7612,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z688,(R (R (R Z4804 u8 8) u72 72) u102 102),Z688,Z688⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5790 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2530 113),Z7002,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3420,Z7781,Z3420,Z3420⟩⟩,⟨⟨Z938,(R (R Z4879 u8 8) u72 72),Z938,Z938⟩,⟨Z1896,(R Z6135 u74 74),Z1896,Z1896⟩,⟨Z2761,(R Z7138 u74 74),Z2761,Z2761⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1299,(R Z5229 u90 90),Z1299,Z1299⟩,⟨(R u106 Z2112 106),(R (R Z6741 u68 68) u74 74),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z3093 u52 52),Z7322,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u1 Z415 1),Z4574,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1491,(R Z5577 u90 90),Z1491,Z1491⟩,⟨Z2363,(R (R Z6854 u68 68) u118 118),Z2363,Z2363⟩,⟨(R u127 Z3261 127),Z7653,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4822 u8 8) u72 72) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u106 Z1758 106),Z5829,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2551 49),(R Z7032 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3519,(R Z7826 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u24 Z975 24),(R (R Z4901 u8 8) u72 72),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1933,Z6255,Z1933,Z1933⟩,⟨(R u127 Z2840 127),(R Z7177 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3701⟩⟩,⟨⟨⟨Z113,(R (R Z3998 u8 8) u72 72),Z113,Z113⟩,⟨Z1364,(R Z5281 u102 102),Z1364,Z1364⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R Z6763 u68 68) u82 82),(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨(R u127 Z3151 127),(R (R Z7390 u108 108) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4751 u8 8) u72 72),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1513,Z5700,Z1513,Z1513⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6883 u68 68) u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3294 127),(R Z7713 u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4841 u8 8) u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1797,(R (R Z5957 u68 68) u74 74),Z1797,Z1797⟩,⟨(R u116 Z2679 116),(R Z7061 u74 74),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3589⟩,⟨⟨(R u86 Z1058 86),(R Z5105 u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1998,(R Z6563 u118 118),Z1998,Z1998⟩,⟨Z2912,(R Z7219 u82 82),Z2912,Z2912⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4032 u8 8) u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1399,Z5439,Z1399,Z1399⟩,⟨Z2250,(R Z6810 u68 68),Z2250,Z2250⟩,⟨Z3201,Z7590,Z3201,Z3201⟩⟩,⟨⟨(R (R u76 (R (R Z617 u68 68) u74 74) 76) u108 108),(R (R Z4772 u8 8) u72 72),(R (R u76 (R (R Z617 u68 68) u74 74) 76) u108 108),(R (R u76 (R (R Z617 u68 68) u74 74) 76) u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5749,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2502 u108 108),(R (R Z6912 u82 82) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3342,(R Z7752 u118 118),Z3342,Z3342⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4860 u8 8) u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1829,(R Z6028 u68 68),Z1829,Z1829⟩,⟨(R u116 Z2695 116),(R Z7111 u74 74),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3635⟩,⟨⟨(R Z1180 u88 88),Z5146,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2029,(R Z6635 u108 108),Z2029,Z2029⟩,⟨Z2966,(R (R Z7246 u82 82) u118 118),Z2966,Z2966⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1283 u90 90),Z5187,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2078 u72 72) u102 102),(R (R Z6726 u68 68) u108 108),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u127 Z3049 127),(R Z7274 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4372 u90 90),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1452,(R Z5541 u90 90),Z1452,Z1452⟩,⟨Z2343,(R (R Z6837 u68 68) u118 118),Z2343,Z2343⟩,⟨(R u63 Z3242 63),(R Z7618 u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z695,(R (R Z4809 u8 8) u72 72),Z695,Z695⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5806 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2534 113),Z7010,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3458,(R Z7790 u108 108),Z3458,Z3458⟩⟩,⟨⟨Z950,(R (R Z4889 u8 8) u72 72),Z950,Z950⟩,⟨Z1917,(R (R Z6151 u74 74) u108 108),Z1917,Z1917⟩,⟨(R Z2775 u22 22),(R (R Z7150 u74 74) u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1303,(R Z5238 u102 102),Z1303,Z1303⟩,⟨(R u106 Z2119 106),(R (R Z6748 u68 68) u82 82),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z3097 u52 52),Z7346,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4592 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1495,Z5604,Z1495,Z1495⟩,⟨(R Z2370 u42 42),(R (R Z6861 u68 68) u118 118),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3266 63),(R Z7668 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4827 u8 8) u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1771,Z5835,Z1771,Z1771⟩,⟨Z2594,(R (R Z7040 u74 74) u82 82),Z2594,Z2594⟩,⟨Z3546,(R Z7842 u118 118),Z3546,Z3546⟩⟩,⟨⟨Z984,Z5061,Z984,Z984⟩,⟨Z1937,Z6411,Z1937,Z1937⟩,⟨(R u127 Z2849 127),(R (R Z7183 u82 82) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4005 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1371,Z5287,Z1371,Z1371⟩,⟨Z2212,(R Z6772 u68 68),Z2212,Z2212⟩,⟨(R u127 Z3162 127),Z7437,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4757 u8 8) u72 72),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u86 Z1528 86),(R Z5720 u102 102),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6891 u74 74),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3298 127),Z7733,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4847 u8 8) u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1812,(R (R Z5963 u68 68) u82 82),Z1812,Z1812⟩,⟨(R u116 Z2683 116),(R Z7075 u74 74),(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3596⟩,⟨⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z5110 u90 90),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2004,Z6579,Z2004,Z2004⟩,⟨(R u49 Z2932 49),(R Z7223 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4038 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1407,Z5504,Z1407,Z1407⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z6814 u68 68),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3213,(R Z7595 u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4776 u8 8) u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5759 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2509 49),Z6919,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3353,(R Z7759 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4865 u8 8) u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1839 u52 52),Z6067,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2699 116),(R Z7120 u74 74),(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3642⟩,⟨⟨(R u24 Z1191 24),Z5151,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2033,(R Z6655 u108 108),Z2033,Z2033⟩,⟨(R Z2990 u42 42),(R Z7250 u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1291,(R Z5208 u90 90),Z1291,Z1291⟩,⟨(R (R Z2082 u72 72) u102 102),(R (R Z6732 u68 68) u74 74),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u127 Z3057 127),(R Z7282 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4400 u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1469,(R Z5546 u90 90),Z1469,Z1469⟩,⟨Z2348,(R Z6841 u68 68),Z2348,Z2348⟩,⟨(R u127 Z3250 127),(R Z7626 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z712,(R (R (R Z4813 u8 8) u72 72) u90 90),Z712,Z712⟩,⟨Z1712,(R Z5812 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2538 113),Z7015,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3491,(R Z7801 u118 118),Z3491,Z3491⟩⟩,⟨⟨Z964,(R (R Z4893 u8 8) u72 72),Z964,Z964⟩,⟨(R Z1922 u102 102),(R Z6175 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2779 u22 22),(R Z7154 u74 74),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3982 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1307,Z5257,Z1307,Z1307⟩,⟨(R u106 Z2167 106),(R (R Z6753 u68 68) u82 82),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u116 Z3112 116),(R Z7357 u108 108),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R Z455 u74 74),Z4636,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1500,Z5639,Z1500,Z1500⟩,⟨(R u106 Z2380 106),(R Z6865 u68 68),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3270 63),Z7688,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4832 u8 8) u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1784,Z5864,Z1784,Z1784⟩,⟨(R u116 (R u113 Z2623 113) 116),(R (R Z7044 u74 74) u82 82),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3553⟩,⟨⟨Z1023,Z5069,Z1023,Z1023⟩,⟨Z1941,Z6495,Z1941,Z1941⟩,⟨Z2859,(R Z7189 u82 82),Z2859,Z2859⟩,Z3725⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4012 u8 8) u72 72),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1387,Z5306,Z1387,Z1387⟩,⟨Z2235,(R Z6784 u68 68),Z2235,Z2235⟩,⟨(R u127 Z3166 127),Z7568,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4762 u8 8) u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u86 Z1535 86),(R Z5724 u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2454,(R (R Z6899 u74 74) u118 118),Z2454,Z2454⟩,⟨Z3317,Z7741,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4851 u8 8) u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1817,(R Z5999 u68 68),Z1817,Z1817⟩,⟨(R u116 Z2687 116),(R Z7097 u74 74),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3615⟩,⟨⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z5128,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2010,(R Z6595 u118 118),Z2010,Z2010⟩,⟨(R u113 Z2947 113),(R Z7231 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4045 u8 8) u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1425,(R Z5515 u90 90),Z1425,Z1425⟩,⟨Z2300,(R Z6819 u68 68),Z2300,Z2300⟩,⟨Z3222,(R Z7600 u108 108),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4781 u8 8) u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1629,Z5764,Z1629,Z1629⟩,⟨(R u49 Z2515 49),Z6993,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3373,(R Z7768 u118 118),Z3373,Z3373⟩⟩,⟨⟨(R Z886 u22 22),(R (R (R Z4870 u8 8) u72 72) u102 102),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u116 Z1850 116),(R Z6083 u108 108),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u49 Z2707 49),(R (R Z7126 u74 74) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3649⟩,⟨⟨(R u24 (R (R Z1206 u8 8) u22 22) 24),(R Z5159 u102 102),(R u24 (R (R Z1206 u8 8) u22 22) 24),(R u24 (R (R Z1206 u8 8) u22 22) 24)⟩,⟨Z2041,(R Z6675 u108 108),Z2041,Z2041⟩,⟨(R u106 Z3003 106),(R Z7256 u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27769 ok27769)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s24603 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131955086876784) (lf 57349) (lf 57349)) (node (lf 6863008549520194945170) (lf 1008926176989413466) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8389369885) (lf 14496292944) (lf 8389369885) (lf 8389369885)) (node (lf 17249050865) (lf 127550328799274) (lf 17249050865) (lf 17249050865))) (node (node (lf 1206980094371930116) (lf 8043591149838238384156) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1135012671697354908) (lf 134155384815628) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 7852630117) (lf 1098969576328445964) (lf 7852630117) (lf 7852630117)) (node (lf 3359035) (lf 945863681135755332) (lf 3359035) (lf 3359035))) (node (node (lf 18790662164) (lf 1080977167783411752) (lf 18790662164) (lf 18790662164)) (node (lf 1044953874296258756) (lf 105014500868134) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040714415) (lf 101165002752020) (lf 16040714415) (lf 16040714415)) (lf 3342691)) (node (node (lf 10805813393) (lf 963882482657837110) (lf 10805813393) (lf 10805813393)) (node (lf 1089988771729391762) (lf 14966784080) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17248755897) (lf 945863679390810148) (lf 17248755897) (lf 17248755897)) (lf 117658683621416))) (node (node (node (lf 1597575) (lf 1135030262339436640) (lf 1597575) (lf 1597575)) (node (lf 134702322573461) (lf 8265123247394833252438) (lf 134702322573461) (lf 134702322573461)) (node (lf 1135030266232406172) (lf 1044957723190165586) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3178765) (lf 97863783284786) (lf 3178765) (lf 3178765))) (node (node (lf 7600842263877932630150) (lf 963882480913006620) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 581699) (lf 105013293219860) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 115454224498700) (lf 15638257863) (lf 15638257863)) (node (lf 3211591) (lf 111057922818122) (lf 3211591) (lf 3211591))) (node (node (lf 15944730714125) (lf 8265042160611307880494) (lf 15944730714125) (lf 15944730714125)) (node (lf 8634058124478226456770) (lf 105014501408806) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7718199347) (lf 81371108868116) (lf 7718199347) (lf 7718199347)) (lf 3449251)) (node (node (lf 10773348927599102173218) (lf 927853686309896256) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 12618104422856248672278) (lf 891820484734795844) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846315739) (lf 134148203872292) (lf 16846315739) (lf 16846315739)) (lf 981880387217866798))) (node (node (node (lf 13221666949) (lf 7600959357463881646096) (lf 13221666949) (lf 13221666949)) (node (lf 9076653869361651925158) (lf 134153237332063) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 141302345474265) (lf 134155385634932) (lf 141302345474265) (lf 141302345474265)) (node (lf 3522841) (lf 1044943977549987910) (lf 3522841) (lf 3522841))) (node (node (lf 14161191059) (lf 112161863352360) (lf 14161191059) (lf 14161191059)) (node (lf 1630279) (lf 1099000914557960212) (lf 1630279) (lf 1630279)) (node (lf 16175145191) (lf 118757188206612) (lf 16175145191) (lf 16175145191)) (node (lf 3260753) (lf 9003056058540317540434) (lf 3260753) (lf 3260753))) (node (node (lf 778273) (lf 8043681235024925491252) (lf 778273) (lf 778273)) (node (lf 113813078204559) (lf 14967046186) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980549875) (lf 101166210138148) (lf 16980549875) (lf 16980549875)) (lf 864780748316999696)) (node (node (lf 162734700568614) (lf 8855419045659984740416) (lf 162734700568614) (lf 162734700568614)) (node (lf 15101272279) (lf 122608700719172) (lf 15101272279) (lf 15101272279)) (node (lf 1153060609606975708) (lf 891813892429758502) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 927841589735833654))) (node (node (node (lf 109960827551876) (lf 8265105194513416765456) (lf 109960827551876) (lf 109960827551876)) (node (lf 16845856923) (lf 108858027065356) (lf 16845856923) (lf 16845856923)) (node (lf 1876163) (lf 882786895388639244) (lf 1876163) (lf 1876163)) (node (lf 3162411) (lf 134154915610740) (lf 3162411) (lf 3162411))) (node (node (lf 810733704834072708) (lf 963875879145439272) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8486466157489704943750) (lf 6375997476) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639371844329750628) (lf 1098959680723828756) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3440987)) (node (node (lf 1564823) (lf 8265123228703135580212) (lf 1564823) (lf 1564823)) (node (lf 12396716473473078771784) (lf 122610043469874) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16577781943) (lf 909824986230177828) (lf 16577781943) (lf 16577781943)) (lf 112161126055964)) (node (node (lf 16174669969) (lf 8855401035659521736776) (lf 16174669969) (lf 16174669969)) (node (lf 138003407790235) (lf 1098987168514957382) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056415) (lf 990910676418134054) (lf 2056415) (lf 2056415)) (lf 1008911880586788928)))) (node (node (node (node (lf 90119) (lf 1008919579315667022) (lf 90119) (lf 90119)) (node (lf 1482805) (lf 1135030265090900064) (lf 1482805) (lf 1482805)) (node (lf 123709890977949) (lf 127556167467088) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105537) (lf 120960775323690) (lf 2105537) (lf 2105537))) (node (node (lf 5301739535) (lf 918839887569354780) (lf 5301739535) (lf 5301739535)) (node (lf 516143) (lf 1004393986301149204) (lf 516143) (lf 516143)) (node (lf 7852564517) (lf 107764488110092) (lf 7852564517) (lf 7852564517)) (node (lf 3408193) (lf 118760410021956) (lf 3408193) (lf 3408193))) (node (node (lf 3959660571) (lf 1080983764853276712) (lf 3959660571) (lf 3959660571)) (node (lf 12175328513094792527882) (lf 105015709843494) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 70926084186217) (lf 972885281584218132) (lf 70926084186217) (lf 70926084186217)) (lf 3195245)) (node (node (lf 15101075617) (lf 9298122883533751631926) (lf 15101075617) (lf 15101075617)) (node (lf 7852499027) (lf 14497022047) (lf 7852499027) (lf 7852499027)) (node (lf 1153056760913395896) (lf 1098986069003108388) (lf 1153056760913395896) (lf 1153056760913395896)) (lf 123156241842216))) (node (node (node (lf 1335443) (lf 112159850037264) (lf 1335443) (lf 1335443)) (node (lf 16443154581) (lf 9298167937122211463254) (lf 16443154581) (lf 16443154581)) (node (lf 778327) (lf 1099000918718709842) (lf 778327) (lf 778327)) (node (lf 3326221) (lf 1098997068280528946) (lf 3326221) (lf 3326221))) (node (node (lf 1225023081257508878) (lf 1135019266753396764) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 1630403) (lf 1004418175557320724) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 7248412684) (lf 16577781959) (lf 16577781959)) (node (lf 3195211) (lf 115455969345616) (lf 3195211) (lf 3195211))) (node (node (lf 10477894764999764770828) (lf 8265105211006091182126) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8634058124478159274122) (lf 1099000915765919782) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662515) (lf 8560235087493820203028) (lf 16443662515) (lf 16443662515)) (lf 3416479)) (node (node (lf 1368103) (lf 1080976073640771648) (lf 1368103) (lf 1368103)) (node (lf 135804250415303) (lf 122608700489796) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846119099) (lf 127557845188644) (lf 16846119099) (lf 16846119099)) (lf 1080971124630487086))) (node (node (node (lf 1237127) (lf 8855337954478412857360) (lf 1237127) (lf 1237127)) (node (lf 106115288719541) (lf 12818087948) (lf 106115288719541) (lf 106115288719541)) (node (lf 9445746397716005191840) (lf 1098999263142862940) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3522845) (lf 14497022032) (lf 3522845) (lf 3522845))) (node (node (lf 14161240211) (lf 1080962874132037672) (lf 14161240211) (lf 14161240211)) (node (lf 98531217785703672605851654) (lf 122607492284452) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175145161) (lf 747678904822841364) (lf 16175145161) (lf 16175145161)) (lf 3227987)) (node (node (lf 778263) (lf 963882482523619380) (lf 778263) (lf 778263)) (node (lf 1071978770998050958) (lf 14966161450) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980549813) (lf 990883183660941348) (lf 16980549813) (lf 16980549813)) (lf 963877532305375248)) (node (node (lf 1433647) (lf 927853686846767176) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 909835982755938374) (lf 1794139) (lf 1794139)) (node (lf 1056831) (lf 101166210711590) (lf 1056831) (lf 1056831)) (lf 1008906383028650038))) (node (node (node (lf 1138699) (lf 810733698323644444) (lf 1138699) (lf 1138699)) (node (lf 1532085) (lf 6375997452) (lf 1532085) (lf 1532085)) (node (lf 1892547) (lf 1098959680723648524) (lf 1892547) (lf 1892547)) (node (lf 3359023) (lf 1099005864776204392) (lf 3359023) (lf 3359023))) (node (node (lf 712727) (lf 112163608395816) (lf 712727) (lf 712727)) (node (lf 57729796874311) (lf 14497079332) (lf 57729796874311) (lf 57729796874311)) (node (lf 1957999) (lf 801722102901522452) (lf 1957999) (lf 1957999)) (lf 3293533)) (node (node (lf 8191210140627507527822) (lf 9298167918430513791028) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12396716473473078722576) (lf 122607492759602) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16577896633) (lf 97863783039012) (lf 16577896633) (lf 16577896633)) (lf 981874339434151964)) (node (node (lf 16174817425) (lf 9298140907827865796680) (lf 16174817425) (lf 16174817425)) (node (lf 9224371956933029609626) (lf 1004418179181199434) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023615) (lf 108863999754282) (lf 2023615) (lf 2023615)) (lf 927851487487967304)))) (node (node (node (node (lf 1106053) (lf 1008923975214694486) (lf 1106053) (lf 1106053)) (node (lf 64324987297813) (lf 8855401038958056620110) (lf 64324987297813) (lf 64324987297813)) (node (lf 139103322218701) (lf 134153237332048) (lf 139103322218701) (lf 139103322218701)) (node (lf 3162371) (lf 118759605289010) (lf 3162371) (lf 3162371))) (node (node (lf 9731956871) (lf 8855301932278463594524) (lf 9731956871) (lf 9731956871)) (node (lf 1564847) (lf 122607895740436) (lf 1564847) (lf 1564847)) (node (lf 16443547845) (lf 120958627840012) (lf 16443547845) (lf 16443547845)) (node (lf 3522881) (lf 1044942872938086468) (lf 3522881) (lf 3522881))) (node (node (lf 14698127515) (lf 1135039055815114792) (lf 14698127515) (lf 14698127515)) (node (lf 129206509478091) (lf 1004411579695415334) (lf 129206509478091) (lf 129206509478091)) (node (lf 13577380161132323242064) (lf 9002893894868871446548) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3342701)) (node (node (lf 319523) (lf 963882482926272570) (lf 319523) (lf 319523)) (node (lf 7852417045) (lf 127556168122472) (lf 7852417045) (lf 7852417045)) (node (lf 2056315) (lf 1098987168514752548) (lf 2056315) (lf 2056315)) (lf 138546787147816))) (node (node (node (lf 1409392645) (lf 7084360451406527102992) (lf 1409392645) (lf 1409392645)) (node (lf 11437512784544503578646) (lf 9298240000213807661152) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827031) (lf 127557845901416) (lf 1827031) (lf 1827031)) (node (lf 3490065) (lf 945863686236028996) (lf 3490065) (lf 3490065))) (node (node (lf 1204243) (lf 8855364982673246896156) (lf 1204243) (lf 1204243)) (node (lf 11953940559313576148996) (lf 990873288258060308) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908841) (lf 134148204101644) (lf 1908841) (lf 1908841)) (node (lf 3342667) (lf 1044956066809086032) (lf 3342667) (lf 3342667))) (node (node (lf 14832345243) (lf 7600923348458071916596) (lf 14832345243) (lf 14832345243)) (node (lf 13758972100) (lf 107758515421226) (lf 13758972100) (lf 13758972100)) (node (lf 16846315699) (lf 118757188796436) (lf 16846315699) (lf 16846315699)) (lf 3539327)) (node (node (lf 88859811120682653817520134) (lf 8265069192104676802624) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 135804116164759) (lf 118760409915460) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329366109) (lf 1099005860212703268) (lf 68727329366109) (lf 68727329366109)) (lf 900827139937992756))) (node (node (node (lf 13355835527) (lf 1008918476381487120) (lf 13355835527) (lf 13355835527)) (node (lf 105565532897460) (lf 122606686879756) (lf 105565532897460) (lf 105565532897460)) (node (lf 876647) (lf 1099005860212703327) (lf 876647) (lf 876647)) (node (lf 3178789) (lf 134152767570000) (lf 3178789) (lf 3178789))) (node (node (lf 3557007381) (lf 112162400288808) (lf 3557007381) (lf 3557007381)) (node (lf 127007486189767) (lf 107758515421220) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742795) (lf 747678907372978196) (lf 7315742795) (lf 7315742795)) (lf 3539285)) (node (node (lf 1319055) (lf 7896134304032744914996) (lf 1319055) (lf 1319055)) (node (lf 44535523123217) (lf 122607895986226) (lf 44535523123217) (lf 44535523123217)) (node (lf 7986667575) (lf 107756703268900) (lf 7986667575) (lf 7986667575)) (lf 1080971122617221136)) (node (node (lf 11745419407) (lf 1080976074177642568) (lf 11745419407) (lf 11745419407)) (node (lf 121510733439179) (lf 1004418178912763974) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138689183988937637950) (lf 972885282792177702) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 1135007172595253302))) (node (node (node (lf 5033517067) (lf 1008892084880736284) (lf 5033517067) (lf 5033517067)) (node (lf 12953493661) (lf 14496292876) (lf 12953493661) (lf 12953493661)) (node (lf 1990851) (lf 107756703219724) (lf 1990851) (lf 1990851)) (node (lf 3162419) (lf 945863679390908484) (lf 3162419) (lf 3162419))) (node (node (lf 14429642899) (lf 1080973869248479272) (lf 14429642899) (lf 14429642899)) (node (lf 13490512069) (lf 122610311200804) (lf 13490512069) (lf 13490512069)) (node (lf 16175194347) (lf 882806691967041556) (lf 16175194347) (lf 16175194347)) (lf 3440993)) (node (node (lf 4362346525) (lf 7896071254737473241142) (lf 4362346525) (lf 4362346525)) (node (lf 7718199315) (lf 122608701341764) (lf 7718199315) (lf 7718199315)) (node (lf 17248985321) (lf 14497021988) (lf 17248985321) (lf 17248985321)) (lf 1134996726765027356)) (node (node (lf 32439150206995) (lf 981897982155374670) (lf 32439150206995) (lf 32439150206995)) (node (lf 68725987057755) (lf 1044946171204460618) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105473) (lf 127555697705002) (lf 2105473) (lf 2105473)) (lf 1008916280780783688)))) (node (node (node (node (lf 1597573) (lf 1008926176385433690) (lf 1597573) (lf 1597573)) (node (lf 101716973740181) (lf 9298140911126400680014) (lf 101716973740181) (lf 101716973740181)) (node (lf 1008927827197264028) (lf 122610043732050) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3285391) (lf 9002893911361545863218) (lf 3285391) (lf 3285391))) (node (node (lf 13892706443) (lf 8043681221830785957916) (lf 13892706443) (lf 13892706443)) (node (lf 1441222253865320480) (lf 891794096455729172) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7047274535) (lf 107757508788236) (lf 7047274535) (lf 7047274535)) (node (lf 3227973) (lf 108858899562566) (lf 3227973) (lf 3227973))) (node (node (lf 14698111115) (lf 918839888777314350) (lf 14698111115) (lf 14698111115)) (node (lf 129206375243915) (lf 118760074952742) (lf 129206375243915) (lf 129206375243915)) (node (lf 140753663541480) (lf 945837291111841812) (lf 140753663541480) (lf 140753663541480)) (lf 3506545)) (node (node (lf 1466531) (lf 8043681241621995257920) (lf 1466531) (lf 1466531)) (node (lf 7852302357) (lf 14966784108) (lf 7852302357) (lf 7852302357)) (node (lf 16980599027) (lf 14496170020) (lf 16980599027) (lf 16980599027)) (lf 837765199141748782))) (node (node (node (lf 4630683653) (lf 8855247882485865283600) (lf 4630683653) (lf 4630683653)) (node (lf 101717107859607) (lf 115461539487826) (lf 101717107859607) (lf 101717107859607)) (node (lf 12986944728738600452128) (lf 14496399455) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3408153) (lf 107764488437828) (lf 3408153) (lf 3408153))) (node (node (lf 82814444134824463330082835) (lf 9298140883638609985564) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1026932878649893058) (lf 1044957719029415956) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 62129453998121) (lf 891794094777729044) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490127) (lf 990910679370924114) (lf 3490127) (lf 3490127))) (node (node (lf 14832345237) (lf 8855301945472603127860) (lf 14832345237) (lf 14832345237)) (node (lf 44535523139655) (lf 12818448426) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727329415221) (lf 9003056024455457079316) (lf 68727329415221) (lf 68727329415221)) (lf 783715955024183312)) (node (node (lf 1035923583015338118) (lf 8265105220901695832128) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9076798002144061571222) (lf 1044942872669577284) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599005) (lf 8117369124431514189862) (lf 16980599005) (lf 16980599005)) (lf 837769597188259894))) (node (node (node (lf 13490069639) (lf 8043708236831480463376) (lf 13490069639) (lf 13490069639)) (node (lf 11585104751532957909018) (lf 107764957872140) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 106994141370981130044981282) (lf 81366276538380) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309861) (lf 1098993770148298834) (lf 3309861) (lf 3309861))) (node (node (lf 810733704834072708) (lf 1080966172666970152) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8486466157489772093634) (lf 122608834625572) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943819) (lf 747678909252026388) (lf 16040943819) (lf 16040943819)) (lf 3473751)) (node (node (lf 1269903) (lf 9298086853637220974644) (lf 1269903) (lf 1269903)) (node (lf 62128917192777) (lf 1004411580500721714) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023607) (lf 134148203560996) (lf 2023607) (lf 2023607)) (lf 810737553593761820)) (node (node (lf 1581231) (lf 8265069196502723313736) (lf 1581231) (lf 1581231)) (node (lf 138003542139035) (lf 1004423676470984774) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105567) (lf 118758396526630) (lf 2105567) (lf 2105567)) (lf 112163071483968))) (node (node (node (lf 9887580933094851559428) (lf 7084360458003596869660) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16980123805) (lf 127550328922124) (lf 16980123805) (lf 16980123805)) (node (lf 7315726437) (lf 134148203511820) (lf 7315726437) (lf 7315726437)) (node (lf 3506485) (lf 1098986069003206724) (lf 3506485) (lf 3506485))) (node (node (lf 963870385950048390) (lf 123158993305640) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 128107668906181) (lf 14966161444) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943823) (lf 945857086750343188) (lf 16040943823) (lf 16040943823)) (lf 3539297)) (node (node (lf 794657) (lf 7600959378354602573878) (lf 794657) (lf 794657)) (node (lf 120410953375891) (lf 111063023214666) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443580601) (lf 134152767569956) (lf 16443580601) (lf 16443580601)) (lf 105564055535656)) (node (node (lf 102816619602099) (lf 981902380201885782) (lf 102816619602099) (lf 102816619602099)) (node (lf 68725718605853) (lf 1099000918181838922) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657969249) (lf 1044942872669356074) (lf 8657969249) (lf 8657969249)) (lf 117661435715670))))) (node (node (node (node (node (lf 90117) (lf 963883580894396494) (lf 90117) (lf 90117)) (node (lf 8929043885775664726162) (lf 1080983771027472474) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12839492374438441861148) (lf 14967046224) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17249050849) (lf 7248412714) (lf 17249050849) (lf 17249050849))) (node (node (lf 1140973579) (lf 8264952078723155656732) (lf 1140973579) (lf 1140973579)) (node (lf 532543) (lf 81370236092436) (lf 532543) (lf 532543)) (node (lf 7315693637) (lf 12348375052) (lf 7315693637) (lf 7315693637)) (node (lf 3506491) (lf 9002956971651933814852) (lf 3506491) (lf 3506491))) (node (node (lf 18790744086) (lf 1008923970718318632) (lf 18790744086) (lf 18790744086)) (node (lf 1663051) (lf 122606686912550) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 1098979474081218580) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3211625)) (node (node (lf 15100813469) (lf 8265069186607118663734) (lf 15100813469) (lf 15100813469)) (node (lf 1089990970752647314) (lf 115461069725778) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 15638143161) (lf 118760409694244) (lf 15638143161) (lf 15638143161)) (lf 117660831105064))) (node (node (node (lf 1204363) (lf 1135030264486920288) (lf 1204363) (lf 1204363)) (node (lf 12416622741) (lf 8855419057754612645974) (lf 12416622741) (lf 12416622741)) (node (lf 1826911) (lf 115455969452114) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 1098976173398556722) (lf 3195149) (lf 3195149))) (node (node (lf 1187857) (lf 981896879422521372) (lf 1187857) (lf 1187857)) (node (lf 614467) (lf 81370236452884) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 14496169996) (lf 15638257831) (lf 15638257831)) (node (lf 3227975) (lf 990910678834053194) (lf 3227975) (lf 3227975))) (node (node (lf 51129237069837) (lf 927853685101936686) (lf 51129237069837) (lf 51129237069837)) (node (lf 8043708269824413548682) (lf 91266713640998) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577896691) (lf 1098959680724140052) (lf 16577896691) (lf 16577896691)) (lf 3187075)) (node (node (lf 10773348921001831055364) (lf 963882483328925760) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12618104422856248573974) (lf 1004411581708681284) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315707) (lf 118761349333028) (lf 16846315707) (lf 16846315707)) (lf 1008901984982138926))) (node (node (node (lf 1105927) (lf 7896107262643771342864) (lf 1105927) (lf 1105927)) (node (lf 9076653869361651925142) (lf 105013292728332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709890961569) (lf 1044956066809110620) (lf 123709890961569) (lf 123709890961569)) (node (lf 3391773) (lf 111063023091786) (lf 3391773) (lf 3391773))) (node (node (lf 12013723795) (lf 864790088797028392) (lf 12013723795) (lf 12013723795)) (node (lf 47834058006599) (lf 105014500835364) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257865) (lf 1044916484390027284) (lf 15638257865) (lf 15638257865)) (node (lf 3293521) (lf 120960775454812) (lf 3293521) (lf 3293521))) (node (node (lf 221207) (lf 8265042163909842763828) (lf 221207) (lf 221207)) (node (lf 131405532684431) (lf 122610311200810) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662517) (lf 91264834125860) (lf 16443662517) (lf 16443662517)) (lf 900827137522073616)) (node (node (lf 162734700568612) (lf 9298140903429819285568) (lf 162734700568612) (lf 162734700568612)) (node (lf 14564384969) (lf 1098986074036666436) (lf 14564384969) (lf 14564384969)) (node (lf 1056891) (lf 101166210482214) (lf 1056891) (lf 1056891)) (lf 963870386754863158))) (node (node (node (lf 13422870660) (lf 8265123208911926280208) (lf 13422870660) (lf 13422870660)) (node (lf 1126004372998078618) (lf 122608834625548) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876131) (lf 81369229328396) (lf 1876131) (lf 1876131)) (node (lf 3260715) (lf 120958627971164) (lf 3260715) (lf 3260715))) (node (node (lf 98966516703364) (lf 1008911876090232872) (lf 98966516703364) (lf 98966516703364)) (node (lf 1646665) (lf 14965932068) (lf 1646665) (lf 1646665)) (node (lf 1639378441600868458) (lf 828760197903564820) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3539291)) (node (node (lf 1826967) (lf 8855419039062914973748) (lf 1826967) (lf 1826967)) (node (lf 12396644407632502259728) (lf 1004423675128807474) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577650871) (lf 97861903990820) (lf 16577650871) (lf 16577650871)) (lf 112163273539612)) (node (node (lf 1581201) (lf 9298122893429356281928) (lf 1581201) (lf 1581201)) (node (lf 9224371956933029675210) (lf 1099000917913403462) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056383) (lf 1098969576329019430) (lf 2056383) (lf 2056383)) (lf 1080969474624847936)))) (node (node (node (node (lf 155655) (lf 1080977173353726030) (lf 155655) (lf 155655)) (node (lf 29140480991253) (lf 1135039061183922288) (lf 29140480991253) (lf 29140480991253)) (node (lf 139103053766861) (lf 127550328922192) (lf 139103053766861) (lf 139103053766861)) (node (lf 17248952545) (lf 127557845188650) (lf 17248952545) (lf 17248952545))) (node (node (lf 3154239495) (lf 7600923335263932383260) (lf 3154239495) (lf 3154239495)) (node (lf 1581247) (lf 122605478952980) (lf 1581247) (lf 1581247)) (node (lf 6778560549) (lf 108863999754252) (lf 6778560549) (lf 6778560549)) (node (lf 3440961) (lf 1098997069488488516) (lf 3440961) (lf 3440961))) (node (node (lf 6107144219) (lf 1135026961187029032) (lf 6107144219) (lf 6107144219)) (node (lf 12175328519691862294538) (lf 122607895887910) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129722695761) (lf 8117450179329202356244) (lf 62129722695761) (lf 62129722695761)) (lf 3244397)) (node (node (lf 1008911880453062800) (lf 8265123229802647207990) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 6241804309) (lf 14967046328) (lf 6241804309) (lf 6241804309)) (node (lf 1108019664322756792) (lf 108857020432420) (lf 1108019664322756792) (lf 1108019664322756792)) (lf 123158389325864))) (node (node (node (lf 1597587) (lf 1008885487810969616) (lf 1597587) (lf 1597587)) (node (lf 1098979476296319124) (lf 8855446081551400173658) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 778319) (lf 120960776134748) (lf 778319) (lf 778319)) (node (lf 3375377) (lf 9003056040948131495986) (lf 3375377) (lf 3375377))) (node (node (lf 1225023081257508876) (lf 7896134290838605381660) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 1663171) (lf 118760074805268) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 118761349333004) (lf 16577781927) (lf 16577781927)) (node (lf 3244363) (lf 120960775323728) (lf 3244363) (lf 3244363))) (node (node (lf 10478164982626875818004) (lf 8265123225404600696878) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 121509793849541) (lf 12819300394) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577880275) (lf 9002956945263654748180) (lf 16577880275) (lf 16577880275)) (lf 3539325)) (node (node (lf 30239724216359) (lf 1135019269169315904) (lf 30239724216359) (lf 30239724216359)) (node (lf 119311441649815) (lf 945863686705791044) (lf 119311441649815) (lf 119311441649815)) (node (lf 9298289549712696230074) (lf 14496399396) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1135002774548742190))) (node (node (node (lf 1368199) (lf 927853683088670736) (lf 1368199) (lf 1368199)) (node (lf 12416639157) (lf 6375637004) (lf 12416639157) (lf 12416639157)) (node (lf 1153045214564941984) (lf 1099000919389798492) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3359007) (lf 120958627840080) (lf 3359007) (lf 3359007))) (node (node (lf 14161436819) (lf 1135006070465789992) (lf 14161436819) (lf 14161436819)) (node (lf 98531217821732469624815622) (lf 12819300388) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992019110461640) (lf 6567788569145960087572) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3277139)) (node (node (lf 86441664369572614215221262) (lf 1008918478797406260) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1071978770998018190) (lf 134148203995178) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443547829) (lf 91266713174052) (lf 16443547829) (lf 16443547829)) (lf 981891930814890000)) (node (node (lf 61026049810471) (lf 963882483865796680) (lf 61026049810471) (lf 61026049810471)) (node (lf 51133398278219) (lf 108858027147334) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007727) (lf 1098979475289178150) (lf 1007727) (lf 1007727)) (lf 1008913531129298998))) (node (node (node (lf 1812045835) (lf 864776894657396764) (lf 1812045835) (lf 1812045835)) (node (lf 1532061) (lf 115455096930316) (lf 1532061) (lf 1532061)) (node (lf 1892515) (lf 91262015537164) (lf 1892515) (lf 1892515)) (node (lf 3440943) (lf 972886384317087812) (lf 3440943) (lf 3440943))) (node (node (lf 5838659603) (lf 927851479636181032) (lf 5838659603) (lf 5838659603)) (node (lf 57729796874309) (lf 14496292900) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584211023) (lf 972875385979420692) (lf 7584211023) (lf 7584211023)) (lf 3342685)) (node (node (lf 1318945) (lf 9298239976024551850036) (lf 1318945) (lf 1318945)) (node (lf 1728595) (lf 1099000916571226162) (lf 1728595) (lf 1728595)) (node (lf 16577798361) (lf 107764488110116) (lf 16577798361) (lf 16577798361)) (lf 1008895937198424092)) (node (node (lf 131954281660560) (lf 8855446071655795523656) (lf 131954281660560) (lf 131954281660560)) (node (lf 9224371956382669815962) (lf 118760812568650) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958111) (lf 111063023042602) (lf 1958111) (lf 1958111)) (lf 963880284506996808)))) (node (node (node (node (lf 1138821) (lf 1008923977362178134) (lf 1138821) (lf 1138821)) (node (lf 1387137825643986964) (lf 9298122896727891165262) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709890863261) (lf 134148203995216) (lf 123709890863261) (lf 123709890863261)) (node (lf 3187075) (lf 1044936280565940274) (lf 3187075) (lf 3187075))) (node (node (lf 11745239183) (lf 918844285615931420) (lf 11745239183) (lf 11745239183)) (node (lf 175926223028256) (lf 882810540257738772) (lf 175926223028256) (lf 175926223028256)) (node (lf 134155989721284) (lf 127555697704972) (lf 134155989721284) (lf 134155989721284)) (node (lf 3547567) (lf 9003056050843736145988) (lf 3547567) (lf 3547567))) (node (node (lf 12550627475) (lf 918833291707449390) (lf 12550627475) (lf 12550627475)) (node (lf 113813212455051) (lf 105014501179430) (lf 113813212455051) (lf 113813212455051)) (node (lf 13577380161132323209296) (lf 7748524305053594992660) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3285391)) (node (node (lf 352291) (lf 8265105217603160948794) (lf 352291) (lf 352291)) (node (lf 7852499013) (lf 127555697705055) (lf 7852499013) (lf 7852499013)) (node (lf 8389615707) (lf 118760812396580) (lf 8389615707) (lf 8389615707)) (lf 138551552344104))) (node (node (node (lf 2483134469) (lf 918833289694183440) (lf 2483134469) (lf 2483134469)) (node (lf 11437512784544503480342) (lf 105013293342740) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1827023) (lf 127557845188703) (lf 1827023) (lf 1827023)) (node (lf 3522833) (lf 118760410644548) (lf 3522833) (lf 3522833))) (node (node (lf 3422724115) (lf 8043744272225569259548) (lf 3422724115) (lf 3422724115)) (node (lf 125907840344261) (lf 1004423673115541524) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454243913) (lf 747678904554389524) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359055) (lf 120953527566416) (lf 3359055) (lf 3359055))) (node (node (lf 10805813397) (lf 7896071253637961613364) (lf 10805813397) (lf 10805813397)) (node (lf 14765629642) (lf 122608700391466) (lf 14765629642) (lf 14765629642)) (node (lf 16309182643) (lf 1098997066267262996) (lf 16309182643) (lf 16309182643)) (lf 100066497421366)) (node (node (lf 127005875364007) (lf 8855365002464456196160) (lf 127005875364007) (lf 127005875364007)) (node (lf 135804116066455) (lf 122610043617348) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025499227619420) (lf 134148204101668) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 112163273736244))) (node (node (node (lf 11208417415) (lf 1080976070419546128) (lf 11208417415) (lf 11208417415)) (node (lf 1531963) (lf 12819300364) (lf 1531963) (lf 1531963)) (node (lf 942183) (lf 1099005867393450088) (lf 942183) (lf 942183)) (node (lf 3195173) (lf 118761350168658) (lf 3195173) (lf 3195173))) (node (node (lf 237589) (lf 1008906378532012072) (lf 237589) (lf 237589)) (node (lf 127008023060679) (lf 122608700391460) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742763) (lf 7748380189865518874644) (lf 7315742763) (lf 7315742763)) (lf 3359063)) (node (node (lf 1564833) (lf 8043708256622689763380) (lf 1564833) (lf 1564833)) (node (lf 62128917192783) (lf 882810542271004722) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023667) (lf 5369053220) (lf 2023667) (lf 2023667)) (lf 89620666974236)) (node (node (lf 16040452263) (lf 1135019269706186824) (lf 16040452263) (lf 16040452263)) (node (lf 121510733439131) (lf 118760544133190) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105595) (lf 882796793678037030) (lf 2105595) (lf 2105595)) (lf 1008913531397734458))) (node (node (node (lf 13624270987) (lf 1080949679992406044) (lf 13624270987) (lf 13624270987)) (node (lf 16980123829) (lf 14967046156) (lf 16980123829) (lf 16980123829)) (node (lf 1990819) (lf 5369004044) (lf 1990819) (lf 1990819)) (node (lf 3277107) (lf 118760409792580) (lf 3277107) (lf 3277107))) (node (node (lf 12282159239) (lf 113263388508200) (lf 12282159239) (lf 12282159239)) (node (lf 128107668906183) (lf 127556167467044) (lf 128107668906183) (lf 128107668906183)) (node (lf 16175194343) (lf 891813891221798932) (lf 16175194343) (lf 16175194343)) (lf 3473761)) (node (node (lf 6509830173) (lf 8265006136212335362102) (lf 6509830173) (lf 6509830173)) (node (lf 50033618214931) (lf 108864470450246) (lf 50033618214931) (lf 50033618214931)) (node (lf 17248985305) (lf 120958627840036) (lf 17248985305) (lf 17248985305)) (lf 107214061027368)) (node (node (lf 63225878454323) (lf 1008919579919646798) (lf 63225878454323) (lf 63225878454323)) (node (lf 53332555816989) (lf 111057922941002) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067569) (lf 12348915754) (lf 8658067569) (lf 8658067569)) (lf 1080973874818842696)))) (node (node (node (node (lf 1138823) (lf 1080983770423492698) (lf 1138823) (lf 1138823)) (node (lf 134702591025331) (lf 8855446074954330406990) (lf 134702591025331) (lf 134702591025331)) (node (lf 1135030266232520860) (lf 990907373118521426) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3293443) (lf 9002902918560800620594) (lf 3293443) (lf 3293443))) (node (node (lf 11745222791) (lf 8265042150715703230492) (lf 11745222791) (lf 11745222791)) (node (lf 1581241) (lf 1004411578487455764) (lf 1581241) (lf 1581241)) (node (lf 6912794663) (lf 945863679390810124) (lf 6912794663) (lf 6912794663)) (node (lf 3293509) (lf 990910678565617734) (lf 3293509) (lf 3293509))) (node (node (lf 14698373275) (lf 8265006131814288850990) (lf 14698373275) (lf 14698373275)) (node (lf 129207314800843) (lf 122610043371558) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990771) (lf 118757188567060) (lf 1990771) (lf 1990771)) (lf 3539313)) (node (node (lf 29139809902597) (lf 8265042170506912530496) (lf 29139809902597) (lf 29139809902597)) (node (lf 1531287651155066900) (lf 134153237889140) (lf 1531287651155066900) (lf 1531287651155066900)) (node (lf 16980599019) (lf 120952453726244) (lf 16980599019) (lf 16980599019)) (lf 864786796906020910))) (node (node (node (lf 4630814725) (lf 9297969740255699828752) (lf 4630814725) (lf 4630814725)) (node (lf 135802102669479) (lf 14497079391) (lf 135802102669479) (lf 135802102669479)) (node (lf 12987084341976450695200) (lf 14967046252) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3424537) (lf 1098986073566904388) (lf 3424537) (lf 3424537))) (node (node (lf 10134659219) (lf 8855446047466539712540) (lf 10134659219) (lf 10134659219)) (node (lf 918844288368394372) (lf 81371108990996) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13282160193960349040712) (lf 909808493555646484) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3178833) (lf 118761349546066) (lf 3178833) (lf 3178833))) (node (node (lf 990879889489084564) (lf 9298023803242437673012) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 100949364644900102929465358) (lf 14965932074) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389566565) (lf 1098959680724369428) (lf 8389566565) (lf 8389566565)) (lf 878297594512916496)) (node (node (lf 1035927981061849222) (lf 8855401031261475225664) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9076798002144061472918) (lf 1044957722250641476) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249050869) (lf 801732000385220646) (lf 17249050869) (lf 17249050869)) (lf 864791194952532022))) (node (node (node (lf 13490069637) (lf 8265069165716397735952) (lf 13490069637) (lf 13490069637)) (node (lf 11585104751532957843482) (lf 107758515421196) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1892581) (lf 747678904554258444) (lf 1892581) (lf 1892581)) (node (lf 3326245) (lf 120960776077404) (lf 3326245) (lf 3326245))) (node (node (lf 85771907383428) (lf 900825483422728232) (lf 85771907383428) (lf 85771907383428)) (node (lf 7896134315035445444742) (lf 111057050353700) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846250187) (lf 9002758786880050085908) (lf 16846250187) (lf 16846250187)) (lf 3539287)) (node (node (lf 1564827) (lf 8043744285419708792884) (lf 1564827) (lf 1564827)) (node (lf 53331750363153) (lf 97862910869554) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880279) (lf 101167015542820) (lf 16577880279) (lf 16577880279)) (lf 819744752848519196)) (node (node (lf 1433745) (lf 8855365006862502707272) (lf 1433745) (lf 1433745)) (node (lf 138003407855819) (lf 1044943972181205062) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105535) (lf 990883183661285414) (lf 2105535) (lf 2105535)) (lf 112163273834560))) (node (node (node (lf 1206973497100812292) (lf 7379508363183486566428) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1482909) (lf 7248535564) (lf 1482909) (lf 1482909)) (node (lf 7852597349) (lf 801731996492808204) (lf 7852597349) (lf 7852597349)) (node (lf 3359031) (lf 972892981386952772) (lf 3359031) (lf 3359031))) (node (node (lf 153933775552532) (lf 131955086458920) (lf 153933775552532) (lf 153933775552532)) (node (lf 14564270277) (lf 134153237332004) (lf 14564270277) (lf 14564270277)) (node (lf 16040943791) (lf 118759605043220) (lf 16040943791) (lf 16040943791)) (lf 3162467)) (node (node (lf 4362346513) (lf 7896107283534492270646) (lf 4362346513) (lf 4362346513)) (node (lf 133605361344659) (lf 122609103994954) (lf 133605361344659) (lf 133605361344659)) (node (lf 16443449529) (lf 891820483057057828) (lf 16443449529) (lf 16443449529)) (lf 105557613084712)) (node (node (lf 133603213615283) (lf 1008923977966157910) (lf 133603213615283) (lf 133603213615283)) (node (lf 8389402717) (lf 115454224498751) (lf 8389402717) (lf 8389402717)) (node (lf 8657969217) (lf 115454224498730) (lf 8657969217) (lf 8657969217)) (lf 119860458373155))))) (node (node (node (node (node (lf 155653) (lf 963883583041880142) (lf 155653) (lf 155653)) (node (lf 8929061900174174208146) (lf 1135026966556016730) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709890977997) (lf 120952655151184) (lf 123709890977997) (lf 123709890977997)) (node (lf 2105585) (lf 134148203872298) (lf 2105585) (lf 2105585))) (node (node (lf 1140973575) (lf 8855247889082935050268) (lf 1140973575) (lf 1140973575)) (node (lf 516155) (lf 122605478903828) (lf 516155) (lf 516155)) (node (lf 7315693605) (lf 134148203560972) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 990910678431400004) (lf 3350935) (lf 3350935))) (node (node (lf 18790744084) (lf 1080981565829988392) (lf 18790744084) (lf 18790744084)) (node (lf 12175328519692063694914) (lf 860285396503117862) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1974385) (lf 882786896194338836) (lf 1974385) (lf 1974385)) (lf 3309929)) (node (node (lf 12953329809) (lf 8855364996966898057270) (lf 12953329809) (lf 12953329809)) (node (lf 8929206034056095482002) (lf 122609640865874) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153056760913527000) (lf 1044942872669356068) (lf 1153056760913527000) (lf 1153056760913527000)) (lf 119857706909736))) (node (node (node (lf 1335435) (lf 918820095554453520) (lf 1335435) (lf 1335435)) (node (lf 16443187381) (lf 9298140915524447191126) (lf 16443187381) (lf 16443187381)) (node (lf 794719) (lf 122609640243282) (lf 794719) (lf 794719)) (node (lf 3244301) (lf 1044953872751984690) (lf 3244301) (lf 3244301))) (node (node (lf 1224996691971784716) (lf 1008918477186793500) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 680003) (lf 122605479264276) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 120952453726220) (lf 16040911047) (lf 16040911047)) (node (lf 3457353) (lf 990907372917112912) (lf 3457353) (lf 3457353))) (node (node (lf 18143888187405) (lf 1008918478394753070) (lf 18143888187405) (lf 18143888187405)) (node (lf 8634004080183119200394) (lf 122606687453222) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846332147) (lf 972892978165727252) (lf 16846332147) (lf 16846332147)) (lf 3219847)) (node (node (lf 88255274414891845003001860) (lf 981896881838440512) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 119311441748167) (lf 1004413780731969604) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846250203) (lf 1098993765584617508) (lf 16846250203) (lf 16846250203)) (lf 1008913530592428078))) (node (node (node (lf 4765048839) (lf 8043681215233716191248) (lf 4765048839) (lf 4765048839)) (node (lf 9076653869361651826838) (lf 81370235961356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1153045214564942040) (lf 120953527591004) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3473693) (lf 118760813297738) (lf 3473693) (lf 3473693))) (node (node (lf 14161207443) (lf 112162266054696) (lf 14161207443) (lf 14161207443)) (node (lf 98531217821735768226848834) (lf 12818137124) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16175145189) (lf 81371108507668) (lf 16175145189) (lf 16175145189)) (node (lf 3342673) (lf 134154915053676) (lf 3342673) (lf 3342673))) (node (node (lf 778267) (lf 9298059832039456702516) (lf 778267) (lf 778267)) (node (lf 1071978770998051014) (lf 127556167467050) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104664576181) (lf 945847186716147748) (lf 139104664576181) (lf 139104664576181)) (lf 112161125957648)) (node (node (lf 10994736874783047434250) (lf 8855446067257749012544) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15101272265) (lf 1098986069003329604) (lf 15101272265) (lf 15101272265)) (node (lf 1056887) (lf 118759605190694) (lf 1056887) (lf 1056887)) (lf 963877534855512118))) (node (node (node (lf 13422952582) (lf 9298140877041540218896) (lf 13422952582) (lf 13422952582)) (node (lf 1581243) (lf 111057050353676) (lf 1581243) (lf 1581243)) (node (lf 1925351) (lf 945837291111350284) (lf 1925351) (lf 1925351)) (node (lf 3309867) (lf 1098999267706437724) (lf 3309867) (lf 3309867))) (node (node (lf 1237015) (lf 1080969471201902632) (lf 1237015) (lf 1237015)) (node (lf 44535120453701) (lf 115455096930340) (lf 44535120453701) (lf 44535120453701)) (node (lf 1639378441399517284) (lf 7231925398996240449556) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3178845)) (node (node (lf 1564815) (lf 9298140896832749518900) (lf 1564815) (lf 1564815)) (node (lf 12396716465226540187664) (lf 1044932977064927282) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16577896681) (lf 118759201587236) (lf 16577896681) (lf 16577896681)) (lf 927848736091652124)) (node (node (lf 1974465) (lf 8265123239698251857992) (lf 1974465) (lf 1974465)) (node (lf 8191345281055680184474) (lf 111057050402890) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023663) (lf 97861903990826) (lf 2023663) (lf 2023663)) (lf 112163609141320)))) (node (node (node (node (lf 286739) (lf 1135020368882270286) (lf 286739) (lf 286739)) (node (lf 64324987412517) (lf 8043744299713359953998) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510733389981) (lf 7248535632) (lf 121510733389981) (lf 121510733389981)) (node (lf 17248952513) (lf 891813893235064882) (lf 17248952513) (lf 17248952513))) (node (node (lf 5301985295) (lf 8043645193033766928412) (lf 5301985295) (lf 5301985295)) (node (lf 1564859) (lf 1004400583371014164) (lf 1564859) (lf 1564859)) (node (lf 16443580645) (lf 12348686348) (lf 16443580645) (lf 16443580645)) (node (lf 3473729) (lf 8560280149878373056580) (lf 3473729) (lf 3473729))) (node (node (lf 10537361555) (lf 1080987063388209192) (lf 10537361555) (lf 10537361555)) (node (lf 99740291233317385788735498) (lf 882810541465698342) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 70926084186193) (lf 8560172037099036901396) (lf 70926084186193) (lf 70926084186193)) (lf 3260781)) (node (node (lf 1335331) (lf 8855446061760190873654) (lf 1335331) (lf 1335331)) (node (lf 7852417093) (lf 120958627864668) (lf 7852417093) (lf 7852417093)) (node (lf 1153056760108089528) (lf 118760543928356) (lf 1153056760108089528) (lf 1153056760108089528)) (lf 131954482479144))) (node (node (node (lf 7158066364012550996100) (lf 1080943082922639376) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1499191) (lf 9298167939321234718810) (lf 1499191) (lf 1499191)) (node (lf 1843423) (lf 120960775348316) (lf 1843423) (lf 1843423)) (node (lf 3440913) (lf 891820490707484740) (lf 3440913) (lf 3440913))) (node (node (lf 1187983) (lf 8043708243428550230044) (lf 1187983) (lf 1187983)) (node (lf 1728707) (lf 118757188689940) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 120960775323660) (lf 15503777959) (lf 15503777959)) (node (lf 3260747) (lf 127557845188688) (lf 3260747) (lf 3260747))) (node (node (lf 10537361557) (lf 7379562419573154644020) (lf 10537361557) (lf 10537361557)) (node (lf 120960038027460) (lf 14966784042) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577880243) (lf 990910675210174484) (lf 16577880243) (lf 16577880243)) (lf 3359103)) (node (node (lf 30239724199943) (lf 7896134310629814681664) (lf 30239724199943) (lf 30239724199943)) (node (lf 135804116164807) (lf 945863680263340100) (lf 135804116164807) (lf 135804116164807)) (node (lf 2072701) (lf 134154915053604) (lf 2072701) (lf 2072701)) (lf 819754099167117364))) (node (node (node (lf 1630343) (lf 963882480107700240) (lf 1630343) (lf 1630343)) (node (lf 12953526455) (lf 14965571596) (lf 12953526455) (lf 12953526455)) (node (lf 1153045214564909216) (lf 127556167499880) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3408159) (lf 127555697705040) (lf 3408159) (lf 3408159))) (node (node (lf 1220629) (lf 864791188308672552) (lf 1220629) (lf 1220629)) (node (lf 98531217821735768159698950) (lf 14966784036) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 828753600833699860) (lf 1925227) (lf 1925227)) (lf 3375445)) (node (node (lf 1319067) (lf 1080976072835465268) (lf 1319067) (lf 1319067)) (node (lf 53331750412361) (lf 134155384815658) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104664461493) (lf 1098969576328445988) (lf 139104664461493) (lf 139104664461493)) (lf 1008895936393117712)) (node (node (lf 11142328850567594852366) (lf 981896882375311432) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 104576584825608357357961242) (lf 122608834707526) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007711) (lf 882796791798988838) (lf 1007711) (lf 1007711)) (lf 1080963977066709046))) (node (node (node (lf 2885787659) (lf 112160655343644) (lf 2885787659) (lf 2885787659)) (node (lf 2072763) (lf 122609640030220) (lf 2072763) (lf 2072763)) (node (lf 1990891) (lf 97859890610188) (lf 1990891) (lf 1990891)) (node (lf 3506479) (lf 909834882237677636) (lf 3506479) (lf 3506479))) (node (node (lf 5838921751) (lf 963880277192015912) (lf 5838921751) (lf 5838921751)) (node (lf 1477237857281687620) (lf 14967046180) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7584210991) (lf 8560090972305744085012) (lf 7584210991) (lf 7584210991)) (lf 3318163)) (node (node (lf 270365) (lf 7379562420672666271798) (lf 270365) (lf 270365)) (node (lf 6107619411) (lf 107764958822468) (lf 6107619411) (lf 6107619411)) (node (lf 16577798329) (lf 108863999754276) (lf 16577798329) (lf 16577798329)) (lf 1008913529384468508)) (node (node (lf 1466419) (lf 9298167929425630068808) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 122610043666506) (lf 1810525) (lf 1810525)) (node (lf 1958079) (lf 12348686378) (lf 1958079) (lf 1958079)) (lf 981894683016511560)))) (node (node (node (node (lf 1204357) (lf 1080981571400237142) (lf 1204357) (lf 1204357)) (node (lf 1387172460461703188) (lf 8265123242996786741326) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 139103322218653) (lf 134155384815696) (lf 139103322218653) (lf 139103322218653)) (node (lf 3219847) (lf 1098979476094484530) (lf 3219847) (lf 3219847))) (node (node (lf 13892722831) (lf 7600959364060951412764) (lf 13892722831) (lf 13892722831)) (node (lf 175930450911294) (lf 882786897200971796) (lf 175930450911294) (lf 175930450911294)) (node (lf 1892455) (lf 12348915724) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 1098986069003436100) (lf 3178821) (lf 3178821))) (node (node (lf 14698111123) (lf 8264952088618760306734) (lf 14698111123) (lf 14698111123)) (node (lf 129207314784459) (lf 122606687223846) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194345) (lf 9002902902068126203924) (lf 16175194345) (lf 16175194345)) (lf 3457393)) (node (node (lf 417827) (lf 918844288031850560) (lf 417827) (lf 417827)) (node (lf 6241689621) (lf 127558315606120) (lf 6241689621) (lf 6241689621)) (node (lf 8389615675) (lf 1098989367538040868) (lf 8389615675) (lf 8389615675)) (lf 810743601377476654))) (node (node (node (lf 4630618117) (lf 7600869285471334072336) (lf 4630618117) (lf 4630618117)) (node (lf 101717107957927) (lf 12819300447) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843297) (lf 127558315868264) (lf 1843297) (lf 1843297)) (node (lf 3424531) (lf 990899682509815876) (lf 3424531) (lf 3424531))) (node (node (lf 5570207763) (lf 8265105201110486532124) (lf 5570207763) (lf 5570207763)) (node (lf 112713432342661) (lf 1044940126843371540) (lf 112713432342661) (lf 112713432342661)) (node (lf 62129454243881) (lf 101165002162196) (lf 62129454243881) (lf 62129454243881)) (node (lf 3440975) (lf 127550597431376) (lf 3440975) (lf 3440975))) (node (node (lf 121506840682645) (lf 8043645206227906461748) (lf 121506840682645) (lf 121506840682645)) (node (lf 14765629636) (lf 108864469516330) (lf 14765629636) (lf 14765629636)) (node (lf 9224480056519836713138) (lf 8560280123490093989908) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 734172510832263184)) (node (node (lf 819750800901554310) (lf 9298086860234290741312) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 9076798002144061571270) (lf 990899676537126980) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067245789) (lf 101166210170918) (lf 139105067245789) (lf 139105067245789)) (lf 1008913530995081268))) (node (node (node (lf 13355901063) (lf 1135019265948090384) (lf 13355901063) (lf 13355901063)) (node (lf 32439015923739) (lf 12348809228) (lf 32439015923739) (lf 32439015923739)) (node (lf 942187) (lf 134148204101727) (lf 942187) (lf 942187)) (node (lf 3227941) (lf 1044950574619754578) (lf 3227941) (lf 3227941))) (node (node (lf 434197) (lf 1080963973643681832) (lf 434197) (lf 434197)) (node (lf 127008023109831) (lf 108864469516324) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255266859) (lf 972868788909555732) (lf 8255266859) (lf 8255266859)) (lf 3408215)) (node (node (lf 1826977) (lf 8265069185507607035956) (lf 1826977) (lf 1826977)) (node (lf 53331750412305) (lf 882803389875388466) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023655) (lf 115454224187428) (lf 2023655) (lf 2023655)) (lf 85766403588124)) (node (node (lf 16040452239) (lf 7896134315027861192776) (lf 16040452239) (lf 16040452239)) (node (lf 138003542139083) (lf 122610043633734) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105591) (lf 9002893904764476096550) (lf 2105591) (lf 2105591)) (lf 900825489529700416))) (node (node (node (lf 13624369291) (lf 1134992876326158364) (lf 13624369291) (lf 13624369291)) (node (lf 1581213) (lf 122610311200780) (lf 1581213) (lf 1581213)) (node (lf 8929278100447367282850) (lf 14495809548) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309875) (lf 1044942872669454404) (lf 3309875) (lf 3309875))) (node (node (lf 14429642887) (lf 117661435084840) (lf 14429642887) (lf 14429642887)) (node (lf 14564270279) (lf 127550328922148) (lf 14564270279) (lf 14564270279)) (node (lf 16175194319) (lf 909828289731313684) (lf 16175194319) (lf 16175194319)) (lf 3490145)) (node (node (lf 270353) (lf 9298023804341949300790) (lf 270353) (lf 270353)) (node (lf 102158438020456222074355730) (lf 108863999959110) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 17248985273) (lf 127555697704996) (lf 17248985273) (lf 17248985273)) (lf 100066497314856)) (node (node (lf 92487031301390908245950482) (lf 1080977173957705806) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8389369947) (lf 122609103372362) (lf 8389369947) (lf 8389369947)) (node (lf 8658067553) (lf 107757508788266) (lf 8658067553) (lf 8658067553)) (lf 1135017070347386952)))) (node (node (node (node (lf 1204359) (lf 1080987066810892384) (lf 1204359) (lf 1204359)) (node (lf 12148170901) (lf 9298167932724164952142) (lf 12148170901) (lf 12148170901)) (node (lf 9298167940976811278492) (lf 1004423677276291154) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3318163) (lf 945853783786258482) (lf 3318163) (lf 3318163))) (node (node (lf 13892706439) (lf 8855337961075482624028) (lf 13892706439) (lf 13892706439)) (node (lf 1597507) (lf 909808494965243924) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 118760409694220) (lf 16040927463) (lf 16040927463)) (node (lf 3342661) (lf 1044953874094161990) (lf 3342661) (lf 3342661))) (node (node (lf 8043618171440365453450) (lf 9298023799943902789678) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 120410416439435) (lf 1044940128051331110) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679251) (lf 990873288056635412) (lf 7852679251) (lf 7852679251)) (lf 3277173)) (node (node (lf 55528894308389) (lf 8855337980866691924032) (lf 55528894308389) (lf 55528894308389)) (node (lf 1531287650483863572) (lf 134152767570015) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 16980599003) (lf 127550328799268) (lf 16980599003) (lf 16980599003)) (lf 112161864310830))) (node (node (node (lf 1220741) (lf 918839886764048400) (lf 1220741) (lf 1220741)) (node (lf 100617327796375) (lf 120959097626716) (lf 100617327796375) (lf 100617327796375)) (node (lf 106390194929471084095471648) (lf 134154915668084) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3473689) (lf 108863999836230) (lf 3473689) (lf 3473689))) (node (node (lf 10403094675) (lf 9298167905236374257692) (lf 10403094675) (lf 10403094675)) (node (lf 1026930679425286276) (lf 122605479493652) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807456308923179341512744) (lf 81369229459476) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211601) (lf 1098997070428012626) (lf 3211601) (lf 3211601))) (node (node (lf 270359) (lf 918844287226544180) (lf 270359) (lf 270359)) (node (lf 100949364644900102929432590) (lf 14497079338) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389566517) (lf 91262283989028) (lf 8389566517) (lf 8389566517)) (lf 819744752043212816)) (node (node (lf 8486322024707295297670) (lf 9298122889031309770816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9076798001593970114710) (lf 107764958199876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249050845) (lf 9002812839971183280166) (lf 17249050845) (lf 17249050845)) (lf 900827140072210486))) (node (node (node (lf 9664774276) (lf 8855364976076177129488) (lf 9664774276) (lf 9664774276)) (node (lf 12550824091) (lf 122608700391436) (lf 12550824091) (lf 12550824091)) (node (lf 1925349) (lf 81366679191564) (lf 1925349) (lf 1925349)) (node (lf 3162407) (lf 127557845844072) (lf 3162407) (lf 3162407))) (node (node (lf 98966516703378) (lf 112163071459368) (lf 98966516703378) (lf 98966516703378)) (node (lf 8486430125394151096454) (lf 122609103093796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 137454927306954) (lf 101165002211348) (lf 137454927306954) (lf 137454927306954)) (lf 3359067)) (node (node (lf 1826971) (lf 8265105214304626065460) (lf 1826971) (lf 1826971)) (node (lf 62127843385361) (lf 118760075051058) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577880247) (lf 882803388063301668) (lf 16577880247) (lf 16577880247)) (lf 864780749122306076)) (node (node (lf 1974447) (lf 8043744296414825070664) (lf 1974447) (lf 1974447)) (node (lf 120410684874907) (lf 108858899685446) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056439) (lf 91266713518118) (lf 2056439) (lf 2056439)) (lf 927847087293972544))) (node (node (node (lf 1206980094371930122) (lf 918833290499489820) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 2072757) (lf 134153237331980) (lf 2072757) (lf 2072757)) (node (lf 7047258181) (lf 101166210138124) (lf 7047258181) (lf 7047258181)) (node (lf 3424567) (lf 8117513256112264724548) (lf 3424567) (lf 3424567))) (node (node (lf 153933775552532) (lf 138552156323880) (lf 153933775552532) (lf 153933775552532)) (node (lf 15638012101) (lf 134148203995172) (lf 15638012101) (lf 15638012101)) (node (lf 16040911055) (lf 990893083024130068) (lf 16040911055) (lf 16040911055)) (lf 3260771)) (node (node (lf 6509830161) (lf 8265042165009354391606) (lf 6509830161) (lf 6509830161)) (node (lf 1089990970954113218) (lf 12819300432) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 17248887001) (lf 909834881834975268) (lf 17248887001) (lf 17248887001)) (lf 13691543592)) (node (node (lf 102816619585683) (lf 1080981572004216918) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510321693) (lf 115455096930384) (lf 6510321693) (lf 6510321693)) (node (lf 8657838145) (lf 14496170026) (lf 8657838145) (lf 8657838145)) (lf 123158993854560))))) (node (node (node (node (node (lf 548869) (lf 1008919577168183374) (lf 548869) (lf 548869)) (node (lf 8929061901273685835922) (lf 1080987069562355808) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 139103322218715) (lf 122610311200848) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105569) (lf 118761349333034) (lf 2105569) (lf 2105569))) (node (node (lf 3154255887) (lf 918834390011133980) (lf 3154255887) (lf 3154255887)) (node (lf 516151) (lf 860278798225293332) (lf 516151) (lf 516151)) (node (lf 7852564549) (lf 882803388063301644) (lf 7852564549) (lf 7852564549)) (node (lf 3375425) (lf 1044953873959944260) (lf 3375425) (lf 3375425))) (node (node (lf 1269787) (lf 1008926169741606952) (lf 1269787) (lf 1269787)) (node (lf 12175256455500754599946) (lf 1004400584578973734) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129856946281) (lf 7748515297854340235284) (lf 62129856946281) (lf 62129856946281)) (lf 3178861)) (node (node (lf 15100813457) (lf 8265105215404137693238) (lf 15100813457) (lf 15100813457)) (node (lf 6241804357) (lf 14497079480) (lf 6241804357) (lf 6241804357)) (node (lf 1153056760913526968) (lf 107759387836452) (lf 1153056760913526968) (lf 1153056760913526968)) (lf 119859854393384))) (node (node (node (lf 1597579) (lf 900799095143464976) (lf 1597579) (lf 1597579)) (node (lf 134702591025301) (lf 8855446079352376918102) (lf 134702591025301) (lf 134702591025301)) (node (lf 778331) (lf 1098993765584724050) (lf 778331) (lf 778331)) (node (lf 3293453) (lf 118759202062386) (lf 3293453) (lf 3293453))) (node (node (lf 1225023080250851340) (lf 1080976071224852508) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1614019) (lf 945837291984273428) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 127550328799244) (lf 16040911015) (lf 16040911015)) (node (lf 3162443) (lf 1044950569250865232) (lf 3162443) (lf 3162443))) (node (node (lf 51129237020685) (lf 8265069182209072152622) (lf 51129237020685) (lf 51129237020685)) (node (lf 8634058123378647646346) (lf 1098983323579875366) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16443662547) (lf 8117513229723985657876) (lf 16443662547) (lf 16443662547)) (lf 3391869)) (node (node (lf 10773348927598900822020) (lf 1008918479602712640) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 119311441748119) (lf 107758515519556) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846250171) (lf 120960775323684) (lf 16846250171) (lf 16846250171)) (lf 1080959579020197934))) (node (node (node (lf 1171591) (lf 8265042144118633463824) (lf 1171591) (lf 1171591)) (node (lf 9076653868811560468630) (lf 122605478772748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1013431976714764448) (lf 122610311331932) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3490077) (lf 115461069619280) (lf 3490077) (lf 3490077))) (node (node (lf 12013756563) (lf 963869282075574312) (lf 12013756563) (lf 12013756563)) (node (lf 98530627489893313900199942) (lf 14965620772) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241481) (lf 1098959680723779604) (lf 15638241481) (lf 15638241481)) (node (lf 3162451) (lf 9003056064037875679324) (lf 3162451) (lf 3162451))) (node (node (lf 188431) (lf 927853685504589876) (lf 188431) (lf 188431)) (node (lf 999912930287337614) (lf 127550328922154) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980549861) (lf 118758396182564) (lf 16980549861) (lf 16980549861)) (lf 112163273441296)) (node (node (lf 10994736881380117200906) (lf 9298239982621621616704) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123159866687688) (lf 1099000917779185732) (lf 123159866687688) (lf 123159866687688)) (node (lf 1056863) (lf 1044936279760633894) (lf 1056863) (lf 1056863)) (lf 981884785264377910))) (node (node (node (lf 13422952580) (lf 8855446040869469945872) (lf 13422952580) (lf 13422952580)) (node (lf 16980123835) (lf 12818448396) (lf 16980123835) (lf 16980123835)) (node (lf 1990887) (lf 81371108376588) (lf 1990887) (lf 1990887)) (node (lf 3326251) (lf 127555697737832) (lf 3326251) (lf 3326251))) (node (node (lf 450583) (lf 1135012667535654952) (lf 450583) (lf 450583)) (node (lf 57729259987013) (lf 122609640030244) (lf 57729259987013) (lf 57729259987013)) (node (lf 1639378441600868452) (lf 7305712375291212873748) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3277149)) (node (node (lf 1826959) (lf 8855446060660679245876) (lf 1826959) (lf 1826959)) (node (lf 12396716473473078771728) (lf 97863783407666) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16577896665) (lf 1044932977064558628) (lf 16577896665) (lf 16577896665)) (lf 963859940924637212)) (node (node (lf 1974417) (lf 8855419050058031251528) (lf 1974417) (lf 1974417)) (node (lf 9224371956933029675162) (lf 945866978798223434) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023647) (lf 107764488110122) (lf 2023647) (lf 2023647)) (lf 112163609403464)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981902379597906006) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64324987412501) (lf 8265105228598277226574) (lf 64324987412501) (lf 64324987412501)) (node (lf 139103053766813) (lf 14966161488) (lf 139103053766813) (lf 139103053766813)) (node (lf 17248821441) (lf 101167015788594) (lf 17248821441) (lf 17248821441))) (node (node (lf 9731956875) (lf 8265006121918684200988) (lf 9731956875) (lf 9731956875)) (node (lf 1564855) (lf 101165002645524) (lf 1564855) (lf 1564855)) (node (lf 15638241477) (lf 14497021964) (lf 15638241477) (lf 15638241477)) (node (lf 3506497) (lf 9003002007648207601732) (lf 3506497) (lf 3506497))) (node (node (lf 10537361547) (lf 1135030259721961512) (lf 10537361547) (lf 10537361547)) (node (lf 120410416455883) (lf 1004410480183771174) (lf 120410416455883) (lf 120410416455883)) (node (lf 13577380161132323242088) (lf 882786898073387028) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3309933)) (node (node (lf 303139) (lf 918839889582620730) (lf 303139) (lf 303139)) (node (lf 5570600981) (lf 122610311954524) (lf 5570600981) (lf 5570600981)) (node (lf 1153055660596461752) (lf 1044943972181000228) (lf 1153055660596461752) (lf 1153055660596461752)) (lf 138549404860456))) (node (node (node (lf 1089541) (lf 918829991159250960) (lf 1089541) (lf 1089541)) (node (lf 65424633258023) (lf 9298239996915272777818) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827035) (lf 122610312216668) (lf 1827035) (lf 1827035)) (node (lf 3457297) (lf 107764488208452) (lf 3457297) (lf 3457297))) (node (node (lf 1319057) (lf 8265069172313467502620) (lf 1319057) (lf 1319057)) (node (lf 1613893) (lf 122610043224084) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 127557845188620) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293515) (lf 134154915053648) (lf 3293515) (lf 3293515))) (node (node (lf 121506572230805) (lf 918839889179967540) (lf 121506572230805) (lf 121506572230805)) (node (lf 120960038027460) (lf 107764957872170) (lf 120960038027460) (lf 120960038027460)) (node (lf 16846315731) (lf 1044953870738718740) (lf 16846315731) (lf 16846315731)) (lf 3383707)) (node (node (lf 88859811084653856798556166) (lf 8043708263219759530048) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118211661586583) (lf 1004418178778546244) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926889558125) (lf 127550597431332) (lf 70926889558125) (lf 70926889558125)) (lf 864790095440904244))) (node (node (node (lf 11208351879) (lf 981896878617214992) (lf 11208351879) (lf 11208351879)) (node (lf 12953526453) (lf 105014500835340) (lf 12953526453) (lf 12953526453)) (node (lf 876645) (lf 127550597431391) (lf 876645) (lf 876645)) (node (lf 3490079) (lf 12348915792) (lf 3490079) (lf 3490079))) (node (node (lf 172051) (lf 900819985864507432) (lf 172051) (lf 172051)) (node (lf 118211393167559) (lf 107764957872164) (lf 118211393167559) (lf 118211393167559)) (node (lf 8255283307) (lf 7231871355800711905300) (lf 8255283307) (lf 8255283307)) (lf 3424597)) (node (node (lf 1319063) (lf 1135019268364009524) (lf 1319063) (lf 1319063)) (node (lf 62127843434569) (lf 105015709941810) (lf 62127843434569) (lf 62127843434569)) (node (lf 1135041812513980596) (lf 12348375076) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 1008913528579162128)) (node (node (lf 11142328850567594819598) (lf 1008918480139583560) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 104576584825608357357895706) (lf 945864779774967878) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974959) (lf 7748515307749944885286) (lf 974959) (lf 974959)) (lf 1080971125167358006))) (node (node (node (lf 5033271307) (lf 927827290380107804) (lf 5033271307) (lf 5033271307)) (node (lf 1581237) (lf 14497079308) (lf 1581237) (lf 1581237)) (node (lf 1925283) (lf 12348325900) (lf 1925283) (lf 1925283)) (node (lf 3522863) (lf 972888583340376132) (lf 3522863) (lf 3522863))) (node (node (lf 12282159251) (lf 1008916274136809512) (lf 12282159251) (lf 12282159251)) (node (lf 119310502125765) (lf 120952655151140) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449731119) (lf 801722104780570644) (lf 7449731119) (lf 7449731119)) (lf 3408225)) (node (node (lf 2214830097) (lf 918839889314185270) (lf 2214830097) (lf 2214830097)) (node (lf 7718232147) (lf 107764488331332) (lf 7718232147) (lf 7718232147)) (node (lf 16577667257) (lf 12348686372) (lf 16577667257) (lf 16577667257)) (lf 1080971123422527516)) (node (node (lf 32439284441139) (lf 963883583645859918) (lf 32439284441139) (lf 32439284441139)) (node (lf 6510321755) (lf 1004423676739420234) (lf 6510321755) (lf 6510321755)) (node (lf 9445859000902036996286) (lf 14497021994) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 1008916278633300040)))) (node (node (node (node (lf 1335429) (lf 1008926174237950042) (lf 1335429) (lf 1335429)) (node (lf 12416622771) (lf 8855419053356566134862) (lf 12416622771) (lf 12416622771)) (node (lf 1135030266232520908) (lf 118761349439570) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3227907) (lf 972885283597484082) (lf 3227907) (lf 3227907))) (node (node (lf 11745222795) (lf 7896107269240841109532) (lf 11745222795) (lf 11745222795)) (node (lf 1441222253865320480) (lf 1004410478975811604) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7047274567) (lf 134152767569932) (lf 7047274567) (lf 7047274567)) (node (lf 3195205) (lf 118760544010310) (lf 3195205) (lf 3195205))) (node (node (lf 12550627467) (lf 7379562416274619760686) (lf 12550627467) (lf 12550627467)) (node (lf 120410282221707) (lf 1004418176765280294) (lf 120410282221707) (lf 120410282221707)) (node (lf 17248952553) (lf 7748542319452104507412) (lf 17248952553) (lf 17248952553)) (lf 3482023)) (node (node (lf 1368227) (lf 7600959383852160712768) (lf 1368227) (lf 1368227)) (node (lf 7852498965) (lf 12348915807) (lf 7852498965) (lf 7852498965)) (node (lf 8255135803) (lf 115454224498724) (lf 8255135803) (lf 8255135803)) (lf 819750800632234030))) (node (node (node (lf 2483200005) (lf 8264952072126085890064) (lf 2483200005) (lf 2483200005)) (node (lf 101717107957911) (lf 107764958093380) (lf 101717107957911) (lf 101717107957911)) (node (lf 12987084341976450695248) (lf 14497079404) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3375385) (lf 1044942878038360132) (lf 3375385) (lf 3375385))) (node (node (lf 5570453523) (lf 8265123215508996046876) (lf 5570453523) (lf 5570453523)) (node (lf 125907840311429) (lf 1044916484390510612) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273269289) (lf 882786895388770324) (lf 57731273269289) (lf 57731273269289)) (node (lf 3457359) (lf 134148204101712) (lf 3457359) (lf 3457359))) (node (node (lf 14832378013) (lf 8265006135112823734324) (lf 14832378013) (lf 14832378013)) (node (lf 1695823) (lf 122608834625578) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 9003001981259928535060) (lf 2007157) (lf 2007157)) (lf 878287698908119056)) (node (node (lf 1035927981531652258) (lf 8043744292016778559552) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8191327264458147414166) (lf 1004423676336767044) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599029) (lf 828760199111524390) (lf 16980599029) (lf 16980599029)) (lf 1080971125033140276))) (node (node (node (lf 13356032135) (lf 7896134284241535614992) (lf 13356032135) (lf 13356032135)) (node (lf 11584834533905444192282) (lf 14966784012) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 942115) (lf 134155384815724) (lf 942115) (lf 942115)) (node (lf 3260709) (lf 115461069832274) (lf 3260709) (lf 3260709))) (node (node (lf 3557007381) (lf 112162668757032) (lf 3557007381) (lf 3557007381)) (node (lf 118211393151111) (lf 108858027065380) (lf 118211393151111) (lf 118211393151111)) (node (lf 7181262891) (lf 8117315071340380995604) (lf 7181262891) (lf 7181262891)) (lf 3424599)) (node (node (lf 1269911) (lf 8855364995867386429492) (lf 1269911) (lf 1269911)) (node (lf 62127843434513) (lf 1004410480989077554) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023639) (lf 14495858724) (lf 2023639) (lf 2023639)) (lf 783715955829489692)) (node (node (lf 1071961176664227982) (lf 8043708267617806041160) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510733373595) (lf 990900776048754758) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105583) (lf 945847186716491814) (lf 2105583) (lf 2105583)) (lf 112163071459363))) (node (node (node (lf 111061010333835) (lf 918829991964557340) (lf 111061010333835) (lf 111061010333835)) (node (lf 2072769) (lf 127556167467020) (lf 2072769) (lf 2072769)) (node (lf 1876069) (lf 7248052236) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 107759387934788) (lf 3424565) (lf 3424565))) (node (node (lf 14429905047) (lf 119860458373160) (lf 14429905047) (lf 14429905047)) (node (lf 15638012103) (lf 7248535588) (lf 15638012103) (lf 15638012103)) (node (lf 16175194287) (lf 101165002522644) (lf 16175194287) (lf 16175194287)) (lf 3514795)) (node (node (lf 532513) (lf 918844287360761910) (lf 532513) (lf 532513)) (node (lf 133605361377491) (lf 122608835559494) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443580633) (lf 12348915748) (lf 16443580633) (lf 16443580633)) (lf 107214597963816)) (node (node (lf 92487031319406406267060242) (lf 1135020369486250062) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 6241869853) (lf 1098989367538212938) (lf 6241869853) (lf 6241869853)) (node (lf 8658067521) (lf 118760409694250) (lf 8658067521) (lf 8658067521)) (lf 113263389466702)))) (node (node (node (node (lf 1335431) (lf 1080987068958376032) (lf 1335431) (lf 1335431)) (node (lf 16443154611) (lf 9298239990318203011150) (lf 16443154611) (lf 16443154611)) (node (lf 1135028616763637916) (lf 1044950569250971730) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3326211) (lf 118759201833010) (lf 3326211) (lf 3326211))) (node (node (lf 13892968591) (lf 927853683893977116) (lf 13892968591) (lf 13892968591)) (node (lf 565315) (lf 1004413777510744084) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 1044942872669356044) (lf 16577798375) (lf 16577798375)) (node (lf 3162439) (lf 1044946171204337738) (lf 3162439) (lf 3162439))) (node (node (lf 1286173) (lf 918844286823890990) (lf 1286173) (lf 1286173)) (node (lf 129207314768011) (lf 1044926379995160614) (lf 129207314768011) (lf 129207314768011)) (node (lf 7852679219) (lf 1044916484390387732) (lf 7852679219) (lf 7852679219)) (lf 3252619)) (node (node (lf 10773132748219717271556) (lf 9298059838636526469184) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12617996332616565440534) (lf 134155385372788) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16980598971) (lf 7248412708) (lf 16980598971) (lf 16980598971)) (lf 963865988708352046))) (node (node (node (lf 1613957) (lf 918844284810625040) (lf 1613957) (lf 1613957)) (node (lf 7010591510958326464662) (lf 127556167467103) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12987084341976450596896) (lf 134154915053663) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3490073) (lf 118760544862278) (lf 3490073) (lf 3490073))) (node (node (lf 12013707411) (lf 9298239962830412316700) (lf 12013707411) (lf 12013707411)) (node (lf 1026932878448541828) (lf 1098959680724262932) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13282128667113555558440) (lf 945837291111481364) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3244369) (lf 9003002015344788996178) (lf 3244369) (lf 3244369))) (node (node (lf 270351) (lf 7896107282434980642868) (lf 270351) (lf 270351)) (node (lf 131405532717255) (lf 14496292906) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936101522781798452) (lf 801731996492808228) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 878301992559493136)) (node (node (lf 57727112241189) (lf 8265123235300205346880) (lf 57727112241189) (lf 57727112241189)) (node (lf 123709622509769) (lf 107759388057668) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980549853) (lf 882806693175001126) (lf 16980549853) (lf 16980549853)) (lf 112162401181750))) (node (node (node (lf 109960827551876) (lf 8043744265628499492880) (lf 109960827551876) (lf 109960827551876)) (node (lf 16845856947) (lf 108864469516300) (lf 16845856947) (lf 16845856947)) (node (lf 1990885) (lf 101165002031116) (lf 1990885) (lf 1990885)) (node (lf 3424553) (lf 14497022060) (lf 3424553) (lf 3424553))) (node (node (lf 98966046916740) (lf 927847081589604392) (lf 98966046916740) (lf 98966046916740)) (node (lf 8486466154191170060422) (lf 12818448420) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788193594314408036) (lf 81369229508628) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3391835)) (node (node (lf 1237135) (lf 9298122882434240004148) (lf 1237135) (lf 1237135)) (node (lf 62128917192721) (lf 118759201955890) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577781975) (lf 891810587452260388) (lf 16577781975) (lf 16577781975)) (lf 900827138327379996)) (node (node (lf 16174817455) (lf 8265105225299742343240) (lf 16174817455) (lf 16174817455)) (node (lf 138003407855771) (lf 122608834936902) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056431) (lf 9002956955159259398182) (lf 2056431) (lf 2056431)) (lf 963875884313002048))) (node (node (node (lf 1206980094170578948) (lf 7600869292068403839004) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 2072733) (lf 134148203995148) (lf 2072733) (lf 2072733)) (node (lf 7047258149) (lf 882796790993436684) (lf 7047258149) (lf 7047258149)) (node (lf 3506487) (lf 8560235113882099269700) (lf 3506487) (lf 3506487))) (node (node (lf 153933775552532) (lf 1008919572671741992) (lf 153933775552532) (lf 153933775552532)) (node (lf 15638143177) (lf 134155384815652) (lf 15638143177) (lf 15638143177)) (node (lf 16040911023) (lf 1044936278552674324) (lf 16040911023) (lf 16040911023)) (lf 3309923)) (node (node (lf 6510092321) (lf 8855337975369133785142) (lf 6510092321) (lf 6510092321)) (node (lf 981902380672499858) (lf 12348809296) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17248886969) (lf 107757508788260) (lf 17248886969) (lf 17248886969)) (lf 113262784528424)) (node (node (lf 133603213631667) (lf 1135024767532761174) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725987057693) (lf 122609640030288) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105597) (lf 120952453726250) (lf 2105597) (lf 2105597)) (lf 123158994116704))))))
set_option maxRecDepth 524288 in
private def p24603 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ada797c481090639e2794c0cb070908c614382309d930a0c7644f218552014404f82e09e3f044408783229e070d7c1a9884a9da71a1c334c72f0cd1396e37786438e52190a2ccc59b0b3211d2708c4d90a0506e60cb81b88deb065c76946a789b60c9419080250b4211d2330c4ed0a251976219809f1e05187634786138dee1bd22c7c4f10bdd162e217828d0b5217ba22bc4590c3a1392165c47f03490aee24d80450595009e0138e5d091e38cc2468e5f0d4e323a11ec58f0baa162a0d8c6010b81069e381865483471b4c3978636834316c42724027804e3984231846108be116c5c381a10036008c03481a308a6115422b851d0a3e394c70882bb1c6635c472f8def191e00cc11e86510c26197433081c7034e094c6e28207037e08b40d880451c7e0bc416f83af075a0912722c69f0d290aee15780270962124a0d1ce5f1ae2068401384b108ee063c24981a30546134415d82f11c9238fc285849709c21b2e22c861d8e0e1c8c37d42bb89a23c7a0d1c4b1004e124c73084771c8a323c01981a31b8a069c33086130ca208f4799820d1c21069e0d08def09a6063c034801b08c6116c0e281c90371068e0d08c8f006637bc26984b1004e124c0c7801b002611dc230845b093206fc76786510c261bec22c82a11c7e0bc416e8313057506860138e6108ee118c230845d034635c40c78f211c6600fc72f802d034233ec01b8f29034e371424c861d0ca2184c37d83971cb61b2c15184d108b1069e0138e610346118c2308d711e5e3c8471981a119f600dc72f818f08ee117422d81b91bde072426981a70ca2184c33081c5072e01c472d86cb9c8a0cac3654f298a3a147c72980cb1c211b2e7948326834337bc6b8818f004e39840d1846308c23cbc7908e33007e00b405f8e110a3e02c423b8e5f0d96068432886130ce207d411680c11ca61bec152845b09a6116424c81bb1b8906860c781a08d9735c40d1846308b62e1c5c581bf1b8a06e40e886ca9e67063c01981a69e63142c26884e09e5f118c2308211041a33ec708803d017e00b2790c0271cc23c8401e8f27873233ea790c1a3004e39842318461005a0e6467d838d0182394a30ac4d309c1068e0d18d710066323a0d1c615034635c2385c6990e071c7c38541a3809637140c88477034518760c884771ae2068e0df81a28c2b35c472f804d1c7e012c6e281bf08ee18541748e488c2b194c30a8703009a38fc24b8f210979009e797861d004e35c42488e330076063c72f847708c6118422d8b871716069c7678209037e371402581b91bde07443658cfb04163844793802d01960e3c7294f2789a60a7c23b846308be00541028c8f04a601b40e382b11e473c8c33046cb88c6118401e802d1e0a02bc02e461d89223c9c71940279ae21244719803b053e11dc30e82b105c6009a30ecd711cbe01a400d84911c6600ec0c7847708c6116c34a869b0c26187433086591d9e06fc6e281b903921b2c6f74f2f8cb2187434d8d71092238cc01d829f08ee0ac42488e33091a3cba794c3970722396c1e88e52847b123c72e818f08ee118c230845f08b62e1c5c58f1b1d9e069c67d81bf0412010405f8dc5040a080c025823d03720974016809702d204cc06c46a79ae200cc730818f08ee118c22f82af09261a9c7948f1b034e384467d8209017e08141298def00da134c0e386610c261c1c29e84e48d4f0a7c230845f0ca2184c353839907260e3467d8e5b1ca603041c183c907a2391403784d106153ca60ca8477091a35c4730820d034d3c762b180f70485009e0138f291c89009e78e80269e5f3924796c2eb1cb9009e14f847708b601a4013801b1e5a39842468e5f1cba35c426882e71c7e0b7419b83090d4e184c32887071d9e12e42704f2d87320e4c1c68cfb1cb6394c7968e3f05ca3922796c02708be008c1c181190702116c00d8013170e2e2c16e83af013205a409a80da9e57063c0d34f2988be009c0118f291c7e0b9c72e848d1cc20e4c1c68e5b1ca60f441c14f2988be116c013802300360b7418e8e4907060bac7298e5d071a12347304f2785d63922792c6a71e471c8c34a4f218a16392278fce5f091e397423b845b00d20a8c724850b1e3e138477483089e3f009c00d833706720b7471f4f1d806a323a78dc4890422069a78cc56301ee0ee22b2c5650ae217ba78bc1270101038e17f806481bb16741f3406781c6005406e406580ce00440324f15885a1132789c56b1e2315f42f744e7894608e402981ba89c7139c22784e29e1f3c1406c4f0d89a21392785c2a705f20af2784c4750a0614942f74f0788a212f2782c0bd017605a2781c50106913bc615382ba800f001c0018ef09e0310cc1a44eff8e461a9a77ec2a7057d1a7e309869e9df702fc06f4ee7854e3b9a77cc7230cc11a8635086a89ddb134c77646cb89a6071230cc6190d953bde00380011deb125c1644ef38c2a1c0a339c6190ce51a8630a86a09de313441844eef854e0af2776c70709c93bae2728ee98d4e1c8c3834ee789220afa772c0bf01c11abe30e86ae9dc71c8c32e4ee18182038276fc6f30c5f1c5c3174edd830204ea76dc0f101ea00b276cc0f301de00b276bc59d02220f9a76ac08701513b4e02b81ba85330a0c14c4ed1821e04441934ecf831e068a766c9cf06be20fa765c359069e27ca764c17f052d) (q (ReplayFast.packedGroup 6 0x1936321864c8c9319243954fbd89463eee02581b89f7313dc28c4fb781d2040a7c9cf9301f93ed608883e89f6705dc7d04fb1861e0fa27d7cf0b1f5b069c2724fab862601da7d4c30f0cb93e9e0c1841308953e96069812a8dc703f432086e29f4705c47d0c5fb05313e7e204844a9f2318c43474415882a3e427cec689053110f62fe82990c3a10f27cdc08906753e6638085129f2f13ac161833c8e371a4438d4f95830e112a7c9c6430c711ace359843e9f23060c2254f8f8c7e1a3a38cc36d07991ace30987188c571acc3154f7383c601927b1c4ef039d3d462518f5c8c6702a431985129e6b164c1e64f1b8dfe1bba78bcf411deb3b7c054473183063c52397c5f702e20a64347861307fe3dfa396c047009205a2319c6330e351ca627a834a8e4f13d428c4725859e0eea391c08901511c862fa83ff08751c7e065853304091c76008801d01c11c5e0cb8f628e2b00c478b41a1890206822cdc42f1ee5163e2cd858e857f0aac15f471385123d42307c42d0c1d0a5e14182968def135c79a46ed85423bd235cc0371e350b2e0c782ca8d4f0aac353419f831e067a0e6c2890399071e0c981c6838b064c0e2430d85460c32349c17b1da910f6212843c858b0a841624233850e08ca0d7c191035d073e14481ce86130a8c18441a5831e06920fbc19503ed0a56141829485270a0c14942b1853e0ac2163c2a1058d0b2615082c8859b0a841664375854a0dd21e7c427079d0cee215833a8d231a4c348466f8d2619ba320c6930c8118ce349863282971bdc0a546478dee191a342c6f70d7118c637b86308c7f1bdc31f400f8d0a003a32dc6850cb518a634286288c371bb430d46e98dda1ba2361c6ed0d85189e37686268e031c5c38a46b78e2e1ada352c7170d4902e639080b88d9f1c8436746778e4219da36bc7210dad1bfe39487268dbf1ca436f46fb8e5e1bea30fc72f0c3d1b7639786dc8da71cbc36946b38e5e1aca340c72f0d0119ee397867a8dfb1c4c38e46e78e261b9a35fc71f0d7d1aae38f86aa8c4b1c7c31246bd8e4a1af2327c7230c9d184639186108d8f1c8c36345d18e62174237dc72d0ba1116637e84588c9f1bec22c464b8e02116231ac6ff08b1052e327814a8c3f192c0a540b98c6a02e2007c61f001d186e30d800e8c2f185c00746118c22003a7c6c335064d3e2e0208efc84af0a1412b4259850a096212dc28504b50f3621383cc874310a41d0439f88520e7a1d1c42907450cf6215833c860f0a8c183430b85460c2a182c2a3060910ee212843a886f109421b4439884a10e27bfc17f1efd0af615382bc81bb10bc06e444d885a11327aec1971eb93d9e1568f669e8305f47a04ec98bfa3b2278fc2ab1e3d3ca62998f289e17121479942bb85420aea76bc48f1e15103e2078ed683af0a440eb43e3885e0f8a15cc2a705710ca6155832886470aac191432185560c821a3c433068d0d162198344869710cc1a54241851e0902122c28f0489091e147824686fb0ab41be4263851a098a0ddc197037506de0cb81b6837b065c0de420183320802101c19904050e16156838486ff0ab41bf41b5832e06d216fc2a905bd0ef621883bc877710c41dd43b988620ee211fc28f047d090e1478242840f0664103420583320812170c2a905c10b7615482dc85b30aa416c42db85520b6a192c2ab06490c9e155832687070ab41c143b588620ed21dbc431076d1126216844887d710bc1f543e7885e0f9a1f2c42f07c90fa621783e89da30aac7684447885a111a222c42d0889112e216844a81370aa404d4f5b855a3d6a78cc4311e313c761478f1c89cf065c2734ee780823b9a7c4c13900cd3e1e07f8f858de218ee390863a9f07142c6b7464d8c9a052a6eac3fb1ed5197e390865e8cfb1c8433e4cd399a6375204dc057095a0b8204bc09b012e00b27c0c469004206e27bfc4250bfa10ea72dc5fd07fa034c7b78e5b1ef13df67b885189b9f373c1c8838d1a11373e69283991cf50e06156838099ab37441cc8cd499a73df466983991b9d3df61c8838d199d3dee1fe8f6a9ef305c47bbc109025539f61c88e7c9eeb0e641c88e7e9ee7046404781688c931a4c3244f6b82fe3daa21fc425087d0af601f82bc9ee313cc27884749edf10940b983fd087526ee4dd836d13813afe0258e8f807a01726efcd371d1e0e3c75f43818a660e026eaccdb1bbe0e3c6ea4f6d958230a41c78bc68703032c1c04f6b884a17f421d861d05313da6025805c8ccf1a1433342bf86560afa7b3c0c107053d9600c802100b93d8e7ac8f5c9ec300f406d8f5f803a01727aec04b03753d6e217843106f93d6625584a70bdd07d60ca81f49eaf0ab406083808b1f18042c74f55855a0e027a9c03d00c53d4604381ce9e973d2c7a64f4f89fe13ec23a4f4d832601b40e3444d8c1611327a5cef90c411a6e2f985b28a2f1bb434d45158a2e14542f74f4988ca119c2d546f5895a1bd27a3c0d702553d162f185df0bba06cc123815f03ad0d2621680950691183e307844a9e8713b4144808703990a5e2fb82969e8310942fc835f08793cfe14f848305613cf624284d3032601b479981c51e773be43284f398b3217fc2f74f2f8c1e3cba79bc56d0afe17ba79ac071038919c639186709e5f10b40c4844c9d2b3cbc24484851d293cbe6c384811b1139de7978e77090e) (ReplayFast.packedGroup 6 0x3b9a333d0bd02aa05745598a9f02762aa455e847909a2421c3588eff0cce196c3838f0d0b5a2a2c54290551e16094c1048c350501436623f8f32986b0a6c5484b959de612ea110c529017e088410249e193be0d4c4f04ab995722e5461a506fa0de3caa5cac57b17290b26022849b05912eee7ad845f1df92ae655c90d917754376051805c98a710b42188c52a1b71aac84e50d9885a10c461a8c5385f60f1a55ccab918a530867c3843a95730e641c68c211571435e2188433009a0bc416d50d5802a0dfa869c5290409433619590cca1a316fc20d50cf8b5a106a531c5ad14c5308685d8c20a19b10bc21983230642004c22e8efca19710c421790b8a19310c4217843305b20b6c232801b0651431e294854ea18b05540ae813a9fc702347f1484385ea40b2298c42d086610c4298884313be0d544ea50c38c4a185a7cccf990d19430614b8fd99fb216ca85dc431085e42ea85fc38d14d942f62938f5aa17703041bf50b9855a3ca2531c13908352946531809b14a140b602682da913b40b444e8894a16f18142c65001a00212f285ac0c91ea942ce3038f94a10f01bc843504580de134482250b189420b72857c6050b0a42b62f28518a1571b2c589444d878a1132854c59d07c5429e0c786b88d4311e43508fe11d9d4296037807aa13f427c30285eea147105c0888420a14304441f5509f8aae0f1a674c20d19d1427603784d1061140ae2b1902aa13701341704eeb80de13447758308a133122c01d8ecea12f0f447b35095891600ec7954a4394862962849c4890a3e069453ec1f50ce21942521ca43073229bc53e857b14a5424626984e4a11f3b8c0d7508d85c60192845c1e709952a861758aa0a113134c0d0508787960c2a77bc1a709c11a8624b850b05d212f2003c339000e1a8477b5085892e12f2841c479092e0ba428584bd1f9e1382840c6a1061109564238254a0ff149c7aa507d8b623c3283dc06d165d3c8e79182b0a0f304e406d507787a20df2838c03b20e141d60089073803a037a838c1a520df1964836c517056141ae070906984fe153a833c06d00f5419677984bca083410415850639fc212f225fc4d30c9d0b2e23f84bf05951bb6328869f0dd941862648584a0bf0bc415e50458ca2196432a8eff0c4e1c0c184807b06ae1382593cfef02552c862478f8a963b1964313807e9633125c1624b138a161382586c3a5160b013416f4ac380e2135c185484980de01fa12acb2120be2b0c5828b1d08fe21241048255006e3cac32a870316261382584c6fd0a7d0be617c82b8960b2c145938849044a2c22582c25507322c3458c82f920892c0624782b8950f032c2998206949f0bf415c4255949e2a1c4248b2120be2b0c1148b270912087458282091e16418432a85b10e0613845808f0b0cb2189c3288ef900663cf47a6806d20ae0954276807b02de1c4c09586470cd93b5e0208ed6a0c3417c561884904123eba82fc4d3160141760cf905b8cb2189c03d505987a2107a82bc06d00fd41562698f4ca0a7189432a4b138a162c4a828c49105793d5e1d28f56a09f00f4826c0c101bd412e248904985f60af2823c2fd208910560518414a08b123c15e50438a4e3d9a4edc28f05160942424c28f051609445844847851e0a4437dc04b03690a1614285950df52106424884113b20d5c423484186be0d4c42048499092276c1aa89eaa0833f2c76745318a620d6c1a688568a6321841a88a0e8a5b14c4296503f99ee39441088d6ea07b061c226503b82ae0faa19dc08d067540e608d85a907cd023e0478091005940d630390349fe7180c7f94f919f220a6281bc1090b2a0962307c1890c1d40d60c18448a067061c78a50318bfa05f41ad843ea05f154407682328c97196c325502d86b20d34458489d86a62272815c0f7077940a60bc8102819303240628168a04f3c1401e80da82e717e40b94fd182f23f42368c59307ea1a6a366c177052d0e6e1cd86cd0da21b7432083cd028603f2812c111062a0fa2811c501013e0d2a7d5c0991f5508c60768230a04304cc782501f8082037a80ec10b07ee3d1a322c0870c8a18bc054501b81a205b4095467f8c7e19fa341c6830255406635b86f29e370fec0bc8f1aa02f02fc100501581ee0eea78dc43b1e3616ca809c2ad05560f92118c5510461404618790109faf14f406b8d368d6b3f5c35a462b8c5602a2808c5d30bae403e1f4900d82b23c02341c6470d05402e32485b2a01305641f45007806a0ac403d90058c521a72801c51b0c9d400677986969fb7060c7ed4fff807a037a7fec03d0e5a00b27fdc72d00b93fe601f8ef09fcf18ec34582989f6316747d8417382e6034c7f38f6e9fef3c1406f4ff586da0e7a7f9c41108953fc60c184131fb53fbe323868e882b14140f5410f8c061052086c10d021e00b27f6c0e702053fae2938f568c6712e43194fe9887e3f9e7c281049fcb18a4388433b89de0cea296c52d0bdd3f8e27781cc897f12fc7f0cef30ca53f7e3478613087d3f76026805e9dab1bcc3178ed484b704242ca825a9fb7182c2254fd98dfe1a227ebc6d707453f56314864a9fa704447d8443d82fe10f27e8c43f1f0a040a7e7cef30e113f3630184111f293f2e32d869c9f930a647e3cf8f02053f1676c82449f8716a41f54fc18aa203b41d14fbf86be10f27cdc4eb1f35))) (q (ReplayFast.packedGroup 6 0x12c258800717be2cdc03684d316261c1c3888ef90cb6071486c81c9041606d404d823514c52b764218b1a957b0b8c031409b886210cc04d44b3892e126424a8b1b09662fbc55e8b11158f0bec01f8666957b10c421982ef05b112ce24b8499157a0e641c78add09652af624b849916362b1c258830b217615ec55e838d09652b7685e8abc81372d6404d8b06958f126424b8a62957b10c42198b1701362f4254dc5d90bce161a544c29b04a1298e218843316ee026c5854a51886210cc528464584323bea28bc1bf1d9d12fe1fd8a188617001c5234221832611e425f41a19fce03fa003c00703422a12003c2210342001c5768ab906162bc428b8c5315a5145e85d838715cd0c2e56390cd15a600d423c8a8909a601b401a830a8647134c841422195f206860038ab903420c8c55e8517044242ec6124517886210cc24c8497153508862178433031e11fc56e8221099a0ca401180130d3e1914019842d14c63b3c32c86530c4e145c7799067056212f45e090d7181e2f7c1ab835f058a0db450a4a63806606fc5928ebf0146298c8334add806611fc31086511d9e06fc5928ebf153f028c8334221854a3be43278f4d0a4214741298b690442315a322c2e321922f7c1748c0e86470c8c0d084d300da00cc55c847f0bd617645528b130a321c1c3878ef90c4e071483381c9014630d40f543238342001c322832295171a743149066864710bc219832108ba0c8c0118013157217ac2ec851909a600cc23f842d085e2a7c32c86550c4e1c0c82b8b1309ca047c2d6841d15152a7e269803308fe3c2c1048b0315ba2a7c5444b038e1e189c82b811f01b12b765898f8b175119160d084d300da00cc55c847f0bb2179c322811f20ae188431486271df21a743888659038a2c4c27084e51d9e3c2c0e485ad037e12e410482b117522c5402587fb03720bec15984670a9e1612322c1a109a600cc55c847f0c8a415c31086290c4e3be4388865920aa2c4c2728f0b04a616b41048b8105360a02322c00703422ae432284d300da00cc55c847f0bd61764216842f0a322a2c2858b130e0e1c3c77c8627038a419c0e480a303d609dc14d8b8f15ba28bc1f98a309517134c036803308fe301c58187070e1e3be431381c51516419a581c4d30802139254fc4d300da00cc23f86950d3a1a6477c86290e0607148338b13151707240518b81053607aa322c4d300da00cc23f818f07da42ec54b832b15162a2434a869d0d323be4314870320aa07148338b13021205bc322812a95172ebc5d48bc717de0a9428e90aa8343001c0d08a8a8c47138c0d38f0a83432d2455c81a1153e2d0c31185eb0bb2146459d850b15ba138c388865b1e162b8e104806695bb10b421783f907fe28aa54fcee71659188e019847f085e10cc54f8622834306845964a9f8cb21954313870300fe01a419484cd16262cea0d0c11f006611fc21784330272088c5a186230cb21954313870300fe01a419484cd08ba11b427281a10b5a153c5a64623806611fc21884331d9e06fc581803d0136012c3fd805d166e0b8c051849701022cec311850b1729298e313865921b2082406f44b586720b221b7d00500fd0c2e216842f17e9001e839830b06de2a7c5bd84d100de0a8c0038ab908f242ec56e8ae31d9e3c2c0df8209096a43845318ee71709438623c8c150966437e79883390e0e433e77f909c94c7063c28e8a62896b134423c84b509c21c3c31390a501463c32531c479085a10bc531845695c70c2c1b78b7b000e2a7c55c847915c63cc4383870f1dfe145c84e8a8906722b4c86b8ad8a0e70c2c54b836e95bb10b421786590caa189c56e4f0d807a3d7c06f4b7b96f63b9e09c822300cd2fd634e86990c522b76381807f09ca047c867400780662b740198035153e2ae40038ad2953f2a7c0198af8953f2a7c5fa4b9988fe3b3a54fc03d153e41cc55c803d00de017403180a300f618a434e8b99178211f45444b9985f630ea54fc06f054642ec6128ab904122e6410c8af916d2063c01990d9016e194432c86110c4e010c01e805d014601ea54dcbdf01362c9254bc139085a10bc8684007a1ae2b6457182e9000d2a2615882e705d62f344218c0287974014158436f953e0dbc55c8a89154a0ce41748abd08f2142c84e8b950d510dbe557884315350c2e185836f15662a7c56083cb07262a5a544c4310866126424b8a8901362a6a1e5cab9155e3b9c55483cb154a0bec78690d715353c36217843305d20ce44eb4ee79eb6117c824436f86160dbc7738c5321763c32843d0d717a13c36620838918313b9e1b7830b1dce0e1c85d83931851210e218843310853b9e85d8bc707122eba5f7c4310866126424b8b0f01362e8a5f1c4d117812c6e21884331636026c5ea47fb807a199e0258062896710c42198b2901362f8a1b7c3332176307455c85eb0bb210c42178c47180e14642858a0306da27f2185cab90cce3b9c5f78f0d176e0cbc01a8ab9217a307403785eb0bb210c4623830b06da0dbc28c89fc86df142c603430b89a211f41518431085e1fec4fc830b06de3bfc35786950e0e18d415884b309c13c365f7806f217a0cbc786847d006a0e1c5ff82eb05621a74314807f085a10bc1fb83fd14013c3685e842d085e2ebc1e58a0107f60ff4502827f11452fbe85e8be917de0e1c5d24ee78666) (q (ReplayFast.packedGroup 6 0x8c06d46ef81a610042fa86eea27f0d3c4a3513d8bca03dc89e902b05523d3c0cb8199048d44f627d84ff0bca0ab48948f4f032e091a84dd09b060119fe817867f205144ee24e84ca858702341a682c2a27305c414c513788ce11b4281495781a605dc20082970d161a3c31d864712ad44d60a783b8850b0a1434340f38486090407981b883ff177c2f281ff226344c41234f4782123d1a899c3c5206544c60ab8262a06f065c0cc82408ddf05b421d86f10dde18ec321895792ae03fa341d03702121a0a594c4fd16513e1e1fe80d31f0e10e2897c4131f2944b62f685eb1e0a036a0d0c17701a20682895c2ad05520ed2894c199055a14cc23a5127855e0cc26b2c20f1ac93dbe0bc80d31f0e3dba892c5d70bca150c1258588a2473b6c1dd512183da14d288fc1ff0a6944760d58cd28c830eec32083b49d2f3ab473982e71d2d446e1f581570779446606a88c4a22f039c8145115811a0b0e07682c28c93164c08585b30c9204aa19ec0e91abd0b0e161855106793f462fa8fd0a187393471e82e71c5d2496861807e924724941aa8922a2270dac1de511181ee091a6b3c1891fe523ce21a88f2997303b41d0488581a6035444246b78bae179435b424f8bae1794127858696b32d6465c8d671b612dee5bd8da1197a083c6b1510f809a0d1a6b3c20f0422359a886c2e51b09442e1338273040938ae2fa83fb08751ad60a683e6867b1ad419e46db9702367236cc18116911ade1e285848c8303c41c143a381ce0b0c2a883a30db21b6c35b86411c5604fc0814b81970235fa884c0e71fa1441e7c78b3a998717e421f44378bf210da65ccb5919852da65b48cb8a20b101c1f45103869e26c2880c2cf0a0543fe2fb8d5ea1fb17f47e84fe782ee03447f38100a1f7031c0b450f98bf20d647e850f78bfa357a87ac11b02260e0a879c0f7048943c61e0858ca1df18ec080508fa11e1942820c03b208143b60a783baa1d7053c78a50e99996083466d4e259a5e082c71250e7818e42c2872c6df0d11438e01990df20cd4386019807d21bf414c767506d8b0641b27e4c0d101f504f617f8062820b00dc7674101820a04f40804957828604aa41cc95710720d544b34d9191be0d4c471405380a606ea6afc1771f9132e66c88cb9041e357a86ac71f048d433620585c0a193046c13150bf80ae06e24d9c9b3069a271285ac05507560b7a858c25d040942ae2c98f1aa107177c2eb9082a12734345c78d38a10710442e050738026006c031506d8af6124a7ebc177069a3f5a812c04b0092091a80ac20f1a7d40460bb8fd6a00b3e1c21f4fe98aa23f7e16183a29faf17f4040cfdf1d9101f6040800300f93f4e17b804d21613efe02682dc9f6340041584f9fa17a42d27cbc1791fd12eee0bd8bba9e6312147984f7f80661a827adc20d21252c4e23c8b129e9b08a40334f1b8bea3c6a79dc4011fad1c5e42387169e5300cc7674ed3844e276a75fc4791e6138ae1a78f969c4705f47df4ce78916339a70dc1831f3d362e20690249a6b05c414b4ced88163ec2674c40d1fa51bde0c986f68e530254394440f885e103a673c03b056130d617482eb1af523ce479835511f1303e03684d303892fe61e8832697eb0fbc7bf4bef862602641a34a4f809a0bd47a949d78ac6405242dc49d093e17ba42cc48f149d211642c89e5108a0d544eb484190b621025f1c11107cd216642c835b06a2285242cc863069a2162433c05505b521760ab814f0275216e42e885b06a20d7450d485b90ba216c1a7886697bf1364194485d86b60d641a6885c97a3129416e405180a205a2425c84b10a20d444f9484b86b60d344254bcd979a0d6c1ac8852979b21441ae8a0697770a4c7698712974b037c09d4091830202440b44b8f87260e6469a4b8185ce0bac6c541af893206ba5bdcb7b041608447114b7b99d2348a5b4cb69041a082c68a4b6999ce084470d4b5996b238ac1088cec96b308341058d38969b09540df8b908a5b14b41024b49886602540b44b3b82ee03fa59bc3fd1a592cb606980d510f12ca627c8474964b10141879011089605340a883e90bbe3c0258dc08906ae13ac19e4b1780ea0f5c1934b158bae177c2e04b118bfe1612585d0bf14b92c1e19c89f49607147c0fa4ac98422083c5644a57886210bc86a8bba8d7312c452b86b914e52be610d820295bb082c5764ad98af62e0252bc57b0962295c35cc09b000d19d60c786b91e761bda04dc09b217a19d41c78af9183119d604d8ad908b32ecc2bd8b7081372b7423f818f15b2026c15084b3086210bc2198675161e2f1c1088391175e0ab4794837f1eb62d5c058802308ce146c2368329174a3d7411681f50ce62f8c22c467595ba00dc23f8ad9019a026c218842f07320b9c7b68b29055a3ca41bf8f5b16d602c400e84670a36082c33a81f5045a06ea33ad06d0ce92b7656c8add15a60e6457f4add95ba42f45734add95b20e3c5694ad995b2117c2488f5b15ba2bfc1c88ae695bb026c56c845f1eb6124456e90cd160e0e445814ad98136412456c90cd15da11fc5f68a731806437c61d4b0788fe29b45f48bff21be3092581cbf91502438462b4af98af62e1256ecadd18960e4460e4add872e0e2c6144ad995b242f4617839718812b666178a6387163062528c0230651026e56e8bcd14a22b745888ad908fe) (ReplayFast.packedGroup 6 0x18368238c50817b02f45fb842b084e31542688305073b3bfc3838ebe817b47845e28041017a0cac62a82bf23522c8423b91e918a21c242858615169502f68f08bc5017a46a417d8c3e817b0e7418780bd187e47845e282fb0856109462a91e1178a3b5c628850b1436276430282e90a322f445f040bd98aa31248f08bc50082183476b8c510a1610ac05e80dd8c0e3e9a05ed15101b602f41f380dd0ba6177c28c88b10802287a306c445206a111c2e991510d690e7661f839d23c22f1462a80410856109c2148ed718a2142c3068a0d142e0efc7f891412361183662a91e1178a3b5c628850b073a109c21483130c1a47ac511460d98aa47845e28ed718a2142c02082a71482108c1df8eef08c618341a082d7005a017c0578f048c1b109c5f08d5d05d2279a1cecc55189247845e28041054e0334520842b084e108c0a085c7085210945108a15102e0c4c76d8c3f1dae31442858a2b09ea14642ea86010c1a28b44df8401053222dc345812d02661b3c0b4839d0682444a8f7c60b088947b64e889c9139e47ae3058726a3d30b8c8f08bc50856109435e83610a16216462851e5885610948f251e1a3c200f457e842b084a339c34a86970d3e1af41b180a300ba479e2158429008601341638be0a3cb339c8f1c6bf06c54756215842523a947861728c3f149e2f820fac52103e9477e1af835712a920fe41f89cf06aa27228eec5410a8e2ca28dac28f0ab217ba256c5fb2369015e02b84aca3b7131426084749abb182c27a844b02a20d2a672cd5d0422083467244ad895a0b728ecc55f0775357665b820f1ab9475e297852b0bdd475667383610d7f1afc34c51d38a4a148c2f751d18b3e098a7b1c4c90a312e2e0468f62970f2e2c5c381688e2713bc0d58712a39f04ac3218689052502062fd817f06b202028e6c5550aa611d28e5c55723930b3c392815f06953e460bd8f9101511ace7c78ec88cc31acc33051c78b8a0a628e2c4c3238947062fc91c0a38b131c2cc51c38bfe17028e0c17d06be10fa636cc59041e31b28dfc541162130c612a8ae9037e30c28dec1ab046546ee1d7805505bd46e62ab83baa36f181c1e28444a36b13b40438632a2930b648a491b3895217ba8d8c333065211747778334a35f005c00f8060a35b05ec14c4ec19d823a4a8d5c061008e01341a551a980823bc28d3c5f71fb21b328d2c66d0a3143562ef85d30a313f8e07b89d71e3242fc86a466d898a13042cc433b9fc60cec342866c8d731ae455c519f8c0e3c521b8c4a105ee132a007c2a506121ac4357800f06e218d2861c2a9233d22361fe83ef111938b68618e2d1c6e0b94720518589164612882c59d2209468e2428f28a267181c89950f38ac643ca85fc4ad217d362e2d28d8aa0d708a4835463386ba18ca8d0c1bf1b89467e2528474a33b39346e181bf1add2a2e54582b0a0bb00cc0df905ca333005400e8062a253070432f868a9d9744a478c4eada3323b2c1a689f49bfb005c00f80629bb306fc7604bd1809a2f42651cd991bb2328c6fe8ead08fe06fc871519b893a140a8c6d18d19a546667658a06a31b46341758cbf1d8144b601e912ca32f040c8cacf8f0525464e252833f1f7d460e0259182a32301d41ee811ca0e3122c8384da5997e3b040df8da49d833b041c78d38a31f0c7420c4cbf871a0e6465f81bf1a514636669854d2317333c0df8f751d25462665f8da59b4a331a65fc38d073232fa6e6c5fb1abd333e65b8ccf037e343263fcd7f1b9a06fc73a44a798fe31c40df8c9e836f129c0db497181d225c26acc4d109a637aa6aac8eb11de0d4c478497f92fe27426a8cd591aa20e346aa518799e2340c1c68cf89f9742547e58ce6a30b120c23e8dae9d2311fc242848b1d21460e25381b8a30306fc01d82caa2ff129c0e981b8a2fb12648bdc1bf059539661d783ea9c6338c41cc838f1cb138c671d83911c6136961c78da48a9b360465b83911b1115162a685451ee145e63f291778ffa0d6440047538f121de47bd8752a23b25dc88e891e9b53121423c8da8a2b714cc8ad505d80da41728bac485034945ce24590e2a2e3120c74a516f8bca44ac1da83771e9d451e0bb9146a2db26a44d3835913293e662fd8f991f4538b686182eb05d238b28a3c179228d45ae24290e2a20717b42f58d0b81920dfa4d9cd27071a342a4cbc9b31336265c4ce49b393660d64881516988fe438a820c48b208125fe1a989c88a2317ec288497992fa25fc1a98978932f0d4c4cb4b3781a62cda8b3c61d1d9145962a48586a2c715242c4471b861e0d1a287c5fb0a1e1c6c7d05101894a44028b0c41106693e962008fa4a2bf00f405e80daa2bb0bac23e9040a2ab05b40689154a2b7032c1c1483f909620fa876d0ed1e2945661af89a8a2af0534225511b8bbe179488d515583de1a0a8a9c5ed0bd61794123816922a642c2877c0d121dd454e2f685eb018643ea8a8c0c101b5453e25282e09ad333141078d68a29b02541a34cef841a33ba048c09101b1452e4a2894307e22502712ce251b51452625282d8a273116c89c497b81d2039c4bd5123a256448a8a3c16d111d45164d489a706a6268289cc45d0a0504a60b891391fde04a20dec5ed0bbe17ac2eb81bca287136419248f391e620a2100c0c704ba0802118c1ef046106f67ac81bca25303dc8948246a283)))) (q (q (ReplayFast.packedGroup 6 0x1864306802c858b0b8c778400b800202f4162800a8d8b181428c46c18c0a155c2c2460d81620dd228bc04d143d114e00e80da858b117c23b82c508a6142c57b86c1084e109428b860d139e10244e6451794f6311428b86510d3e285c5ee839707122aec61c8f571845145e0198f33172e0824108820d15762d9c05f8203046a145c59146c188a6142c17d8c3888a711dc215842508a60d8435d869f142e02445ee82ef1871114e229848f06c5114e162811f08ee10ac213842505660d8430686c50d82196c3738453012229ec62284030a7a3cca229c427084a2bdc57785b108050b16247845f0856109c21282c515ee292c28583610d761b0434f8eff0dce285c4588ad715b6114c1b1832b15de0e242d8840315ca049c5ce8a8288a70bbc5754363885610948f642c5891e116c162803f14f6142c2158427084a0d8c77883610d761a7c77f8a17060a29845328fbf23260c3c4f289e70c1614621b1c2fb14e10b1623b80910856109416286510cb21a7c3618a1706c62f74051803f05e23f72162c477012211dc79982090422083455d82c516cd024621584250a160d8435e86c30e121c1427084510975002e000848f017a29e4048848f0016310c22986c780820e5c55b44539de20bec61942c79e16429c1048ee1156d002e2478af50dca313c0058f0b214e08241068ab716ca0b160208ee48017123c57a8033189e11dc3288655208a1a7c363870317e200fc778848f189e11dc215842708520bc45ed82c5058e1144229800b09ca0dd42d69059183d1b960198c4f085610a408f86e51886225432886590d3e189c03f8009058e00fc5ed82f11de122568538139156d1b9608f8033084e10942d884030dd618a482b8b468123123c57a8a790066313c23b842b084e10a421282b3056e024408f860d188616c420186e50dd61a7c314807f00fa002405182c71fba2f6a306c427084a103420989e4812329e40198c4f01220cac5f890451e16429c1048067156d024653c842b084e310c1998389183e024444a830f113102460939151156d00060008bbf0c1a02f452d8091085610945688a7f152a429c10886590d860d8c1b080a30a0a2cc479e81c903d60a6c5b74a7f95a2024453f80a302723d8253fc033085610941b186c50c5229fa5f0c01300b91ba6775853d1e15183600080bd084e10945da8be117722efc56885b114b6183438787110dd2196c2018f0b214e047c1048067152918365df80910b620e245d68477085610a421284e508a22fdc1b186bb0d3e0b145d0860d17612fde051806505fe2ec2306c2f30c192f8600080bd176a024422f8bbf08561094285838906c22eb435d869f142e2e841cb8a951eae2ec25e2c42b084a142c1b04b558d461a7c3558695060e000c15848b18856109c4584a4594d629145308f5714e129061828c4e800302f40488493000201340218b55085610a41c68bc50d2a1a7c1638ad714822f3a5e2cce71e7e00d4525400180023a3c5e2839915052f160008ce70d3a196c85380e315592d560008af719ce1a5434e865b0d3e2d5474790a715752d562158429008601341638bdc8003028c22f842b085210941cc838d16aa47941b186bb0d7a1a7c34b8f3f00020b1c56b8a8315ca2e767ab8aea96ab028c23b842b084a11548f182b088ab00ec57b409188b60b8c048845505d60b946198bdb160a0e945a5c38d183d1156171806505c602445dc82e917422ec422d8b05074a2eb47df804d216a025422a80af146e108c1c890271529115651b846308c2108c0c08169021a00f457e409188aa2efc56882e308ee2ec404886590caa189c3818a5b006629fc1ae8b218c2a2cc2048cbbf15a228dc22f842314b6429c7858a950412083401e8f5316aa4664071804921ce024258cd19901b52bf61c88a94957f3d4c54a4a7fa0ce2cc2306c45f08b629fa22ac2e308c6118422f845b08460b9422a860d17a628ec7e9804d071a305c8dd839907262ab47b38c2d007a03041e9802d013205a409a915094ff0e9416f801d1ea918363068ad714820e345e74a418076117c23b8a610d9e4254822839307322f245eb909715311b3e1048211209e2a62306c45b160a0e941c68399149e2a9a22ac45b17ba30e458283a5071a308a182c42b084e134418240bd817a2f1430684550d9e1aec34f91e7017a2f1401f8a1717c2287e1788062942f10ac2148b188d9f02f45e28455085610941b180a30d9e314417e80648d9f1154212842b143d02f661f84550d9e02f422a842b084a1a5c35e8361142e0bfc62846cf99ce2bf205ecc3f017a31442c18b9c817b1154212842b017a2afc01c8c3f0d9e11dc15886970d7a287e1b08a178a163152367c0bd157e1b3c1ca8c488d9f02f455f8455071e309c21584270852109436786950d2e1a7c35e83610a0a31542858c51142e287c5f083a513be10144ee4a1f885610a416284950995285e2148425139e0f044e548b180de0c1a367c0bd157e115401c8f3f18a9115605e8abf05c611545e282eb05ca314461f8be109422c141d2838f184d115622a8a7e86cf0d9c0518fdc88ab02f455f82e3007e315421584270852411c7778ef118a2116c174850b17c230fc0268b05074a309c05a86b50c320dd41c5845518922c4c1958707219e2fda35ac42b084a1b041b380a300c102f68f08bc5017a) (q (ReplayFast.packedGroup 6 0x2adc1bec0411ddd0bce0a485c71abd0bb630291a50b8107ee0718c428123001405e842b084e108c0a08149085210945068a210122288c7ed8d5d09ea182c45982c10896054c1e289dd01a603f431e86a505da0e341c98c1b23ae0df2048c427084a10a451083c5216627741ae885e80e7109c214842507da01cc04881fb1442104c459812b81a605140a08149025507ee2158429084a10141878a0e812307ec05e80050c6a0f4417f8c1f05f60242177c2ef05e62d2c5dc463580e61836213842913f107ee0398427085212dc0fd89f8896f10a421289fa83f70f541e884b700e60fb400080bd0882101c20482ab0856108c21489ef0ff227fc450831b0a7a25248e680d303f62ca41a581650bdd07ee0a084290a6a07b40fd8683132112de0398427085210944fd89f907ae0f541e88073000a000405e84230886110415c84b706820cfc30690b502d218d451b460d884612842548a3f0bdd12de21182d92292128451f40738c1a12dc039832b000a2ee42c18b6e8c3312841a54073878201ca1b0c399071a457c55340738c1a0d8435a807300ea0ca40ac86cf074a0d2c27a83c3084e109400280010c311b3e30683610d6a01cc03a832902b2055c1558001017a1b0c1a583a905aa1094213881702b6108c3678399071a04bc55346b58c1a0aac00080bd0856109c2118425029e05440a98443102e285435a86c306960ea416a8399071a2a9c09a86cf9e72106a361c5e5067e0ef235ac001000a18342158427084a110c50a8151074a0d2c27a83c30c332794172913b17b501ce3068361017a10ac2138423084a18641d386b506522854190801300e6104c1cc9151146605a235ac619074a1ad40b285ed06951ad63068619074e0e9415580bd084e108c212816900e60f0440b83990d6a1aee1e189e48d6b108c1728a9901823ff230cc60d06c202f430c8321071a109c211842514721ad45e78a0105ca0efc4e646198c3218341b082ab000a000405e842b084e108c212838d183e28e41e08817142a127c18986b5077a00f476d46b587560d040b4412b81fa18e4321812a8d5f0e64553460d8782183231ac38d1471186605e8399071a2a9a306c60d063a02f4000800506c2186435783d507a20e641c68aa7183e10943fe8a39084618d2306c0bd000200141b086190c1a1abe1ea83d1055610ac2118425080a102c1878807143a0e641c6853d183e28e45538955093e1aba30cc3d507a20d841558005000202f42158423084a1864195840508160c3c5dc8a37175a201c50e8391093e14f454a89550d5f08742be85350c47216c23a46198782183430c80bd000200141e88623175a0e4454a8a3717720f541b08423084a0c741e186ad0c6b00f431a46ada2ee1fba31ac2ab093e3b6c1de833f1e21188e7c582f9183e0e4455b461987860f5400082b90c1a28dc21184f5213d127e24f855b08e90d861b08315063618362158425078227ca25bc3c106cf109c2128a0086c310ac213842507822854162c311140102461c68bb8800b02f4002847b012212dc1b080bd000a0b141b38ad089bf076c85f4367858a01341718abf09be0b8c285842b084a429c32c86c306cd137e162850b08f600f454a90a70caa1c0c59044b7896e0d861b080bd000a0b1400084df05d241245d044df817a001423d809086c3001430686190a1610ac21283610d761a7c26f8bd28c330ba45e9460d817a00141628bb1096f000482f44558b62138a162c2eb178a1aec35e869f0d2e137c1cc8f3f071a00d41624005817a11ec00284b7177e0bac61c839307320e346228abb184618341d28bdd142e1a7c34a845505611836060837f07a20cc2272c42b084e2d5226fc2e9142d12de000904918710e763038444861b00fc77e4005800a000461c82fb0571001600280bd08f6109c2148bbf14f600d4166838d056230e45f98c230d2a0e4c34f8c45142e0f445ee83a513f10b3601a88b11e4a0ac2163c6bf05610b165358a4514c2119c53882b785ea2c32006c42b084e01c426b830c801710ac2138429084a28841678a14800b000417182eb05722efa000c0bd0002123c0058005189e0ba45ee804d007e2af2002c48f000a30cc00682e31ff10036247800515ea117c23b842b08520adc006832b14f2310c01983890b62307c16286510cb2195434f86270e061394271839708a20d7455b807b1eae00241668bda858b429c7858ab704124132006cbf1060a1ac43568eff0cb61864383800d183e0b1483e8c42858b29e444a82c6801b109c214851d07120dd46218391016202dc55b8b6502720874070400585c611dc174850b058a0e7401f8389000a2f245f58391149e2a72002c51d054a109c21484d1060a137c35886ad0d5e196c30c8375072214f40068005016218d425b917515de41e4541439d88b6188c1ce860d060a3bfc3838f308c1b2fac5868bc889bf13441828ee909bd0e765f3839d06090b1617482e3058a3fe422d862308be0adc195860c8c472b5c5758b0d15c9183628586231f7e0c3c306462394c22f5c5e785b10d9e188a306cb050c1a1ad460b8f670dcb0e5c55646b58b6201342858427084a0e9453584e30d6a1c44373865b0806429c785811f15c62a9a306cc1b074a30b2162c50b05d20b8c231846108b6109c214851d007e0e24162832b17ae01347df86b50626) (ReplayFast.packedGroup 6 0x10a421389b70e6222cc30c86430d1234d230cc14502823e92162c07301ea0b14797842b084e05140a08619059e26bc8cf86070306111445683ed01a6473a30cd19f029e46e2305c073000a30ca297c9cd109e0d7450142c581ea01cc03281bd8c0e40ca095c03d22a103d6000842b084e109450a80f5025606f41a08a01057a0cc20dec427084a28042158427084a28540de8f010852288409583ad05aa03d440b82ad00e600140008423062211d42978c33099618142f791b5120e0a4412a898b035624aa0dec427084a03d42158a1500e6001400081bc8257109421380f5085628541568073000a0004095834b037b13d489d8c32825710942138817085628542148a2100e600040af91d9077617942ad8345058a11d207ac425084e01cc00080bd14021094213842b142a002c811892b085228844eb898b102e0ab45f7812b02be3b6c07a834b056a06f401e890705db06ac66a412ba3b21c942f2855b068a0246188847480e710ac2138429084a01cc048812b1442285417683a5068a453427a886314560d7435d42ed80e602442158427084a04ac50a84291442093c00582ed1e020254032436186c21abc5d64361871a2bf2177cc1f071a0e4430542ed884a04ac048842700e610a4510842b142a093c00589e505aa0b5c1d5865d102e20640028001017a17b427a8a2b06ba218c1778b4905da22dc08682bd007a3eec483837123190bb62138425012204ac0398429144210ac50a824f001613d40028001017a047c176827d12c2035c0338619156d0bbe21381490b8e10940c08185116e26fc176827d03422582176c427084a22dc516841b0802225431a424f868a0d1c2f2815f077904ae0398005017a04ac176824f05de0be61a283470bbe05641f5424f825601cc17c834500e604ac17c8705055a02440008425049e102c17983770ffa2ca217cc2f505d90bce214842512b61c12127c2ed0256024403980bd085210941e18a290a7a257417a84f50cba453417f824f03d50bb6095809100e60004214842512aa0bb415682f306c228a441082f886c304ac039809112aa0bb417984f5055a000421283610e0a102c25b86ad05f10d86039812b0122255417682f309fa00042148425074a0b7c0088eef13f6102c19642f388521094780834502b20e945148ced13f50bb64aa812b012201cc0008425143e0bb415483611e020bcc0ac8821147316741f5436180e6177c1f590a1025602444aa8a1f05da13d4002800106c202f250fc6cf085210944c8ca2912b7102c4fd495581220f1c039895b000202440958955084a0bb4154899105e61ff4311840d0ed52646000812b017a0014039895b05da177c85083eb09ea0d8615e836106e22ee24adc00100e602440958425055a0f1c1d28377068a453427a8b290fde1d341ae881c90c30d148a684f510c20d7451349558d9e1c141d283c68e0b0d141a385df20111b3e1f183e50bbe4032095c09100e6001400080bd085610a42128a0f100e20241e18557025618d436783e307ca07ec0ab84a107791b3e05e8001000a10a4212842b0122283c3678a1d078604ac31a807306ee4124215842513b220244038623115e3ed42d291db065e3ab2095c3ed085610940488705081a04ac45748b1a08a3c2a3fcc11b1f851c162128091085627ca367c42b084a02440028001017a1b3c373c40b13e51b3e21484250856283c1e1859d0c6a15f42e042f986ee2ca2048c0730782024436782f9085610a45098b2513fd1b3e30380911c360f04039842b08521b3c0a68151088606241f485df1e0222ac4ab89ac8d9f0f0430380911c36112c20286230d8f10a4450462381a605140a081491f263e92048c3c1017a109c0a281410b8e10a44fc8091082610444598a250a7a256c13789b71f4a190c7ce42f98c060be22d0c6431f490be6203915722090bce1a28f01074a0b540ac81fb07d50bb688d834483f716842d2847480e70bb41e08073000a02f41798c4303f60e4c5dc41fb80e600141798c4303f6000405e86c71df90bce0fd800105f201cc05e82f30c4610ac21281fb13e6109c500831d0ffa0bb403982ab000202f421183a506f20f741bb8b290d9e0e4c1a58ab1147a05447fe4623871a0e4c60d42f3817a01cc0fd82ed085610944f98bb5177e16c41c48a09175a2c541d2834b012a2fdc42842ed83f610a421289fb078a0bb40fd80730556001400080bd084e108c21486350ff227e44e5831b0c0e15ac2258f9502a621341ae89fd09ea476c2d085ee85db07ec215842913dd07ee31182f3061e001403982ed085210942158a0f216607ea176c429084a10ac179830f0c46283c40180730556181c1e290b31c36275442b88ab06ba10045088a1321060bb2311c3c10dce0bcc187831500e6000405e842b08461094403857d0e0a28f4311889598360e341c88bb51dae2ac2311c2ab0c451c16215842505e60c3c373857d100e0c541558001017a108c1c98389209228dc5d6862387b60ddc31146e780e6001400080bd078618d2367c399072e2ed235acbdb05ca2ee2352c09506950bce03980910556001400080bd0856109c211842507860f0440b8a15062218d42c1857d05e626fc145861909ea476c8eb8b8307122e3230cc425084e27942158a1514560d744318095099644ec30c463598860e4c1cb860b9772))) (q (q (ReplayFast.packedGroup 6 0x13e40008427084a205c861849106622802005c00507860034005800480e713f416a834a80a71ad417582e91741002e0008427084a15ec1e0857713ca014c1a582d50016017e5c982eb16dd014e4f284fd067e002c716400d800a00042138423084a00341e180530af615dc51a8b9323a60ba419f8b74801b001421384251e020d1c27a82cf001a014e1e089e4801b00042bb8427084a00341e08a2a801b000429385290a36003428582eb20962efa006c42708522fc45b28c1f016e0dd436486ab1481001600084270852001402f80530a3614a429380f5067e2fac60b8b5f016e0dd436486ab001a2cfa029c5e5225613e40008641059e0b5c19f805309223bbc00b90c280a713d4000842700a62ca42468c39030a02f416689e680bf0014000842708461094780834b00e60b3c16a82d70016014c02f848d0a3206144f2844520661cc42978411012106160c28bb081233cbc21389991132255c4f4405f80020aac213842308ea136c188836720663c5429781530aca1462029c427084a005c40b903300bd002e15584911dde0ae400b8090800b002c780834b061e0b3c029800480e7474c29382d0800b0d2c16b82d5059e3c0418d830f05560004211842500e6001423a834105a3148c0b083b8800b109400b80050ffa40f402f40738556149c1e88475088a1ff2029c00109222ec40008c39091a06141b1850b1865002e000842500a6002c248848d00e60c3c1e8833f088a182c18089ce859b142c5dc400b8002014c29385e5225613e427e800b08e901ce0008491091a01cc5d880bd830a02f41828bf115b6142c8ea418585d630ca05eceff0d2a1aa435e8bc519ce2bd2039c001091a124423b8bf3177e313c17582cd14f5014e2f2860d01e9002e2ef84250016055c0a78f150ffa0c3c72c83468017005c27a85ed0bbe179421283bb07721c9419f8eef000a2c943f7881d06ba1d340058b4907a60cba005c425164a000429b85cd029a06141f48ced0fc20fb48d38820800b1ff440087e520660d743a24001817a000400280730016014c17782f31e2a054418f82d11e020d1c61982cf096d0d060fd85ef1e02156c18d8474863f014c03982f30016111420384050e623cbc21589f71342255c44f42f98bae17548e442f38c0e014a177c0530c0e014c039800b088a10143988f2f05de05140a084291346228469a8fef1f490bbe029807300161114203840505db10a44ff42d186ee0c7a029c07305de014c00282f71865014e16882ad00a602f4039800b06f20c7c32e800518660bbc0008423085210943828345068e0f4c2f285ed02a2057c04c872505e620444948a29165214f41bd895d1ffa44944818f5105da261a168c0bd00e6002c1bc831f00a60be405e807300160de418f80530d9e0fb41b080cd05de0004214842505520b3c168881103f60d0485088b5132210a4212881102821fe478089930bca2ca4890868286f30bbc039800507590dde1878efd00821b9461683d1155a0e4460b4115822a00b218fcbb1071a0e4c60b83d118590aee2158425066227ca029c0bd00020014039800b05de0eb421584251012201c2148a0f084630cc7e982bb00a60edc1da836102ae053c0b080f1093e0fac18f8ffc80a710a4212842b141e002c05e8001000a01cc17783ad100e0b8c21189d70602260c15d8053007a23fc7a886e519aa30b40d583d1124e1aec148916f143a14ec79b8b7916de0b3452a40538002002c177842b084a001403983ad06020aec2148a0f06ee202440386ad02ae3b6c02983e9063e130c23a42bb885610944048807098607ea029c429084a10ac50786ad017a0014039800b05de0eb418089d706f20f4435d8a1d0a76130c02982bb09cb10344f942bb8856109417782e300e602f421488af01b6034c66a8a95153a2a6427282ba8d77002c21584250dcd1ab60398429084a10ac8dc8a0e875b0bf461942ef80e60004215842505de27641d683b3857a182a1d6c3ad00e600142508c32875b3efc177c00b00e6000421282ef055a0ecc1bb83ad0fde2ca435682d503f611d418d84dc8d5b2ca41a2834b0636057c8ec8474875b0bbc00583b306ee0ab40398001075a182c15c8eef061e005c59483448c172ec41728bd2875b0bbc00583b306ee0ab4000842505aa0eb4187831b0ffa11d21d6c60b07660b5417783ad00160ab40398001084628ec25b8f01012a132c30285ef235e07ea25bc4f522750ece0058429084a277c25b830f0766182c31ac4a116090ece214842510c10bbe0058429084a0ecc177830f13f50bbe0058005000202f431a83eb02b23c0427a913b05dd18d60058429084a0ecc4088813000a000405e85df03f60d1425082ee8767002c03980f507661794306c5df067e40ec1dc43b380e603d416a82a900160004212860d02be3c0418783b30ffa07ea1d9c005000202f4177807301ea18341d982d5084605842f780010c0a132a306c07305890d060ac834107d503d61db83b502be17941a5400b8c1a03d40398001017a109c21284291442155c1da800b182e0e341c88bb106fa2ab2306c073084e10a430686ad0c6a2892356c0f500e6467c2ab91348c1b01cc07a8603088a3c54208814f0c1a0b162ab83b881eb01cc213842901ea0b143568a250c061114357c41113f11ab603980f5058a18d630386199e5e) (ReplayFast.packedGroup 6 0x1c2bb8c2e821f0e641c68ab32176307205ac0b50166043a04dcab9037e026c0038a74821f2d8c8658c1c80bf423c7674053a38218747d0400b801623742fe85f700a623e2005c00b11fa017c47c85f911f607a4414827902fa0464436405f8016014e47e80530782017c087886c801717cc47d81e9105205d42fa88f9028223d402f886d04e2231429e85f511f2170c0a7800b07da102447b836d22320e6a0a0c5f511f20f0402941198bea23f413988c507fa17242e380e503d220a413381df11ae23040848f47010e193202fc8f500be23dc2f8814f0896101c47e85f30bee23ec0f288dc80bf03941fb810b00bd02462ab83b480bf17142e1836d07420f3436f86d480a717c4875400b8be2112a002c29109fe17ba000c42b000200142138053001610a41e08a0c8003014c00583c50016014c1e0800b00be10143078053000a000429b85cd085605140a081490b8e10a4402880313aa26b430390b30aee3e9c42b88ab06ba068415c8a1112a2284c2a2851880bf014c0058005085610a41e089ee80a7002c08c839d080a000400581190122017c00285370b9a10ac0a281410b8e014a08cc001001600142e6842b084e05140a085c7023227c429b84110826286415c88ac82330e740054091881240d2029c053113d017e30184070889014e15c89f680170014000800b00a610ac21288af0a6e17340a281410b8e034c2bc82b9143a15240338a8e80a7017c21484250856001450783c30aae002c45780010a6e17340a281410b8e014c8df824880a710ac212800500be10a4507855700a60b4c00588af0122202440380010a6e173421181450282171c23a80d3023228cc55b82b9143a163c50d850b15750466457853700ce152412441158232045202fc425085600144ec82b5030a00042bb8005056a109421589d9030a00042bd805e856b024415e424985722872029c09108561094002824913b20ecc2128005085609244ec80010aee412c0294249800a002c048800104920ad4212842b0852283c17188af100e109c50a8557237203c406982bb15322a3c2bc82cd156e00fc50b91230d4601a418b86ab060e2a7215dc04101b50ad6214842508560f0c5074249884a00142158429141e0f0c04880050856109c2128a151012201c0058301098607ec2148a0f0002155c2158425115e10a450784230776053c0af816101a615e42b2912d151d061600281851fa6182a005c0050856109c2128a1509ca0004002842b084e109450a8429141e024412482bb057a201c404800b1b1611d42af82b505a60f0c891831706650926002842b084a092215dc42b084a00144f9409188561094002800109220244124c33513e5024600080050856109c2128a150a6e17340a085c707da27cc206840b0122287486089b081230014215842500021234248809103ca286c2138a1507a2116c0ec892711fe3eec15d850b183e2c7c5dc81ab071e260c5c98ab70492019a15dcc4f15ee06fc59140918002124415d8005800a00042b985751711002e292852717c50016002800b084e10942148a210002024445a82d512ba03541768a29081e3fac51982d085db16b4214800b084a001400082d5012222d42138a2105da153c2928ce913f50bb60008491084e10942148a2113f6103419a42d58852109404888b5084e288429b85cd0282171c2a48271145226e416a872b0d220a5a16ac5b307da27ec187833285a310a421288111026109c51084230b3a4774168409181a6047c21484251022204c2138a210b9a108c0a281410b8e0244514859d23ba15240338a3305a32a3c2b485ee80170014213842900160f14222873105a218643578a2485a30014592840705da001400085cd028a05042e384291142024629b82b88017001400582d1000a0004592800d0122386c2bb8053160a13f436384230002159c16a84290c4627fa16ac59d080e17bc0a9844a85a32c9421489ca8123386c00085370b9a05140a085c7085211142038091112e0ae44f140918c1618d40c2400b800a109c21489dd00161cc481988b301a63d84556400b884e001421480010a6e17340a281410b8e15dc005885f13f23e9c7e688b305722892005c005084e10a41ae872714450016002815102be059404a800b012200042138423084a218c16889e506ba28ac27a91d305aa15dc28c42d585a2155c1dc8383002a13d48d542d18aae0f0c39242cd861a0c0205ec48d0a31002e0028151001602461e08f148017002c00280910aae02540b2815f084617bc05e82a905aa0b3c00084250ffa07ec2468519179a273a05ec3bd07b60d12048c00b061e0d140028165084600048e985570bde169416a82a9059e02f41878330801700140af8159000214dc2e681450282171c21285e50bbe13f427c834307760ef4156852707860f042bb80bd00a6273c6748ced05dd001600283c30122002c0028001084a0b341d283a905a23c0418789cf001a15dc1798bb90a322efc2858a0685e7108c1758c1f147e0e1c2f783d518850b4600585df000a024416683a5067e1b3c85082a900021094168904b06610bbe4f682b911350b463fe91dd08410b360008425068e0c3c4e7800d0aee014a10fc21f1e390ae6200900b1f4902461e08004801b124415c400b800a00340058f01068e0f0404840bd89223bbc00b84748123)) (q (ReplayFast.packedGroup 6 0x14ec31b87a90cf646f2046c4690f1a1ddc7b2828705521ca40f0877f0ee610ac04683090a4644cc3c1878b01d2154481481790c6e18ec369861f0de21aa40838e2b0f0e15243c942c389de0b0a35ec60520c111a600c802108d2018a35dc177052511a635d8469049a151412582a9055a40ac40a87b701d20a741e2881f01aa441c764446985520ab4815829d08d21aec40a80e906120f1440f85fd1ed63dbc1f683ef0ede139440d46bb83ce3d92297c3ed0a5d18c615482ab0c6243f2234c54504ca11a2318d14d0c611ad61fe8f468d5f17fc8b244698ab211c401584690a7603cc13782048d273b7c34946ad8ab20912355c5f508750cb615382ab08220cb2354c36d19711986691838d1a09193615482ab055a345c68c83391a25192e0bc900483f31d0c1aa835f0fd207e43f94631869a0d64405462b81d22cea311c17d1de918767ec8d348c37078c2a2461983d21d3a308c2a905560d4c8a687e88c1f40f47b2460da0363fbc366460b964e46b22f1c5930bee16ca2e6c15d0bdd17262ac82408b8f3a5c17282eb1d39165e0c7848509a2192c795429d853a0d8e171830980420064031429d853a0d8c18485970ec61ecc238802b08c20a9c00c82ad01c2153c06b85bf1a5a34241c38d2486c70a741b1859784fe11c4230854f061300ac00c830886c70a74238802b08c2006407083630a9e165a1b1c29d003200ac070851b0b7e165a184c0df0b2d0a7614e82091f960aa46c682ab1b26366419c829d1eca028c63a803500de01ec31086291dfe1a741b18308853b0a9c6c18209053a19442e38f2b006632722e3c2a70b8e360a14ec2a71b060a742e3c4851d110a7615382ab1cde171c6c1818f055a39ec1548e6b053a17247c08dd1093638cc327851d0a423a2c10d8e168b933be40e486f71bed171e2688e888b8b00d47918c0e8b8716fc2a745a58bfe458a2cbc2a7055a163e6e78e8b1a660e3c75e455f85520aac8a6454985560ab451c45458fb60a9c155833083f30aa415581f88a77076c7b2423b847606ea298c2a9055a039c07487cb2056204a297c3fd07de1cdc272874a8a4b0aac15690a88a470f0c2ab912a8a370a9c155832c86cf0f141b344ff8aae0f0489544e58222404a0fcc4f5068905060fc8140896f13241e186c0888b111447c449f88160a0223bc015002604c408e43658d7e0d92227ccff1c6e0e3c72a444590da1cbc47e4429822e01da211c35311d510567398eaf0732346a207c07506510fa625485571609077e67281de85a70b4c2b18eca87b734cc660820d19d50f362ff858c85db0bb466043cb87a2106a1ddc54b0925032e18f80cb1e310ee630387308767360c6d1838f19810eb62938382875317942eb858c87433a448c28d8708f236121cfc5410a8e11d21bdc65308a2419215dc6090575068e074810303460e7a1bccd3107323b121bbc03505610dd6170846506510dce2ac824686d30f4420e43678c0610442224363889e0ac21b0d13300b90d0e27a914e8683181c1e09032867f12e42fc83590cc10c7e2b1911083bf077c6c4430d87a2456a183c2cf0d490c162d3826285e7136c1ea832685df475c1c141658a4e054e1e8838282970224215868b0d1e18ec318814b01f60484052413f88ba11b42a740ab94de2cf40368ae9027e00cc58e8ae9186e05840b2815302b602ac8d18c3d186215e45c3413f94de178c17982ef05160a3408f82810bb61704615816102ca054c0ad8127027e2aaa055c0ab1e150bce08f8a6f05de0a2c14682810b7e30f461b84810b5a2ba459e80ab09a63eba055c2ef051a0a3c05542ef82a6056c0b0816505de088c5c342ef94de2ba4555803704120a441458c371e16121432c86550c4e1c0c59e806d0c2a105403d413f9da62e1a055c211041a2aac80b8b5c814f029c09f80aa85db369c1cb8dac85ab05ec044862b16350b461e28f2e858f116c233854e8577093415ac5590b190a16680838f1c710526242814884f338c48c34273a23a23a2138c4fd1609099e8ad902a83eb0bec7fc40b7816e07d2124c5e5230609120efcce51c32082c688407d85d601f20e5c48b08fe38da0e3c0351e7d06b60198f2b20a601e203ec3cb00f9068601a82c706d106167198e53071e33ea0a4c0331161051614780ef21f605062ac8242824b0a2c12a8a3703222b3c0a0820904f609f45978a59177a41ec01984d31e163cf4328865903963be433881c7028a2f0c0a48b6d04462a4c0598b03045e06b40d5861b0eaa1dec3c88125052616bc1424149828a2f0c0a0828d051e2d4c543821d17560e445494145828208945b6414193b62db208cc4851dee468a087c499097903ae6988e89071e3aea05cc4ef2229010e0218af0816b064c036861080ff01fc34c409b80362f82021ca750086043c5db407f8e061852021c119013621641998a750066046404d82fd007e10cc7e98bd90542063c216842f06062d0c6238c0700da121426981411e16051428286150e0e1c3c77c8627038e01ec03f80a3021214c403088450086165c30883cf016a07c4075837301721b820a2c1190136123c17e8433085e132c232907306510506036842d0866196432a86270e0601ec30a80a30a0a210208cca75188e468c32a87031686134c242842d086613848718c0706ae0d7c47f410f821e312c85e8c1d071e) (ReplayFast.packedGroup 6 0x45fe45b38002304a2d0c0011795157e0008c00812f00640e48109012d15560b68f868aa30fe4324454982da3e922a2cc35170114ee2938f9e8a6305c480e452f866a10341944525812a3c02291c199032e039c0748775063e1e0228dc00116b514563f0874106aa1f72288c17702f21f8227fc1e708c611ac89984ca89f700d482b44ef8c0a3d8a272c6010a3113560cb919c88e317f47c8446986ae1c8a230cdc91cce0f8e0df8d76865b37140df8e5c855b00a400b8ba485570aac40b83f70ed50aae1fe83ef0ed1042608481db02510966824833084af05ec7d04213880a0ca20e2c6070895060e0af81d68253007c00b805c821304a43d5827d0f2a0aac3cd81090eae05c414990ef0d1504a608485ad07c61eac3ab82ab08c10426084818302521e8a0c1c18304fe0fec3d5418384d61e6413f827b0f561e542ca82ab0f3617dc19686890dfe14f42d941299fe21e72084c1090eae09fc0c14109830609f43ca80d105561e6c3ca81710f4e17ec14c868d0e021a1c340868b0cee060c1368799021216b4234812904b2084c10a82570b22172c26a8489006601b415681c50f46199477c86270e0e419c848835f0a2111a63ca81ef0f2e06640cb831f0f3e0aac3cd81710f4e17ec21bc2990d1618ec31542ad85561e6c0b887a70bf60a6434786471ef20fb40c182ad0c0617020c1c2ab0f56060c3ab843708c31e5423087a100420a02230c2ab0f36042c1fc860c886f1eac0c183e38eae09a43cc82ab0f360a5e0b882970d1e191c0848fa483070f8c34486ff0f5609ec155879b04d61e643d384370e72060c3d183fb1c45060e3ca85950052005c0c1853d0da21a6c3d083ed02222e9221bc3e30d121bfc3d387ab04f609ac3cc879d0f2a10dc3d1853d0b2a0fec34d4437882642ca1f1c2ab0f363ecc3d342ad855a10dc1f1827b0ead0f8e15687ab0a6e0aac3cd84690f4211841f1446985561e6c3d382ad0f5614dc2fd80210f321654200861c88c31cac3488d34886f11cc231854e87c70fe42f1432d85561b343cd42ad85561e6c3d382ad04fe1d5c0b8826d04fa16fc2dd87990f2a0cb43d18fa30d1e191c35a432d8892007c00b83c500c50ab63d382ad0f4606640a691d10f320aac3cd832d1cb61d5a196c2ab0f36060439c835f20210ab6155818703d50aae19682ad04ca1e64084816d0b4218e41f1879701ce078c39c830901a20aaa1f1c29b06c706640cb85c8865b09dc3d5430982ea03ea156c2750ead0aae1378794823705b47c98f768043046c01042a989f6075a153c6bd047a1564128429d803219b428a428781a6035443e424f8d2640c20fec1fd04c508c6280914283f3006430284c91ef907a62b385730bdd03fe2f285d70b0902362aa84ae80a700642d185a723b500ae1fb840107fa28b2010c1990b52098a00cc0210032014c015808d06c61ec43f884ff0fd603a40bb8fa10d1618ec07f80d304f61d7a040c0891f2100860f485448033014c010801900c2186c029808082ff0ef41e3405383f207a42a2817f00a6157c0fc81e90a8a023415382ab1ed640441f68353065e1fda0fcc1e90a8a0a741e2802b011a1ed429881771f421a2c31d8b3b01a609ec3b641e983c63d92040c08d010207e48084053811a3dac029852e80570d8c14e820900560064127828707da07a418483c501be08c440982a901aa0f8a118c019053a093c14381e9061200ac10480df078a0ab415587f9054e03a419687d301aa0f8c21b827908c204042a28637049a19ec11887ca88c337340464437811a15ec2bb8cff0a1634021f1c2a7055a346467b857b0cc10cb6127828707da023415490291f0a10da184c3c7080a1f9a0f4c24f053a08240158019055a07a41e287eb0fda037c06a836d19f215ec69587e70a7a0cb43fa41e9849e0824015801903d2204c40c80df01aa0db432688090abe3d920f4c28707da093c0f482a9811a0d4c1af82a9100a157c3a442a9811a17e40bc80e901aa30820fcc61103f10a1e12783e30611093e14e808d05520aac156902b078613fc12787bd0fd21fc407385f906a60a1a1f1c2ad05560f8c2e99013029a112c29284e505521c143fc8209011a11c40158461003203842a7846909de0d4c3b28f3b101913be238820908c2153c00c802b01c2208c79d876c88d311c410484610a9e006401580e1040a2dea184c29d041200ac00c84690a361f9c1e280df09de0c24409880f07de035468e44ef811a1ffc1af8746861300640158209053a037c1e2808d09de0db440c85f9061113be15382ad1ce23a941ca8d1888d3146c14e846905520aac8a6829d078a02343ff87f706a607a2234c0190056082406f82a7055a1fac3f680d506da33e46838d270af60e4c695430981d20a1e06a864a83d302340f0c5f901aa3e5a076c2e516d10236277808d08d20a1c184852303c214ec2a2854903d21cfc3a4873b01da06ac33f45498c320f1430741e18a460aa47b2872903c244cc2a887cb0f4a06ac2a4455182fe3b24345863b1fda3edc3e2454985520ab44048b8b0cd618ec33e902f1026155c1de80e502ee040a143c2870fe613bc3a884690f9e039c2a485450c6205dc40f810309fe157c31b881510161b4c7f4454989de078c3a8428789de1d4423487cf011a148c899828689df028c7b24287902a207c2a880ed2052))))) (q (q (q (ReplayFast.packedGroup 6 0x30a41088ae68cc7198c5608a85041a2a32331cac916d6082c57f465787fa0fbc451464b8a3a147c5d790cb16ad101e2038f948c7b2d34565421f844a087a312cd69042233ba2a5cc67042231da1dbc54b0a86022a1dad0bf13ad03c61da80f1076d185e1088ce28be7167486645518aae1622288c5f30aa10fe61fc85108c27181c780834502a23c541e283c105bd03b607681de8b9f2b0c77f8eec8b93005c3c445af802e1df22ccc40d02223b7202ac48d0a9d014602a80508ab7131c261808a84e30d24138914d0bae0bd48194271812a0d2413883468a7f06b409d4515821a04ea153c4c9054d144e04e802c8a23042c79a90e51a6913fe1af817d1e2d0ed61da89d70ab6080a23ac261050102e64d8891b12e602e44dc44498bca175c2c3443b81aa03a4883829287cf0104826439f894a46ca00cc019073d07ee00c81fa822b006408a410d803204321b1c01923890cf600c866c855700648e6425b80323f12119c01923b907de00c8b28811f006404741ef80323d3a0d6c0191ff9063600c8f708237006479c410980321662070c0191e1102ce00c8ed88153006476d402d803200b2045c01908e901e662e8211190901866368c78804303a487e401f80da06b200bc01f004208b400b82251511005e010822d003e02a4030801715120a6c084827d00f2034c3b880e702ee3754149876b0d1619f481782330ece173c1a08bbb0e6901e6069875c802f0184010801f053602a40cc81970116005c1118cd919b632cc6658c5b19923c2c240851f006607bc03686510cae195477c86fd0e06415429f90890b5e01e43ae80e7023501e601082950d161a3c31d86471ef201e40738308802f022c0148197002e03843d7875919b2336c6598c5b199205c478582930ca219543478ef90e06191c82a90891ef1022e01480170412038412d4061803e0084116827b1511008600f80a90332065c0308a8906e603940108d4b1b76073c0458cd88043065c00f80a900c200a400b80210166037c62d40b38152065c0cc8c7b18d6007c0308a8906e60394045c20b0115008600f80a900c22a241b9819703320c7c14d847308c6063419e85750af6073c010906908e6118c2a78373029e055c0cb8199063e11cc01485b70b7e3d541f38449055636e41058cd68043053c0ab8473033200a40cb8d3f196602cc1b18021050216dc2df8f5507ce11241558d488043065c0cc8d3f1a7a11cc0148253004241541c286631a8a19cc0fb436388e6118c834433d815200a400b833d01be096a19ec199032e0cf46a6820b1b790cf60cc81970422405212dc199032e43a465941cf8052005c06f418d803e02a40308a8906e60394045c01f053619343d74061832e08241b1827b044608943ad818d011601840698cb2811706640cb8c6b18f6316c0458c80831b06640cb8d4b1b7633646f1808b8166429c28f8a7c80c3121401987ad1e1609f413d826f04d2196432a87d10eb61eec3dc86270e0634d4343868104b62a7c08481c9031a07aa00fc01f032e06642e480a9021207246a08db518fa372424280610146022c3d68f0b04de19540f58703031b141430a408b8152065c0cc8db71a8211cc0148463002e082c1068ccd20d6372a030c19718fa36d40368d41006637240cc8db70e6604240c6873d03ce078c03087cd0f761884313862509da3ecc77c86590d0e4154785866903e2073c0458616803f02a40cc8197003e35046db8db518fa3724019906703df18843138ef90cb207ba030c1971a8200cc8338db4803f028c0548199003e065c00b8d411b6e36d463e8dc90066134c242806105c6370c19e843b056236fa21dc2e305e20bf46e08dc70a16125c5898fcf09750cf634a869d1df2196c0f7d05503de3c2a054c0a9067a0d8e0cc81970496172219ec0a9021206ac13e827b04de09a43e8875b0f760a5c3dc42ad8d1e191c2a440fb85d60dda054c129015244cc6fe40a9832e066419e831f01f60a6c1b187df015214441b980e9029e055c3f081e70fc617e4081863b0de210ec1f683fd055a1d72054c0fb05360d8c0cb8199067a0c7c08481c903d61f843a0817d0212021c3ef860501d2040c31e862f015214541ad872709921f521b1c33d06c60dcc07290f689ab13d42774363832e066418f866510210cf654480fb81f604a2183ccff037e32d207dc363021206ac0f187bb0f5a079c3e685fb052a1a3c309801f002e03ec18380ad00c6135419e84ff0f92192c16787bf068e0c3c5fa87c689ff005c00f836100c50cf619e87c2860f078c3dd81e70f9a17ec14a868d0e02042427684b109fe144c32587bf060e1f0c332c0e90c990c1e04a846308d6422c0f38109039200a423783c3060e440417c83b5068e162417e866182ca0cd207dc1e30f76079c3e685fb052a1a2c2ab87c301d218ec0bb80d501f504f600f8017027919360bb91968c971f243e083530f9914be29783308a43369466941f78a4207da324c4c90aae0f0c85b46319b6a06fc6f8462b98fa06fc64945cd82b617321b9c199032e0dca16ac35705a90cfe0bc833e895b212c41f417b82f612b230ec3c3239507f608981fc8283092c0a0422984523e222a9c553237d00060008aa28c3700045d346198002302a308c0011809183e0008b7e8c1b000457045fd800229a22f1c0011819172e0008be48b77) (q (ReplayFast.packedGroup 6 0xe3463245bd8b7a0522221c1370886062a372c42107960cc2370c6e1072a0e5c71d46e19c6a0e647324393872633f22b0c39f05b915762b0855d01151b7e26d81488dab15a42ba81488d931b2464940f9804603e2368c0d5020112b62568133025a0eaa367c56f0b020522364cc8d05d63222257cde71be20bac6f644ab8556161a084c4af021108ee255823a8d8f17742e98586875703e406c42db87560b6a360c47d1f611afe23e900106ed1ae61ad8936821b043406c46b5808e443a354cf4b20cd1a8e0fd85cc8d3702a41de469386b21a4a0cfcb1d033d1a4e1a689848d1b32441708e628d13049c24290e088ab414c33f41a7834e1152340c03321be19fe01990a4816b419c05a86208a97152c6584191831e06446a1467d869e22ba33dc96312c20d4c4a943e187c2173626d832887bf0f7c2e64673a2520a62029c28d00a60522336c06f05c119ae08a831700ed198e1ed8211041638a2325cd1b1b32082c70f463380ea0c9a12bc1751f8e095a211c6330c96209c47786a50845192e1ac834f10561a9447f463391e22434416834d0d4a24022f7c1591e3e3b4427c834a8bd702bc06c44eb8046037a25fc03d097d059e148828f02ce09521c3c4eb070e34ac1c98d06870f0e1c1c48d1089d726cc69b417182e23f22065c08909d618ca047c0d9021a12fa028c56301ee3f8c065802d011e045c06c4007800e01422f3c0071ff50e7e003839e8a7f001c29f429d800e0a720f4c00703d10bbe00382ee8bb3001c7fb45c3800e3c4a002c0070009051600381448acb001c685452d800e14b2295c00723a5134600391b4897f001c78744b3800e216a256c0072041032600380c8835b001c0d64459800e1cb2219c0071eb110c60038716885b001c79b411b800e046a185c0070ac9038600380e082d3001c7824149800e17ba06cc00702d1010e019803119690076233852b1f76091a007c4a1056d001e003814915d9001e007848b061600d400e814920de10cc06c830b000e3f4c021800f05ca2f520a4c0d90616001c216843102910c2e06c800f055e00742168431148e42ec5858a7315020f1c2bb82e315721ae425991811499052617f83c681b3003c1c7800f007203641858f3f0d3a196c0a4801d08b22a047858afe88b3003c01c80d906163cfc34e865b003a42f45368f0b15cd0c2e0a48c57217a30920a4c399001d04ee285861481b3003c021843108660b8c17282eb205a2f5455c858316ed010e601800f01b2010c5ff40d981b22b6460a40d9871a003a021d0bd217630541cc8aa4801f0c2c06c813b0086003c195814915d910be513834f141d0c2e62980d8801f03640fa8859157212cc2f585d90a32435c007842f0866295c6208bd5183230ec60182a10a3a142c5838bed06422d04266830a87ff416c86c416383ce12b206ccba91766210c06c800f178e192c5998bc109a6058c17f8ab909660c2e11087071625058e5d48bc1001e2f1c2408b33085a10cc0b180a31082141430a830b0e0d058e52e8163178200741708ad286172ccc5e084d3001e2f1c240819314ba2ecc4218ba301b2192c77c864f181e125424d81c91f762c3a170cf0b0066416a14fc46708be132a0b3c97d03562482007c00f08b1058e0368b32801f04ec02190bd2096435c01f84911dde0afc82382e315721ae4259819114e6001c018816317aa30ec5f68c03008a134423c806f0672003a0b1d08717d22ffc61284b50672436c3514149803a30ec5f68a730292300a0aec27b083505563298ef32109036614f82a117450076104813b00863e2400e84bf02ba036410883fe81b303642168431078e055417d80d882ab00740aa8f6c82bb2bfc1c88a8481b3198c104813b008605745b08aaf017e04e406c415d803a31041088aec803b00742bd815d1766007409d80430af616fc33182090922153c2948b6082bb057400e857b217a0e3c60c415d8276010c54b801d0af20c2a0aac36b217a42ec25f401d82c600740ae816702aa2e1a00ec66316a200745cf8acd04222a44170842f086242e45c28ed7071a2dc2170ca9b003b198c5a882090276010c0b184310bce10cc29485c315721ae40d482450406007456685bf037e431c22d849105c22dc45bb82e72081170e3318b51091a14a4104813b0b86010a331c66b0cc6082c56646638cd603340f686630af619b2335c1ed0cd62a4418585790cc519ae09d804304123e2206cc03d01b117861318280897f10bc2188663217219ac554445789a6115a09dc4bf027617841c586730aee3d345574673897e17841c5813b1e9a0c2a2f0c4bf217a04ec2f08baf072a19ca2f0c4bf217a04ec2f086739e9a2aa22f0c4bf217a412c53144bf8bb217841f685c1027610b4217802b097e0fbc1fa88bc897f10bc216802b11720fec45b4437806e45ea09dc13b07da431209dc27f2176033409d83f5097e19ec5368007170a160c60c413b897e0fb4216815502ba10bc13a827f027626fc217842d145a17dc066842f085a10c45108177086d12fe21783fb07de12fc13f8275138512fe13f83ef202212fc0f386728cf710b4218842f14520db451644bf87de10bc219867b06aa12fa33dc3fb10c919ce217843307f628bc1a98a1887ff2a441858583155d0fce1f78a0287e30fcc45483f111450fce1f983ff140919b656e8b608cd7) (ReplayFast.packedGroup 6 0x1964338862700f6326c05b8c8690131fcc2c747fd8f9e3caa1bac317061e0dd23e4cf49073d1df6280914e8e4b19348a246759cf239b46fa86751a0904de78c915b0f920cc2098c137026203621a9c8ef11e223ac1a987248e5b0d1c35284f9162d1c063fa8b168bf326540f38893139e17e4397827d13a505ce44989d102e6273a331c7fd166e1d82296c5590eb90ebe1a9877c847717943964149840a44dc29640c784763eec8c18f490291030e06180c6874f0ebc1d3830080ff142c03f43878cc60e1c1cb8700856b181c15a480784ba04c4140420f997636541078d60822f091c08b90d2900b1b7c19047b98f2a40aa1efcbf908da054a177c3df05dd0cfe462894b129a0cfc48943278dbe0c9a26dcbe30501136626c84db0859161e2ff8586872b424c1ca87b88b6b3eec22d8467086616d42a748038032106a3eac23d0b121f52400d1370a551b7e26c86de8fff453c36a47ef8ebe0f6a39bc7ef0e6d0eb647488fb06b223e2162c3ad0589182e0a1860a8d4f450c35347f98b9a2f7c26845f9939e274449e88930bf23f9a3fbd1830d491fd626c84db0d9d1fce1e8837e8fe3134c354437586020dd484d83d5073d078646288f903c223ea3f7cf0310a60d544fa47c79d5a1f1a3f6c93d227e25323f5c83923be20d41a9883689fb40b458284fd0a491fa62db85848fcf16d42c241bb89a206ea028c05103320c7a3f2ccbd1b420e646bf47e3a04a09423f0c6b70c0e08f42c284d104a1068e50381a313f91f7e4a6883306be252a3e7c03b0f9d0e568498b8f072a3b1a353c6a702911f767aa858e85e70bcc0a447db88ca117426547d585ee1a923e9c99d1ed627aa1d1c3a311fa255c43647d1837a1f3201cc03500711f3e019803718c11dee6c38db30732331239bc85113e60d5c50346ef8f1a1dec39b86ef11cd177628581bf12222434472872f10e5174e4cb8f7b0cf90236367808d0d4a1a8a2c2c5dd0ba616123e6c6e506691f2e72282c88f930f4419a47c792fe273a3bfc77f134d00161ea80050f411f1610983348ef74044469877b121d0e8e47088e511be0e8c46647c3a0220b0a3e0c47f21c119f644e889b0cfa22ea3dfc9c51176255c51847bd83ee0d2a3ddc03515151ee674983971d191ede45389a9140e1cbc50547b59e9210ca3d9cfcb23111ec600a8f5e8f5f0bb47e5879e8a6703a44a44021925e2524010894a827711e409d401d8a6600723d6c52915f1101e30184068f570d5c7cd463585ee18d23d4c3d106561174193802308be0e0a219c1a90865052e0ba814a8c1705bc30541a382f2068a169c2d313ad01f623e807c8ac7158c7f147a7907a1bf44d347a591e623e221bc499086d1e8e7048e9b1bc23aac0388ea28f431b9421085350b7a022a3cfce851d160e5c684479d9bee39bc6e88e6b00e239ca109c21306610ce66ab83391b31093e1ad824e8f3738bc67b83991ca1135e26b83308f33160c1224797a04a1d72121c6db050108fe1218197047d1c061c587011d051e5629990f50e3d096e81b825a8f2710e4378863b2051031e06380d88f231e2c4d3478d921e238c4ab88708f1728244ab88a48f0f255c504416782ce23ba3c1c3d9083906ae46d8917035625b2331cddf0cc639f41c342ef81920bba3c0c3fb07fa22a2161c2c30bea3f4488489708eff26ac37788888efb26d4377888a84bf097c10b852c8ef7039c87f410d830202b402c805b021901f601a807c80a30a3c028477780da0b8207cc0f90b351c5e27884f30e2d0f8e1f18dc88eeb00cc1ff4773807a2c623b8c4f109e60edc224443384aa10ca3b7d04706691db6857854703f10a761478559053a2c442a985b70a8e063438245978546165a3b5c5190e4e2f7a1dac3b5063d10ee0bb843a8ed301d4016476781be3b723b2c15700ee02ca3b1c6db08351d7e1c0858e8ebb0a3c059802d01b2031c123475b87d2161a319c1150c650b0e4cf89b512ea26f4161891c8eb31d5c33289868eaf039c326474382d2036a1d5c4590755195e32b8a0107ee229215cc16d02160ae22e3ce970b8e39ac1748e868d8323a43a1891e8d7f1b0435f8755807631ba01cc03918b1145e01f85168ea336fc6b581bf1c6d18ae3158c6e801703940058d5f11b91d3e4c0866512dd1ce639c80e911d913de27b9182888b111446e40538556014a3a6c41b06691d2e2c2822507511d261f788b88bab17548564745807612643a247478b0e412c2c64745837e1b0226bc329096b0f5c19a436586ca3cfa19ccd471b1a364c038c4d700e20ce484084b48e8706ac4bb474192963dac497473f8a3e368239ec64d13363f444cf473b92863dac49647398c9a236a16dc00705b6036239bc86b10e23f5c437473591f2404446e473392f619322d3c9950abb40444e742438aba090a2d1c5a70b46156a398c487091645c46d945898bca175c2c4472d8bba1cb223bc2ab0b09098613083d908ed1c864e29147020618ec378872111211cb626e855c8db716a486445458a8a1b6c8868d8e8b7b0cc419a8315083503e600d80f88b7316e42de472b8bba097c12147299af2356c1078cb48e4b236c80888ee8e2f03fc1d483b704a11c162ff84d0837710cc0dd4701872a0e1a331c3870732377a1edc3db0cc635946d646ff96b2077c1758b7a8dfb0d544d046f781923d52373cc6118d2))) (q (q (ReplayFast.packedGroup 6 0xa435285e50bbe14d407c82fb20da068c2d787bc83471c6c3a640f98bae17943a582fd0b1d00a605680af00ee092c134827b022a00a40d185810ade1fd440280f90649068e05680af00ee092c134827b022a00a413e91330412028c210808f0f021d644d34115819246441d54029a26609ec8a3824b03b61bec13e8223042e082403b805b00b202bc05681e705c6045417d82ff20da15bc19a81d108360fb406c83ab07aa039401487a1092a1ecc0d1879318fe1e320d1ccd304ae068c3c687bf199e129c1c88031101e0b2c74941a39ed60ebc0d142579cfe3a042ee8d80822b088c10480770146163c195808f05da04541c4838b1a6504567038cab0eee3aea047ccad1b4e38243bb8ec280ef02b400c834700ee094410a808e82270f0c4eb408f8ab244cc02d8059015e02b40f381db0eca044c047810d01b2045412b8b1105f641b41e18259050d095e7de8363085a44dc8a94215802e1de4291864c8227016c02c80af015a1d9408680d90502044c214802c80ef09ec056805b042a03940ab807704ae02a412fc0170c9a1de212bc21502ae44cc1258223015a006405783ab0052032412f829d07ca016c171838705f63bf412b845b1eb90a76899827d0841097e1988333208e0bec15980ff0b0a13741f584770bfe106a10ac019042a0f0c8dc4215849608540ed86fa842b0064056805900b644cc05780d9042a088c12f82e30b5e045401680c90832095c17d838684bf02b405780d90b3602b402c805b2266085411180af04be0bec143c419050715941c3425f8032016402d9133042a0b8c13e841d04af195c3d142158666074613e841b022a070600b875283071cfc6b1416b88ca3d74154414ba0e2050e65f8dd8826f35448c48d7f1af601c46be40a18c9a24e2028ccd11a3e06fc65e4019809a145c17a82f700a215d400c87b11d1e02841dc826b04f6434c1288137059e158c07b831f1f72074409883350e6e192c16a413785ee01442ba8019014209ec12887b104d6434c13f82f50772013474785690a2e0b140f5877d0daa14ac7a2909b0cba1b7c0c1907f01d60b543258e250a1626a45058dd5140d028600c805102d6089412887b10ad214dc17b82f505820b3c78c8527014204dc3f48547227a1b5209bc5751f723c6429382250ad214dc14083830db6162c2d481ed046a0754409818b073a10141f6814b01aa085433c86770d0a1a2c35d883d13522c6c4d040a1859e0944026809b02520bdc17a851703d642fc1da85630142435414e81ed1026062c09b91ef07da052c06a82150cf219dc323863f0d161aec41e89ab11120c240a185488297253c497887d1066251c2fb8d3505060a1c305814a82d701441128251009a006474787b1013615d42b485370a2e0bdc17a82c503d61df436a852b0b221fa423a825f05023d142c583051e42426c1c281d70cba06a411c8f8d01b20fb40b581c10c96095c49c893510f224ec596851083830ae407581c1165a0b4c1a1c50b1c490b4e4e089bb0735070635d91a70d161a3c32f864705a6142c0e088750a62242a169c8bf0a6228ba15cc0eb04ae24e449a88791276143415c4257a34e257c41d896b01d2095a162c3430a31060e19a81830fce16aa0c1c33106ea0cd200cc05105ea013405680af00b6060c128801901ee3c641b980d901920454162401983b6013402880ad015e00640c18251102a016c2b482f705ea145c85f824702ae03bc3b3815703ce09fc13590bf22660fb4169852d0eca0de420b831d07aa1ffa1bcc5690aea1b7c1ba8fab229e20042d586d48033076c0c182512266016c05780ad00a215a417b82f5009a42fc00c8199046e045c2964019a17e12fc12885750ad2145c12380ef06f20cd483f86630eca1b7c21e87e9073e006221ec2810db6195c6968e85071e3ae21f8c6570e810de62df836b8ec60a02169c0170b923dac3bc41a38e42271a0c1c22500a30bdc17a8517009a42bc37282510fc215640288e8f03d60b4c1358183059e03dc78c871f048e074409883350e6e2dec16a418385ee0bd4857805103d60b4c135804d1d1e03fc37282510ab21f8428b82c1030608e411a81d102620cd42c7879f072a0de41b581a300432dec01041a38a16068a0c1c1eb0f62060c123820508ce3c840eb42d3809a014417b82f5215e07ac74780ff0b0a1b9412884d10be21c142ac87e10a2e0a0416982350db6205c1678f1906d60f6c2de843d07da0cd41f8443d8fd613fc239843d011224c240bc2810db607440c586708b7b220c4b0893707f225a2169c1eb05ee0bd428b81d72262027c249875f05a616f4405c737082913fe3f584731f2224dc27f893888e720c421e883680a3016c05780ad05ea0bdc2c280ff0dca094438285590a2e01340ed90bf00a2202c409828108e620560cc8237021911ce02d80af015a156412380ef10ba163c37b87f308e61d92409d131102308dc12e80d8901702bc372805b015a1762372c2f505ee03fc8578517009a0b8c104824b0dea202c74781eb04fa09ec0eb8151233e1b92165c2cb037e31fc2858dd2901f36cc6d0850b1b61202e28b827b05ea09f489982e310152036064858e9017088c10486e58b1e1b943d741178046045c06c42d5858220cc497894d0fbe0b5401082cf128d1ff649790f7129519c62b2858e816f1f3c3fe8fcb0ca2) (ReplayFast.packedGroup 6 0xaf4016845b08ba117c024845900fe0d1c187832b070642cc0bf407f8a061b3c1f0833304d20f642d5407d8ade16042c1800500ca076c12586fb015e02b48cc90731bfa0eec19883350fea023403e912d025e06b203ec5df00ca0cd419883bb041202bc056919920e637f403e830f03ee05741e0912f07561fcc08e825d0a6901f6032833503b61bec0f3907304260064297807d0a8a014437785d30f1901f607c835280ef428c1c34071932e0b0c05c406192822514496893f10f60db41fc4029a2961cea010c55901ee40ac06c879505de460c12340198a5e1f32002c005003200840f381290af615e42b48575060200fc248805d0a3207e438b85292049008600280190af615e418084910ad2008402d8059015e02b41128251042a01843ae802917de3bf2014c0050aea15a40108029044a0944899821500b602b4057806100b21d7408b87650dbe08dc00c857b0af20c0424880e11002125418080230922016c02c80ad01460b8c06f82cd0a9e0afc13f866b0b5a328c0388e2500ee36a403f40779b5634c41058e2680e3023c33d83f707de220a030c2250aea016405780ad22fe06ec11c85b7021a11d406c402983b60086002801903d615ec2bc8569060200fc248805d0042150c29487e28043017402587b1012e04a403e400580320b8c010800504a2044c014860509920a9c17d83c520da04a428c818d09e213dc2748fb90e4e026c0ff806102121dac19a852f093d01867868331022a01840388b7b18fe0e042904071816e1e9c0bb829301de1a1c0438bbb0cd2073403b838116b22da40df8071041d01de028813680c31e9439a405199a6050c054402980421ec4002825103d6014430383c5233e053c3f084c705fa3c3400c8113025215643af858f048e00a41bf4051804207ac028904700ed014600280211e1a014400c81eb2046094404d81290602131c261857f0292136403087f90d46156c19a852f081600a426881ff05010526198880a80a3006401081eb2046001412881130ab2026c09480e305f616048368f0d00a21fd403087f9066a14bc205802907aa110c14084d103aa204a028c2510662045439b81e116f608d406a8050822b14cc3fe40778f6201da014c04b03a606cc0fd81ba800b00141048021013604a400c82e30786155c04884b7224646e40f5803d007e053c0af83a709ce0724811919f04fa09ec0eb87cd046200a2084c5190e4e450a07cc0f901ff46242a640f999a6052c05440ef8cca2132054d18b19a501f60f781d6800b02a41e28005099242ba002c0050032008412580a903d603bc303856d0986408c04d84c70d4e3d4417e83c504120b8c03e40ef878a467c0a886070d6e161421881d6815309f4002824b015102de491882e815309ec3a787570efd0186192845d0fea136416640298e6e00a43f240058496008404d8129003200141e2919f0c0e0e740a8806103d6408c0b58213208e0acc23b406189920184180407d8f3a3f2c19c400584fa085c00240299f9619d2002c021000a01f42648029066901f63d881eb066a411c03bc03f05f6017404b80ff0096075a002c02102520064002860509920184180856f04f6435428c849309e61e82030c4c900530bec857400580320084111824b025207ac134827b2046062c014803f0662018483685810ade00143a6406186620c043a684c7098615b41ea87a080531ec404d805d012e179c025816b023a075c26b83d305f603e2010c0190052094408981e7015a02bc02c805b00ee00a41289133042a156400c806100fa0bec17f906d0bb21fd431980d901ca08e411b80b3016e02a413f802123862c54084402180421062054c0a90a2a0a0205bc6db03820c842ef86a48153105c010c31d0e4a008203ec06103b6079c05680af00b2016c03b802904a244cc10a855900fa2c4413f84c709860d8c7de811b238614b48c78e1080fb02b4057805900b601dc01482512266085405480610502205403e851507b60fb43a0407d8052094410a80ad015e016402d807701520a0408680ef01bd01860f380ad015e016402d80770052094410a8559045a028c00c82e30bb2052417d82ff0b020e8419a80610b5a17cc2dc856522fe14b4034807517de03640ed80e5046e384405b849516f62d6403e807f8a1612ec7e784e280fb077c3bd8625208206fc6f1406182920bec19a802905fe02b40578251226608540308079846e201c06c4061866a0dac19a83a1015a02bc02d85d9045a079c05182e3023e043420680e5047202cc2b28069016e077c5bd8b5900fa01842a5807900fe339a05bc3a1016e02843d98cd31afe068c08a414983ce02b4057805900b601dc0148251042a156400c80a903a217fc58885f30dbe131c26183630ab6046c8bf91030a5a14d40ed802317de05220e8c0ad015e016c2ec80590502043428a80ef06562022054c8110152070613181fd0ed1045608a8d848347142c3bd84371a1d045605b8df900da327a054c5a30b0900a68998223041201dc02d81e70146006413e827b00520f0c2ab80912372039412f912301520da404781a30e4a0c7408a41a39a360e5c75740a9805200641e1805b2372024413d827d2266082403b80a3079603940478115062e0704054411580561934446888e805309ec13e8269049644cc111821700ee02bc0568019022a)) (q (ReplayFast.packedGroup 6 0x5ae2fa843e81e31c7c0784149829224da0b3c7810f21052e0a5837681ff181c1e2858c80a7131402940e18c0e0382029c60500a500a601480fe82bb00cc0cf414b806a0dba0a4c17d1061050e1e283b8826f456441e4037826e00c401b8c72826f32f40198c62826b43e44d3412f82a23c5208bc44105e5045608b80108167045406f80b3017e091a04cc0990a25046e5e68ecd13a1045e09a812f01b1045600984ea80bf126402f410d934e0fbc4d241098f6a06e207fc8bd07ea22da07ccf73000903be01a8c72811f023c27040eb90520d6c47c40e18aae43c2063c6b9106102e67aa8278816f16dc0f440a99356404450440a183ce04a43b886c4813f2c24386407f89a601fa04bc6e119e20e4c681408f8e160ac2046c15f0ec9021e1428e5680ff121477b8f2a80fb12140d38ece80f3121430a407187621bda02bc05700e101460288e0e80ef0ea4362407389a60462038d0f305b2219c254824480d7140404f81d680230044229406188fa120c73340519ca208346b7402f83ee0d12014c02b07f61d22002c005051e09441128005051e0944111827b005e001405581e7014600141478251041209542f685830052145c17d86a500a201845338adf1812417459c406184aa01ac03082e9166a417456a406b94ee0ba452f405184aa0a3c14881ab00d60f04028901102cd01ae147825505221ccc0d540518782174c0b34029824a00a4521805100c20bac1cc8c1080c32bcc6268777168901465508ab4805f17b42ed85e9052201940f586bd05fe1462014c1251f9600a42438afa805304947e58a490f762b12010d03909b5007e07b902b01b20e0c1e983dd065d002e19a833107aa1732002c00500ca02bc056919920e637f400585690042007c01e82270ff61e5c128401f8016001482880052332019405680af001600842bd81bd0aea15a42bc81db03ce028c6fe802f04a2014400f80290b6e1b548c182330f8e328a014c00504a2019405780ad03ce028c140802902223b7406c85b501ca328c326916c80534094063841710ba091a00fc06500a246640ed83b520fe40941d0833507da16d42df82470502039408f85990052171c075806503ce028c651801f06861f4a014c7c905bd007e03281e701460284039802909720ecc705801f195d014613586db21a20cd41f8865701aa34b2017c2250015008610d87ad1022434a005c00500ca02bc056919920e637f4038800b097e04b40d6400b80e209442ac800500ca076c0f3919900c201ac136800b0ac62c4414f87dc801701ac002806503b617fc136827f00e209442ac8061005e02bc056858300160f0401090bf074a014446b88f910da396c46e400b800a01c4128855900c2160c035907300ca076c2ff826d04fe00bc05780ad23320f1c7ca84070b72159408e918301b20144005406b80e20944002806503b602bc056806b00ee3c6407b8563003a43d406c4077800a019403581bd00e209442ac8061005e076c0f3807702e61fbc19f4077800a019403581bd00e209442ac8061005e02bc05680771dba0444141407784a2001403280af015a0fb403c83db0e8101ae002807104a21564030802f00ca076c05780ad0b06160403580f70782008406c83a500ed01ae128800500ca02bc05683c71f2a01ac20f8079048501ae00280651f2a094403081db015e02b413584090aca01e481280c700d61bfc028807391861994463406b8e72014602880fe80c3019405780ad233241cc6fe803f057a00b4333879708be42c422c402f80e209442ac800500ca02bc05681e723320cd403e802f010e102c588829f0706163a017c00500ca0cc419a807104a215640ed80af015a41cc6fe858120da00bc2058fcd0ff20f1c03980f70042046c15b86c2805f001403280ad015e01c4128807d06620cd401780f7078203641eb841a805f001403283310fea41b42c180ad015e076c038825100fa0c0c19a83ed0ab2079c051919920e637f41e387f3080a084c140807900fe409485f8063102600bc2c880610dfe01aa030c0610e7214840ef406b8152023404b86e7011e01ac1ff80fe81533b047ba8d0d071a34a204bc08d0201023e31b863b0dba1a2c1e78881126a34d44b2408d965a221425c88cb12ae21a203fc6a50f7a177c88f407d866a104c2cc813101ee0f1c338407184fa001403e827b0ee601940de820903ce01c47fc84210f5e1edc20a916d06b21e2a038c00500ca01f40de824b04f61dcc8398dfd00e201fc28b80878fa2163a03fc5570122448c01f87d080e301940ed80af015a466483983ab04d204740388517096a13f2038c065015a079c38d807f00e2021c3e18758810f19f4326866501ce1d64397898880ff01fc4bd873c80ff1ccc4cb407d844609f4002807d1ff215bc2c085830496019405780ad03ce466413d807f011a021c21083c104e21c041d5408d809a3fe45e8902d05b6158417783c10f060e1a03fc5810b06001403280af015a4664046842100fe0f0439683aa811b3fe403281e7010f3e543db85f9088a12e41ca407f800a3fe42c1806503b61bec05780ad03ce4664210841f07820eac1e982730a8a01441d1407d8496001403280af015a466403e804d0a2e018c198833523261b3c1ea827b08360f0413083aa80fb15bc002806503b602bc05681e7233241cc6fe807d007e) (ReplayFast.packedGroup 6 0x3e2407680c3005a01a4046862b008601ec314869d06ee1d42046c0af015a028c00b82fb01da016c014820900b20664061802d00ea0364072816103c644cc0f3864d02a901d60cc820100ea439c22f808c80e3028c00b802900b6066402c80ad015e02e4061802d00d20b8c05b8071043a037a05cc25515962e44529905d165502de7338c950eea35da038c07119260b846ba40718a1602dc0388c8a816f010c3ba807b1a9e18a4388813a80e318ac637810518bd00a602d81db1f76116c0cb8059015e02b437d8145005a01a40b98559217e05a41b0917f108e005c05180b700e20734166827b0cd60754014817e80e3005c4238059015e45fc0ed86fb0ab23eec05b81e300b6065c0568145005a42fc089817302d20d8417182fb00e209ec2ec82c7017101c60ea833502ce01c205bc6af079a02dc2c3417388ce076c7dd416983b6016c02c80af015a1bec0a290bf02263eec22d84670ab208248bf8847002e07347aa80df05f6082400b845b08ce073413c80b7816e0b1a0b2c0e91f2505865f783130a2e0cc20aacd9111c9052e0bb85fb097219ca048c0e902da0fdc04880d30dc50236046823b048904f610d8dea82730bdc0324135804a3852082c47f02aa0412071c01701c504be05685ea81e311e425e8fcf0c2903b631e821481b73f9427d40c580ae40aa054d0571fca4242011c50b05d6023a00cc01900450246085871880ab079c032402b80ce346a011c3bf059e0be4097834a80330b3c2eb85e5077e43b200bc01705ee03e400b81e706e2009c0f3801705ee411c1b8848d1fa618d416b8063007a128415b8278802f005c82380a3004a397c7248c8f1c6638fc241803505ca0ddc34e862920ce37ba00bc1e705fe1f6c00b8019004609ec10481e30aee160c14f90732332411c05684b100561dcc062402b814601540f38217088a1edc015834b09d245b4149850f0d16083c32f81c31f960d643c381ee80ab37b4646806d037900ae0f380a3064a1f1c7278e43191a19b46b7402383ce0bfc3ed8017003215dc823802b03b63ef40f1857d0b060a7c83991990146008c352832500aa1f1c0c880a91c9e370c7218e3d191a35bc7288d59054619b433f849b0a723f5202acf951f120312011c01703c602bc0ed8fbd0032079c17f857d0ad615dc2c1829f20e6466409e90470bda06ac8a6832700460244072815700aa06b4062405583ce193402a89a8818b0d0405c4091a29a078c5a487990bde068a02ac64d0269008e4ca87570c9a25dc072824880330bfc2be856b0aee160c8399199002e411c0568019069645342f68b1504fa0c9c1e88fff04f100660f382ff0afa15ac2bb85830fb60a7c8cc8017015e12c40f181db233600642e1859f0b72112c13e87c7040a09fc02881728033076c82381e705fe005c2bb8583053e4664147828d04aa081c13e86c116fa3ffc07687ec802f005c01182ff0aee15f400c9047066217cc09c40198046079c17f856b0fb641cc00b904700161f1400c83c7077a05842e181db0355008e82380230661009614d80048047024400b80f1004a04e43b78055015602bc056919f098e130c0628023063201d42ad82ab100603641d5841b0aca16e41b18535046e1622062c0af002e03c409c8059004a016c05580db208e02b45ef85cd005a0c2c406409181e21dbc02a80ab015e467c048402588de00941944091a372024406281650aae275c20d85b904fa2a242c4413983ce0892078d0470662078c18a80f10156005c0f381db23360c2c00280db208e080a078c76f208e0f5419840719c6a3f2c6b9405583c6036c0558017208e02bc056800504f616640f381db04fe09ac19a813100aa03c409c80710b1d04e63208565030903c6015811f03ce028c236829f0a5e0b8c0348e5f01e204e40ef820e827306ec0a5839918bd03c6078875e81b704e40b480ab007a0bfc8cc80da82d302bc0568169027200f406dc27b01b5089683987db0651083e6b58c890eee379a0ddc14b192d04e682380af015a06ec10784bf02720cd2107c28f051a276c092901717362b2c5be8b73169e08341728fca8377411c07ac2290669005e82380af015a408c1a5871b17de3ef42f285d70bda127427c81bb05fe016c02c90330436096c1128017041e12fc82180f50959005e29b83b70b4a005c3c4878521561e3a107c0a3044e00b400b820e844f17b4064818480731f3c01c422585fe1f5210dc1e3000906ee07c80ad0696079c89d848d037600f4823829f23320cd48a6821382a609e20ddd047015a0d2c19a81e72276123414f9199037617b45f7914d00c601240a98115042603e405c40ed81da40fa10bc17902ee269a10ac12514a62b2c8b98b2a8427155c34d420f9cbe35c47198c8f1bde120c87142039cc23c9c71941ff88aa468a0fec0c902c907ee073897883ef27844ea41ef914e0d6445241e192960d644a641d7869a284202ac0550ae220020eac41b0cd610820e8c4851f5a468a0e6c23d079a153a0e0d0470e8d06f67278c8d05c235ba0ddc46b08c6132a0dcc2671e3900ae3988e94805300ac01441b389220df20d5d1392275069e3dc8f1c83470a0410186da80430084207419f833e36bc2408db0833f11fc23d84791b65062e4c6834f130505ce0b99011125d05ce48a893712ce05cc441417f8d1a35ca0b9c4ed1f31)))) (q (q (ReplayFast.packedGroup 6 0x224c16888a48093034c06a887a808f011c024811480db028c036807a8183079c094818c8003000430f401f8ba20006000855f0af6183a000c5fd0b66178c00f86110c1a03041cb80008183068c2dd85b10255007e2d985e3034616ec2af860d003e186c1cc80010182039c2e5830d0fe6146c1d2820d0b423f2c17180c281cf10ac0d0401f834616ec07385cb08564274358865b0c52068c2dd8033214e3c2c424801f0001068e1c6861b0346172c1c486110abe0cac0fa41a388560684306401f8412047c00f41a1a13a1ac432d84810dd104ae0608427084a04ac7ff811f0412100c0d08f0a81870b9c06186188343196c375419d8782181c2a8413d84ea07aa037d011135101b6036806f0279066e26485530ed9062e1b3818b057904d6394819b00b2082c09a419b841a185a0c5c4110c0612442e0848f1ace0014363415782ae062a0ccc825113e0d5c45340ab81561b620cbc0ab0e8504be055812e832702ac0fe41158156045208bc0ab022d04c60558130832302ac36f40078156001a0c5c0ab0bcd0616055853e82ff02ac0f44179815614aa064c0ab019105ce05581ac82e302ac22c416981560c2a06cc0ab01b1059e0e9918282c702ac300859d096505860bb8fec82b7058c3e3415582f205b445241538d9a3e3c368413981560e9429d412589061712055c125027217a405585db0e8d039e19580e681b7120c06d8614824b02ac092828b000a2e42092c28b000a2b2c055863d024a45745be40fb88fa03ea0a6c1e70992019209cc28b000902ae07180aa8173005c3a8919d0c5604e4175847d006a005c051846101720d940d08337086a007209cc0170c56000c8cc80a31aea072c8ce87511be201b48038e2d1e5a293c09c8399089e39a40a2c3a520fd04e61838ccc822742fc3fb410580961fec0018e8e813f11ec284809f09c50176001805c81db092c35640e78f523bf4009801507bd02de0ad80b6808b0fec0224039855e00e2061c01700c902ce0e780b2811f120c04740b7829a0bba05ac60709a101160bc86aa803f0104770401d83ce000c3e380b501f202bc05681db2332011414780f721e6015c0628667003a00fc00f40458006079c0f1899702ee03e405a8017008a02dc71680c30316039c7e382990be2155c0e040c39d921a4c345863b222d02de00181e703c6265c0bb80b70d1618ec0fd8102808b000c0f3804520e6466405680af01f21f1c00b8517009a0b74031846508ce18f401e80c3066a0cc40a981848187135c16d4045800603e40f380170146355406185170d9201140e590e3095d030e001801703ce028c2118e2d0bca175c3a340b58006079c05a81e3132e05dc7db863b0d163b240f38003016a078c4cb81771f6e18ec3458fb303ce000c05a81e3132e030c0bb8fb70c761a2c31b86d301d2286c8e38fde8187000c0f381e3132e05dc05a8fb70c761a2c05bcfb31d9227aa05ac1f7085e0d640eb408d82ee46540b8407580ea367423e8d7e80eb11fc2458e7480b3348c69d808d1a22120c02c8d39198e00ec03a8022811b01646348d3b1a72331c04681bf19b62b1c699408d9a72348c2858cc7023201d62698ce080e30794002406988fe142c783811880b3331c00b813900b20cdc8238d11091600ec6918d1520460b947de82b10f96336a02ccd23208e34447e98d1505ca122c01d82b10d2a1a7434c869f0c521c0c69d805919b60b2469d8d110916348c6348ce100b718541ab802880b3411c688803b09160ac434a8ef91f7a07246708c0f18d101166b58d7505d635ba016c3c922b5000e10d8002805300cc833400380060bec72f80030a2e0bec0168029002e0b8c64780451c1e384c6db8e0d00be356a022cc8f0146016c0ca80a300e20a84034806d008a371c6a0850b08f2125c3ba803300b207cc3f8404580da0a8402280751aea00cc17080b503e21fc203ac05f1ae101c67208dc11ada142c23c8499037e418c8d140699b6a37c46a7805f837e3dfa02dcdc31c9a38f423c80451ade467403a803321c6017c8d1806f06761bb2001c029002e0b8c0018c93191a325463e8c890a16023202cc4d30d961852021cf831ae9000e014801705c6028c00180b701da01c2001c00300da37b46f88db51bce37cc23e84990562142c5ca8696805b00a405780ad00b2016c00b80a305c606640218517020a01a401680c314a601b4595410580e203b405b8c93191a142c64a40ed9c5e38e42858e36816f01848034071874201c46498c7d191202363a28c6e80e3401c3a8807080eb35bc8ce803320b6468a038ce371ad645a46f340438052005c05180431ade46746468e4d22d237b2021c199005202bc056805900b6005c05180710412078c021808d0c7a18ac061802d00d201d406c80e5016e02e46f88dc71c8235d4733819309a60a8424d819d03361aa403d82530c42400c10240b98a160f8a05bc1e70c9a26a2046c1e7014623ec05c850b020a325401980ec8087005c02d8059015a02bc01480710412028c0468efb016e02e40218c8b19060c8c64a4043820a010c07641059a9e35dc1918d6c81db11fc8718df30d4237a205ccdf1192635d48b58e66816f3bec0cc80a30c7a18ac0618043005a01a403d86290e2239748d08d4f027635da046c01700b6016405680af005201c4104819901460b8c17d83a1066a) (q (ReplayFast.packedGroup 6 0x2064ca80951e0209c4002816721e601f63ab897680d3007c4ca817703ce27447d0868b0c7615744ca817706823edc4e54007800e273a00fc0e300fa001400f814b03ce39340308081097201a200fc0c303ce45dc0ad80951e0213e4252844907520edc85a81e101aa007c007407d800a030c0c3807d012a0d242eb84a51e2a112c85a8131021603ea040c0a31ade32343408e4280fb030c1a0902c80df019c099800e80d301bc503405180ae03dc0d380d880830344035401f810203ba004c10502960024012801f0366394200fc2fb004a008a004c14b00ba014411183e70a6e02cc03480eb1dce00240c18d9d1a86365c6cf819f1b36126415285b108ae354a004c06707ce002475483891d650026244804101be02c408f83e70176375c7538bfb1c3a3284752851f041a00cc8d185b102ba3d6c32890e100fa0744054809f001208bc7718507099e007c0d7866f1e8502ee05d83891bb502ee28e82a507123ac46528499234619441108dfe80a3052c028821d017501460a5805d02ae383c29b80b300a20f9c0ca851f1b8635bc6468e4d1c8e12642448033054a0694328864f1c9e05662698dec82af052c02e8d6f02ae00cc64641579c1e082405981570a3e082424481a50caa1c0c05991a91b86393472784990b2e390c1958e4b211237b20abc2e31b8645f472640b39dae02cc1118022816702cc1f38f890236391c72883891c9502ce2b6804101662a220aac08100cd054e71080791bc901760a5904700ba00948ce405d807e01720a5c0251c5d006e3d590191e81004601e80110051004e00d8013005104ce06980d51105046e2bc85770045045617180548223079c094833d02d1042e04a8187007a065a079c067110a003a075c18f032a358a03fccbd18c6347c8b48cde8087010c0f383ac800f001c7b5404f836a013c03f40e3804a03260718022816f43cc2ac8245078e053c0e24045819203ac464804502a62392022c045016e09d44394045819203ac464890d008a1be434886cd11ca03cc13288d881e714f42ca8f1a81d70324137827b04d22394439829711b10326488827d122209fc033887301a6009400740b784ca236413788c904ee244405b882d02de034406483c1120a10040b28f46819309dc13788c901a2099446c8911031202dc416816f088e0fb48aa868311aa07b412685590576076412084a301e502de05b81e311c902de05b80c9121902de05b817704fe24448b38e2a8193061c303844b11f63e9c7f9840510e62444085890881870b8c03280bf843638b205ec03d20ea00a205dc0bf203d02462c98090816f3dec43940ab88921b12045c14f02ad017e0ac80b6807300e40614047808e3d4a021c0eb11d100560218d76800f022c0f38133086a056c05e811101921a94292831d22f2060400383ed0156045400a80bb00bd032621a83ed0266022c05e81110bbe03245f1411583020612064c18102b6025406483ed1dba16bc08a40bd87fa01aa045c133086a056c1f68129023613d40a5859d0c02403c18d81b102f202f4045816309c9052e0a5835b07f6274a0a5c3fb10a904ce0a581e702660d641f9414b82660d6c1f7884e82670fbc4e6412d83164582085c10b02570ab469a412582e200a208ad07302e503be035806701dd003600682fb004503ee03580ef81a6003a006c1f51602003411e403b81de00ec0198c9881df03bc6bf40e78c0e12aa06dc6a50039032e24885290181030e3e78c71006232da03fd0bf036e0d2a02ec04b005100be188802e80b7011c014c05d00c5009e0338b2d001d008e6b880271cba11fc7248def191e00cc72f850b09a604ec08c80230e1e0cb47198627009600fc86e8028804f009c8238e32804f009c2828e5f191e00d46b88def00fe134c06d820901ae023c08f800f05c61c747a940279c92009c1b88e3f05ca397c2418d7119ce1a5434e86990d3e18a438180c303b23ef46e282c9191e016c6f740c3804e0dc400b81eb0392392471f82e51cbe323c0928dee810304b409980d880d302fc10c901e80bf060428a4059a3463f84034402d866201aa007ccf718be32d40168cff1a02003c678803f0a2e33cc02f8ccd00960164031402d801e411c678400f98be34040408cff055e32d4061802d1f960b9413c8cf3001e33ea016c02d19b9030e0408cff0aee33ea040cd0101f61a64381808080b3340401f800305e233cc7b48058810304ec66e405998be333402f8cb4805b32d402c8489026a09e404b802d061a33d2016c53d04f200b42e7407b8d663eda035c0cb0102229c035807b018501ae035843502aa032c04088a71986078c0ec88251daa21da065c081114e01ac21a80cb06be07bc44980031049032e444901100d502060f28081112622240f3882500d6077412788768103020426a889e8103079c412808900d60d54238888880d72294040806a813b3c0404e861281030154436844d031222241e284c903ce20940ba876109aa227c0ee8877033622a42fb82990d0e19a43898887000a0ad2035c8a5114e039c44485fb02ee21b414a868b0c7604540358893010200647db88a08103209445385fb113e0664040406b904a229c44485fb02ee05ec0a580cb10ee06a4035889e822b039c44485fb052a1a2c31d81771f6e0d0445040e783c60b4403240c383c6209203dc35d06be) (ReplayFast.packedGroup 6 0x46dc1f680e902ea006406980fd0c6e18e436986431f8200c40a0896e806301ac0b68f77131d001e0028007005300ac00e89a702fa00a401889a10e4618bc379801d134e00a40be8cc302d610e44d489ab07da02040d8859d021900c64d3801d09aa26a4014817d198601dc37886f3028e0214041863b0c5e03f40538031003a269c01487d70fb2033c2aa89248057021c4ca40298dfa1354034401b8a0200fa00cc06b0032035c1e280671a62015c4d480e31a5e142c68d4019925e00640148047127201b443c802b126e0ff400d830306ae449c02e88c28057017c1e2806d003200a4023893906ae00aa036c029008e24e400c8357011201b403a893680db03744974019808e24e4014806d06be24dc498892f164a24d403e892d003224cc0a1836710f2024449d406d9262017c03683c5028600ae596802a80db01fc036893700be011c49c8501125e18747d49023126624d416080e919861bc436b8ff480bf021c496404780be00a402b892d00660d44497893109ea47ac0968ff1098202741408311008d015e1e2800500ad017e49b805f125a00cc014835506be24c426a893880bf017c019408785c60022040c5410a8e030408884e480ff00cc01f401788ba11b400b407d80520d7449c407786be01d631191c0806f1bd401b407385ea408a017c6311a9d005e00b802e8007000c09e406f8006022a036c003029101a6001813680cb005c04c406380061f7a02fc003018d016e00187a480a7000c39b404980061ec2023c01700a5010e00b81f8807f000c0f54029800620c2013c00310a1007e001884c803b000c41e4017800604a2008c0271ed601ba003c007033900260018064800f046c0704003802e000c023821b0012001c00880bf0c0e1d6a008c0031ee6079c00e804511b617ec0bb82990d1618ec0088161119d007610d800903b6004437d80b88023086c02380170892001c10d8047002e1b1c05a40078436008c003801d0012000c6fe91990436011c00b84490a4a036c52780730086018c13c40098436011c00380170a2e002422480da8013007c004832b2165002600f80af0012041c001821b007e00a48cc80131ee6011c00381e70d6a0ccc00e805b08261014008811d04ba08ac09a80f3004e003c024834f12b204ac43f4047800601d4036821b002e159c2b9804700be23a403b80be80bf000c7b981db002e079c03980c313a226547d981770d1618ec7db81610206272c4bb80e5205604bc124805e808f01d42b985670026000c0ed806d0436001c0348191008e01cc05c804b22fe044c3e280da80e7137c05c4047800601b419a8047233201cc10d8007002e079c02280870a16113a03bc1e7008a086c036800700ee142c71c915d1aed01de10d801700da01d405780ad0272293c22740758436008a039c66100d101b6001905080d341441984063856e05141d2845b00d1016e0018fcd1ff1015602a802280af132403b405580aa13540f3805501361ec413f82fb04f6015c297833506623c34236813f0425015e02a803b03ce00cc3d2809b05fe0bec171827b017a00e4362850502ce450c3a884611ab2023a01dc0550192175407f403383ce423401d803300ae411c7e5814a807700cc823814b023639dc01d82b10d321c0c282805b1d6e1854702405b8066411c0a5811b1cee00ec15886990e06016c02b8505042208340a98063007a1912031c5051a42185466f405b8066411c01d814b0a0a393c0ac808e80af00cc823814b023639dc282804d1b3e071c34c87030c2a354a019c071022a0774282804d00b600cc01a8d9d1aa6017402b405b80b601740318d531c06380423f8b9906f60462031c0571b3a01cc75a405780ae367c078849509323eec6a1405788fe3ca432a86530e063bcc30a9085021e015a02dd18505621a643818ded0c2a393a027c03d00b501360128c8c806f408c0274009807e0492003c04d002e001c0a5805d0012028c01b8ca91b3e3ad469087c108fe049c3408eb306563a8201bc04d002e001c0a5805d0146018c1958037194e36740ff8e9e806f000c03f800300ea001c02e8009029600dc5cc86590c4e0134031832b00d9018e00b800700ba0024051806300fa32946cd91691bfd01f6001807d00ff03e46b7407d800e002402e8017014601fc003800900ba005c031805d0006002401b8b990cb2189c051871500eb03e464640638146329c6ce8eb10d12347a026c0070296007e0018ff8800f005c1578003000e03e48ce807509be030c0518c8d0f7637b2003c017055e000c07c8007003e0134031803d0f3501a681683c70622039a00fc2af018641046b74007855e001c07a8017015e02b415780a3066a0cc403f8193003e0e3c6508ea722d237ea00fc38f1b2d001e001907301f2078c00b82af014623a446e80bf09be001c8c983e9003e1d5c6518117016e234202bce99217e3772028c2af1cee120c23e811b1d69007e00181e30e6a017415781db0b4e038c07c80bf217e4672003c01f132a01a4003801f010227244ca817703ce27447d086870cd20144049891f171606a40af8341139610ec49e80ed00f9014600f8081132a001404f89cb030e05dc0f389d11f421a2c31d85fb0eae357c080897701ca033402b80c500a2087c097809707a606e204fc01f132a05dc0f389d11f421a2c04ac63b1f6d))) (q (q (ReplayFast.packedGroup 4 0x1a6432d8703003a138c230400183ca0004002803a800300140068001066a0fb40a6803101420042006c14d001a000400484ef003e00c415980430a86032c1b5401f80020024159814d21aa175401884d50666007c30284ef0086150c0c880cb0a4e00842f0401f829a003600280aa800300940f280090c9200ec02a914700020034013807b003d003601d8055228e000400484d50066003476483550d1602544f7400d829a00ec02a8029001a00b400089fb01d20234050894a805300a426a8008805300ac004401d8a0a00a484c801c80571324038803b0066077402d82e3000e006c0158505099a11940478fbb08c100c603880548057004c19240299c6e41046ba401d9aee006c35f8451011d006e01a8754800f001c00480199c7200643a88c891bce35ac0a58e370a160b8c0e580790e0e1c2477c8ef3181e07247dd84950975006671b8e391ad60b8c0a580591911001e01182fb001100060008029028600aa000c06b0056007400d89a10112001c4d180e902ea00a40238469014a26a40ee89190512015c31b86390002190c0908123006209a400c4057800e268c00e81751f6d011e00e8007134603a4316863b01a60c2200dc02b09aa006c014802b0c0e0f1478a815106960b04014801d000e268c0158607078a3c540a7814300d6) (ReplayFast.packedGroup 3 0x2c0008167066a013c1988025078605fc008827880030b8c00082fb05fe0e840018335009e00e4012875105621a64381869d0c52003c315919d08c200bc09d90571aea03447e5400185f6009400082ff0029000e1e280250032001c039800504de001c006801b007a000a00dc04900de01940aa8003801e000c0204019804a006403f82fb05c6052c026803500a20ac434a8ef90392393c6078dec803309bc13a80ee802b0b8c00c9041002900461e890770fe611b4528400180020112001c001000500360008062800f00040294005807e00060a68071001200040038061055e139427b85ad05c6141400d82b10d3a)) (q (ReplayFast.packedGroup 1 0x24011800102ce012c17d80030662012401282f5000e005c039830f006e0d2c0028fbb02be116c233823f22161824219872b0211001e001801305f6) (ReplayFast.packedGroup 0 0x4a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24603 : (runProg 6 (evenMask 217) (s24603,get4 s24603 0) p24603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h4 h12 h28 h38 h42 h44 h68 h76 h84 h86 h88 h94 h104 h106 h124
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24603 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4610 u38 38),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1282,(R Z5807 u38 38),Z1282,Z1282⟩,⟨(R u42 Z2367 42),(R (R Z6635 u44 44) u104 104),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3292 127),(R (R Z7471 u85 85) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z5110,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u94 Z1549 94),(R Z6100 u70 70),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u49 Z2546 49),(R Z6931 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3589,(R Z7757 u118 118),Z3589,Z3589⟩⟩,⟨⟨(R (R (R u12 (R Z589 u4 4) 12) u28 28) u44 44),(R Z5289 u84 84),(R (R (R u12 (R Z589 u4 4) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u4 4) 12) u28 28) u44 44)⟩,⟨(R Z1865 u104 104),(R Z6234 u85 85),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u127 Z2852 127),(R (R Z7116 u28 28) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3774⟩,⟨⟨(R u79 Z786 79),(R Z5619 u38 38),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2133 u106 106),(R (R Z6468 u28 28) u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z3116 124),(R Z7251 u82 82),(R u124 Z3116 124),(R u124 Z3116 124)⟩,(R Z4230 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4718,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1324,Z5853,Z1324,Z1324⟩,⟨(R Z2400 u106 106),Z6664,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3372,(R (R Z7616 u104 104) u118 118),Z3372,Z3372⟩⟩,⟨⟨Z349,(R Z5159 u38 38),Z349,Z349⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6142 u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2623 113),(R (R Z7016 u70 70) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3644,(R (R Z7801 u104 104) u118 118),Z3644,Z3644⟩⟩,⟨⟨Z676,Z5469,Z676,Z676⟩,⟨Z1918,(R Z6286 u118 118),Z1918,Z1918⟩,⟨(R u49 Z2932 49),(R (R Z7156 u104 104) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3861⟩,⟨⟨(R Z886 u22 22),(R Z5717 u38 38),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R Z2212 u44 44),Z6535,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3162 127),(R (R Z7277 u82 82) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4350⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4860,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1389,Z5951,Z1389,Z1389⟩,⟨Z2492,(R Z6688 u44 44),Z2492,Z2492⟩,⟨Z3439,(R Z7657 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5213 u38 38) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1765,Z6168,Z1765,Z1765⟩,⟨(R u124 Z2678 124),(R (R Z7048 u44 44) u82 82),(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3692,Z7841,Z3692,Z3692⟩⟩,⟨⟨(R u15 Z730 15),Z5546,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2016,(R (R Z6332 u44 44) u85 85),Z2016,Z2016⟩,⟨(R u124 Z2992 124),(R (R Z7176 u28 28) u82 82),(R u124 Z2992 124),(R u124 Z2992 124)⟩,Z4006⟩,⟨⟨(R (R (R Z995 u4 4) u24 24) u28 28),Z5744,(R (R (R Z995 u4 4) u24 24) u28 28),(R (R (R Z995 u4 4) u24 24) u28 28)⟩,⟨(R u124 Z2274 124),(R Z6564 u118 118),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R Z3224 u118 118),(R Z7334 u28 28),(R Z3224 u118 118),(R Z3224 u118 118)⟩,Z4438⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u84 84),Z4890,(R (R u68 Z190 68) u84 84),(R (R u68 Z190 68) u84 84)⟩,⟨(R u94 Z1483 94),(R Z6067 u70 70),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2528 113),(R Z6891 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3517,(R (R Z7681 u28 28) u44 44),Z3517,Z3517⟩⟩,⟨⟨(R Z510 u106 106),(R Z5262 u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1817,(R (R Z6207 u82 82) u104 104),Z1817,Z1817⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7081 u85 85),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3737⟩,⟨⟨(R u79 Z752 79),Z5577,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2051 u38 38),(R Z6432 u44 44),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u127 Z3062 127),(R Z7219 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4154 u38 38)⟩,⟨⟨(R u88 Z1218 88),Z5776,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2341,Z6599,Z2341,Z2341⟩,⟨(R u127 Z3255 127),(R Z7388 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩,Z4538⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4636,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1288,(R Z5813 u38 38),Z1288,Z1288⟩,⟨Z2378,(R Z6642 u104 104),Z2378,Z2378⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z7479 u44 44) u85 85),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z5139 u38 38),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6108,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2550 49),(R (R Z6972 u28 28) u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3615,(R (R Z7761 u44 44) u118 118),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z621 15),(R Z5304 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1894 u38 38),(R Z6246 u28 28),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2870,(R Z7132 u44 44),Z2870,Z2870⟩,Z3811⟩,⟨⟨(R u79 Z794 79),Z5642,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u42 Z2142 42),(R (R Z6475 u28 28) u44 44),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u124 Z3120 124),(R Z7256 u82 82),(R u124 Z3120 124),(R u124 Z3120 124)⟩,(R Z4238 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4775 u38 38) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u94 Z1333 94),Z5859,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6672,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3380,(R Z7626 u44 44),Z3380,Z3380⟩⟩,⟨⟨(R (R Z378 u4 4) u24 24),(R Z5164 u38 38),(R (R Z378 u4 4) u24 24),(R (R Z378 u4 4) u24 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6148,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),(R (R (R Z7020 u70 70) u104 104) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3663,(R (R Z7821 u104 104) u118 118),Z3663,Z3663⟩⟩,⟨⟨(R Z692 u30 30),Z5495,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1923,Z6292,Z1923,Z1923⟩,⟨(R u113 Z2947 113),Z7160,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3875⟩,⟨⟨Z917,(R Z5722 u38 38),Z917,Z917⟩,⟨Z2223,(R Z6544 u104 104),Z2223,Z2223⟩,⟨(R u127 Z3166 127),(R (R Z7284 u44 44) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4360⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4865,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1421,(R (R Z6034 u70 70) u82 82),Z1421,Z1421⟩,⟨Z2503,Z6699,Z2503,Z2503⟩,⟨Z3458,(R (R (R Z7668 u28 28) u44 44) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z450 65),(R Z5232 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1788,(R Z6184 u82 82),Z1788,Z1788⟩,⟨(R u124 Z2690 124),(R Z7053 u85 85),(R u124 Z2690 124),(R u124 Z2690 124)⟩,Z3701⟩,⟨⟨(R u15 Z737 15),(R Z5553 u38 38),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z2027 u104 104),(R (R Z6344 u85 85) u118 118),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u124 Z3004 124),(R Z7184 u82 82),(R u124 Z3004 124),(R u124 Z3004 124)⟩,Z4028⟩,⟨⟨Z1129,(R Z5753 u38 38),Z1129,Z1129⟩,⟨Z2295,Z6571,Z2295,Z2295⟩,⟨(R u63 Z3236 63),(R (R Z7341 u28 28) u118 118),(R u63 Z3236 63),(R u63 Z3236 63)⟩,Z4454⟩⟩,⟨⟨⟨Z194,(R Z5059 u84 84),Z194,Z194⟩,⟨(R u94 (R u86 Z1531 86) 94),(R (R Z6075 u70 70) u104 104),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u113 Z2532 113),(R Z6900 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3536,(R Z7686 u28 28),Z3536,Z3536⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z5268 u38 38) u84 84),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1824,(R (R Z6214 u44 44) u82 82),Z1824,Z1824⟩,⟨Z2806,(R Z7100 u104 104),Z2806,Z2806⟩,Z3747⟩,⟨⟨(R u79 Z757 79),Z5583,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2056 u38 38),(R Z6444 u118 118),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u124 Z3101 124),(R (R Z7225 u82 82) u118 118),(R u124 Z3101 124),(R u124 Z3101 124)⟩,Z4170⟩,⟨⟨(R u88 Z1228 88),Z5782,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2345,Z6608,Z2345,Z2345⟩,⟨(R u127 Z3259 127),(R (R Z7425 u28 28) u85 85),(R u127 Z3259 127),(R u127 Z3259 127)⟩,Z4560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4678,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1308,Z5825,Z1308,Z1308⟩,⟨Z2388,(R Z6650 u104 104),Z2388,Z2388⟩,⟨Z3317,(R (R Z7573 u28 28) u44 44),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z331 79),Z5145,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6124 u28 28),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2575 113),(R (R Z6978 u28 28) u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3619,(R Z7766 u118 118),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z648 79),(R Z5311 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1900,Z6260,Z1900,Z1900⟩,⟨(R Z2883 u24 24),Z7136,(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3817⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5674 u38 38),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u42 Z2146 42),(R Z6482 u28 28),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3124,(R Z7264 u82 82),Z3124,Z3124⟩,(R Z4251 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4815,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1364 u28 28),Z5870,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6678 u44 44),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3397,(R Z7646 u28 28),Z3397,Z3397⟩⟩,⟨⟨Z406,Z5169,Z406,Z406⟩,⟨(R Z1735 u38 38),Z6155,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2647,(R (R Z7036 u70 70) u118 118),Z2647,Z2647⟩,⟨Z3670,(R Z7827 u104 104),Z3670,Z3670⟩⟩,⟨⟨(R u94 Z707 94),Z5534,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z6311 u85 85),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2956 113),(R (R Z7165 u44 44) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3886⟩,⟨⟨Z941,Z5728,Z941,Z941⟩,⟨Z2231,(R Z6551 u44 44),Z2231,Z2231⟩,⟨Z3194,(R Z7291 u82 82),Z3194,Z3194⟩,Z4384⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4872 u38 38),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z6040 u70 70),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2514 49),Z6707,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3488,(R (R Z7672 u28 28) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z5238 u38 38) u84 84),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1797,(R Z6195 u82 82),Z1797,Z1797⟩,⟨(R u49 Z2706 49),(R Z7061 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3715⟩,⟨⟨(R u79 Z744 79),Z5560,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2037,(R Z6404 u28 28),Z2037,Z2037⟩,⟨(R u63 Z3037 63),(R (R Z7192 u82 82) u85 85),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4040⟩,⟨⟨(R u88 Z1161 88),(R Z5758 u38 38),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2326,Z6580,Z2326,Z2326⟩,⟨(R u63 Z3247 63),(R Z7357 u44 44),(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4466⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5069 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u94 Z1538 94),(R (R Z6083 u44 44) u70 70),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u113 Z2537 113),(R (R Z6907 u70 70) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3553,(R Z7748 u104 104),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z551 79),(R Z5274 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u68 Z1848 68),(R Z6220 u82 82),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u127 Z2834 127),(R Z7108 u28 28),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3760⟩,⟨⟨(R u15 Z761 15),Z5602,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u42 Z2093 42),(R Z6456 u28 28),(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R u124 Z3108 124),(R (R (R Z7233 u28 28) u44 44) u82 82),(R u124 Z3108 124),(R u124 Z3108 124)⟩,Z4186⟩,⟨⟨Z1241,(R Z5791 u38 38),Z1241,Z1241⟩,⟨Z2351,Z6619,Z2351,Z2351⟩,⟨Z3264,(R (R Z7431 u28 28) u85 85),Z3264,Z3264⟩,Z4576⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4696,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1317,Z5831,Z1317,Z1317⟩,⟨(R Z2396 u106 106),(R Z6656 u44 44),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3324,Z7596,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z341 79),Z5152,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1630 u24 24) u30 30),Z6135,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2598 49),(R (R Z6994 u70 70) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3635,(R (R Z7780 u104 104) u118 118),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z659 79),(R Z5455 u38 38),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1907,(R Z6274 u44 44),Z1907,Z1907⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7152 u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3831⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5712,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u42 Z2156 42),(R (R Z6488 u28 28) u118 118),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3151 127),(R (R (R Z7273 u44 44) u82 82) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1375,Z5931,Z1375,Z1375⟩,⟨(R Z2476 u44 44),(R (R Z6683 u44 44) u118 118),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3433,(R (R Z7650 u28 28) u118 118),Z3433,Z3433⟩⟩,⟨⟨Z429,Z5186,Z429,Z429⟩,⟨(R Z1759 u106 106),Z6160,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2666,(R Z7044 u82 82),Z2666,Z2666⟩,⟨Z3686,(R Z7833 u44 44),Z3686,Z3686⟩⟩,⟨⟨(R u94 Z716 94),Z5539,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1978,(R (R Z6322 u85 85) u104 104),Z1978,Z1978⟩,⟨Z2972,Z7171,Z2972,Z2972⟩,Z3990⟩,⟨⟨(R Z966 u84 84),Z5739,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2238,Z6559,Z2238,Z2238⟩,⟨(R u94 Z3213 94),Z7328,(R u94 Z3213 94),(R u94 Z3213 94)⟩,Z4422⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4878,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1470 u30 30),(R Z6062 u70 70),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2524 49),(R (R Z6884 u70 70) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3495,(R Z7677 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R Z506 u76 76),(R Z5255 u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1812,(R Z6200 u82 82),Z1812,Z1812⟩,⟨(R u113 Z2738 113),(R Z7066 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3721⟩,⟨⟨(R u79 Z748 79),Z5565,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2047,Z6416,Z2047,Z2047⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z7201 u82 82) u85 85),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,Z4134⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),Z5764,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2331,Z6588,Z2331,Z2331⟩,⟨(R u127 Z3251 127),(R (R Z7378 u44 44) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R Z4519 u38 38)⟩⟩,⟨⟨⟨(R Z268 u22 22),Z5104,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u94 Z1542 94),(R Z6091 u70 70),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2542 49),(R (R Z6916 u70 70) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3569,(R Z7753 u104 104),Z3569,Z3569⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5281 u38 38) u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1858,(R (R Z6228 u82 82) u118 118),Z1858,Z1858⟩,⟨(R u127 Z2846 127),(R Z7112 u28 28),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3764⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z5609,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z2122,(R Z6463 u28 28),Z2122,Z2122⟩,⟨(R u124 Z3112 124),(R (R Z7237 u28 28) u82 82),(R u124 Z3112 124),(R u124 Z3112 124)⟩,(R Z4210 u84 84)⟩,⟨⟨Z1262,(R Z5802 u38 38),Z1262,Z1262⟩,⟨Z2358,Z6628,Z2358,Z2358⟩,⟨(R u63 Z3272 63),(R Z7450 u85 85),(R u63 Z3272 63),(R u63 Z3272 63)⟩,(R Z4598 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4626,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1285,(R Z5808 u38 38),Z1285,Z1285⟩,⟨(R Z2372 u38 38),(R (R Z6636 u44 44) u104 104),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3293 127),(R (R (R Z7472 u85 85) u104 104) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z302 15),Z5111,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6103 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2547 49),(R (R (R Z6934 u28 28) u70 70) u85 85),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3595,Z7758,Z3595,Z3595⟩⟩,⟨⟨(R (R (R u12 (R Z590 u4 4) 12) u28 28) u44 44),(R Z5299 u84 84),(R (R (R u12 (R Z590 u4 4) 12) u28 28) u44 44),(R (R (R u12 (R Z590 u4 4) 12) u28 28) u44 44)⟩,⟨Z1871,(R Z6236 u85 85),Z1871,Z1871⟩,⟨Z2855,(R Z7117 u28 28),Z2855,Z2855⟩,Z3794⟩,⟨⟨(R u79 Z788 79),Z5628,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2134 u106 106),(R Z6471 u28 28),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u124 Z3117 124),(R (R Z7252 u44 44) u82 82),(R u124 Z3117 124),(R u124 Z3117 124)⟩,(R Z4232 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4720,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u94 Z1326 94),Z5854,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2401,(R Z6667 u118 118),Z2401,Z2401⟩,⟨Z3373,(R Z7617 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z353,(R Z5160 u38 38),Z353,Z353⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6143 u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2624 113),(R (R (R Z7017 u44 44) u70 70) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3645,(R Z7808 u44 44),Z3645,Z3645⟩⟩,⟨⟨Z680,(R Z5473 u38 38),Z680,Z680⟩,⟨Z1919,(R Z6287 u118 118),Z1919,Z1919⟩,⟨(R u113 Z2940 113),(R Z7157 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3866⟩,⟨⟨(R Z887 u22 22),(R Z5719 u38 38),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z2214 u44 44),Z6536,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3163 127),(R (R Z7278 u44 44) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4354⟩⟩,⟨⟨⟨Z88,Z4862,Z88,Z88⟩,⟨Z1390,(R Z6030 u70 70),Z1390,Z1390⟩,⟨Z2493,Z6691,Z2493,Z2493⟩,⟨Z3452,(R (R Z7660 u28 28) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z446 65),(R Z5224 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1770,(R Z6170 u82 82),Z1770,Z1770⟩,⟨(R u124 Z2681 124),(R Z7050 u82 82),(R u124 Z2681 124),(R u124 Z2681 124)⟩,⟨Z3694,(R (R Z7844 u44 44) u118 118),Z3694,Z3694⟩⟩,⟨⟨(R u15 Z731 15),Z5547,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2022,(R Z6336 u85 85),Z2022,Z2022⟩,⟨(R u124 Z2995 124),(R (R Z7181 u82 82) u104 104),(R u124 Z2995 124),(R u124 Z2995 124)⟩,Z4012⟩,⟨⟨(R (R (R Z996 u4 4) u24 24) u28 28),Z5746,(R (R (R Z996 u4 4) u24 24) u28 28),(R (R (R Z996 u4 4) u24 24) u28 28)⟩,⟨(R u124 Z2276 124),Z6566,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u63 Z3232 63),(R (R Z7336 u28 28) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4446⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u84 84),Z4894,(R (R (R u68 Z191 68) u76 76) u84 84),(R (R (R u68 Z191 68) u76 76) u84 84)⟩,⟨(R Z1499 u85 85),(R Z6068 u70 70),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u113 Z2529 113),(R (R Z6894 u70 70) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3522,(R (R Z7683 u28 28) u118 118),Z3522,Z3522⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5264 u84 84),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1818,(R (R Z6208 u82 82) u104 104),Z1818,Z1818⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7095 u28 28),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3741⟩,⟨⟨(R u79 Z753 79),Z5578,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2052 u38 38),Z6436,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u127 Z3063 127),(R (R Z7220 u82 82) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4156 u38 38)⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),Z5778,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2342,Z6600,Z2342,Z2342⟩,⟨(R u127 Z3256 127),(R Z7397 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩,Z4542⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4640,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1296,(R Z5815 u38 38),Z1296,Z1296⟩,⟨Z2382,(R Z6643 u104 104),Z2382,Z2382⟩,⟨(R u127 Z3298 127),(R (R Z7480 u44 44) u85 85),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z317 15),Z5140,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6112 u85 85),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2551 49),(R (R Z6973 u28 28) u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3616,(R Z7762 u44 44),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z622 15),(R Z5306 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1896 u38 38),(R Z6248 u28 28),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2871,Z7133,Z2871,Z2871⟩,Z3813⟩,⟨⟨(R Z810 u76 76),Z5643,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u42 Z2143 42),(R (R Z6476 u28 28) u44 44),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u124 Z3121 124),(R (R Z7258 u82 82) u104 104),(R u124 Z3121 124),(R u124 Z3121 124)⟩,(R Z4240 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4780 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1338 u82 82),Z5863,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6674 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3392,Z7631,Z3392,Z3392⟩⟩,⟨⟨(R (R Z379 u4 4) u24 24),Z5166,(R (R Z379 u4 4) u24 24),(R (R Z379 u4 4) u24 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6150 u44 44),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),(R (R Z7022 u44 44) u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3665,(R (R Z7823 u44 44) u104 104),Z3665,Z3665⟩⟩,⟨⟨(R Z694 u30 30),Z5499,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1955,(R (R Z6302 u28 28) u85 85),Z1955,Z1955⟩,⟨(R u113 Z2952 113),Z7162,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3879⟩,⟨⟨Z922,(R Z5724 u38 38),Z922,Z922⟩,⟨Z2224,Z6546,Z2224,Z2224⟩,⟨Z3175,(R (R (R Z7285 u44 44) u82 82) u118 118),Z3175,Z3175⟩,Z4366⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4868 u38 38),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u124 Z1424 124),(R (R Z6035 u70 70) u82 82),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R Z2504 u104 104),Z6700,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3460,(R (R Z7669 u28 28) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u65 Z452 65),(R Z5234 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1789,(R (R Z6186 u28 28) u82 82),Z1789,Z1789⟩,⟨(R Z2696 u84 84),Z7055,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3703⟩,⟨⟨(R u15 Z741 15),(R Z5555 u38 38),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2028 u104 104),(R Z6347 u85 85),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u124 Z3006 124),(R (R Z7186 u82 82) u118 118),(R u124 Z3006 124),(R u124 Z3006 124)⟩,Z4032⟩,⟨⟨Z1142,(R Z5755 u38 38),Z1142,Z1142⟩,⟨Z2300,(R Z6575 u104 104),Z2300,Z2300⟩,⟨(R u63 Z3238 63),(R Z7342 u28 28),(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4456⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z5062 u84 84),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z6079 u70 70),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u113 Z2533 113),(R (R Z6901 u70 70) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3539,(R Z7736 u44 44),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z525 15),(R Z5269 u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1830,(R (R Z6215 u44 44) u82 82),Z1830,Z1830⟩,⟨(R u63 Z2814 63),(R Z7102 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3749⟩,⟨⟨Z758,Z5585,Z758,Z758⟩,⟨Z2083,Z6448,Z2083,Z2083⟩,⟨(R u124 Z3105 124),(R (R Z7228 u28 28) u82 82),(R u124 Z3105 124),(R u124 Z3105 124)⟩,Z4174⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),Z5783,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2347,(R Z6611 u44 44),Z2347,Z2347⟩,⟨(R u127 Z3260 127),(R (R Z7426 u28 28) u85 85),(R u127 Z3260 127),(R u127 Z3260 127)⟩,Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4680,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1309 u28 28) u30 30),Z5827,(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2389,(R Z6651 u104 104),Z2389,Z2389⟩,⟨Z3318,(R Z7575 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z334 79),(R Z5148 u38 38),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),Z6130,(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6979 u28 28) u70 70),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3620,Z7767,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z656 79),(R Z5422 u38 38),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1901,(R Z6266 u104 104),Z1901,Z1901⟩,⟨(R Z2884 u24 24),Z7139,(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3823⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5694,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u42 Z2153 42),(R Z6483 u28 28),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u63 Z3127 63),(R (R Z7267 u44 44) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4252 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4817 u38 38),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1366 u28 28),Z5883,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6679 u44 44),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3399,(R (R Z7647 u28 28) u44 44),Z3399,Z3399⟩⟩,⟨⟨(R u1 Z414 1),Z5178,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1750,Z6156,Z1750,Z1750⟩,⟨Z2653,(R Z7037 u82 82),Z2653,Z2653⟩,⟨Z3680,(R (R Z7828 u104 104) u118 118),Z3680,Z3680⟩⟩,⟨⟨(R u94 Z709 94),Z5536,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z6312 u85 85),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2958 113),(R Z7166 u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3923⟩,⟨⟨Z961,Z5729,Z961,Z961⟩,⟨Z2235,(R Z6552 u44 44),Z2235,Z2235⟩,⟨(R Z3200 u30 30),(R (R Z7292 u82 82) u118 118),(R Z3200 u30 30),(R Z3200 u30 30)⟩,(R Z4388 u38 38)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4873 u38 38),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1447,(R (R Z6054 u28 28) u70 70),Z1447,Z1447⟩,⟨(R u49 Z2515 49),Z6708,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3489,(R (R Z7673 u28 28) u44 44),Z3489,Z3489⟩⟩,⟨⟨(R u42 (R u12 Z472 12) 42),(R Z5243 u84 84),(R u42 (R u12 Z472 12) 42),(R u42 (R u12 Z472 12) 42)⟩,⟨Z1799,(R Z6196 u82 82),Z1799,Z1799⟩,⟨(R u49 Z2707 49),Z7062,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3716⟩,⟨⟨(R u79 Z745 79),Z5561,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2038,Z6410,Z2038,Z2038⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R (R Z7195 u82 82) u85 85) u104 104),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,(R Z4122 u84 84)⟩,⟨⟨(R u88 Z1162 88),(R Z5760 u38 38),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2328,(R Z6583 u44 44),Z2328,Z2328⟩,⟨(R u127 Z3248 127),(R Z7360 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4500⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5070 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u94 Z1539 94),(R (R Z6084 u44 44) u70 70),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u113 Z2538 113),(R (R (R Z6910 u70 70) u82 82) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3559,(R (R Z7749 u44 44) u104 104),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5277 u38 38) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1852,(R Z6222 u82 82),Z1852,Z1852⟩,⟨(R u127 Z2837 127),(R Z7109 u28 28),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3761⟩,⟨⟨(R u15 Z762 15),Z5604,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2096,(R Z6458 u28 28),Z2096,Z2096⟩,⟨(R u124 Z3109 124),(R (R Z7234 u28 28) u82 82),(R u124 Z3109 124),(R u124 Z3109 124)⟩,(R Z4196 u84 84)⟩,⟨⟨Z1242,(R Z5792 u38 38),Z1242,Z1242⟩,⟨Z2352,(R Z6623 u118 118),Z2352,Z2352⟩,⟨(R u63 Z3266 63),(R (R (R Z7432 u28 28) u85 85) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩,Z4580⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4700,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1318,Z5832,Z1318,Z1318⟩,⟨(R Z2397 u106 106),Z6659,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3325,Z7604,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z343 79),Z5153,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z6136,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 Z2610 49),(R Z6995 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3639,(R Z7787 u44 44),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z660 79),Z5460,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1911,(R Z6276 u44 44),Z1911,Z1911⟩,⟨Z2912,(R (R Z7153 u44 44) u104 104),Z2912,Z2912⟩,Z3832⟩,⟨⟨Z878,Z5713,Z878,Z878⟩,⟨(R (R u42 Z2159 42) u44 44),(R Z6490 u28 28),(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,⟨(R u127 Z3152 127),(R (R Z7274 u82 82) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4326⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4825,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1376,(R Z5935 u44 44),Z1376,Z1376⟩,⟨(R Z2477 u44 44),(R (R Z6684 u44 44) u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3434,(R Z7651 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z434 65),Z5187,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1760 u106 106),(R Z6163 u118 118),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2668 u60 60),(R Z7045 u82 82),(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3689,(R (R Z7835 u44 44) u118 118),Z3689,Z3689⟩⟩,⟨⟨(R Z719 u70 70),Z5541,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z2001,(R (R Z6324 u85 85) u104 104),Z2001,Z2001⟩,⟨(R u42 Z2982 42),(R Z7172 u118 118),(R u42 Z2982 42),(R u42 Z2982 42)⟩,Z3992⟩,⟨⟨(R Z967 u84 84),Z5740,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2240,Z6560,Z2240,Z2240⟩,⟨(R u94 Z3216 94),(R Z7330 u118 118),(R u94 Z3216 94),(R u94 Z3216 94)⟩,Z4426⟩⟩,⟨⟨⟨(R u68 Z180 68),Z4879,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R Z1471 u30 30),(R Z6063 u70 70),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2525 113),(R Z6885 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3496,(R (R Z7678 u28 28) u44 44),Z3496,Z3496⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5258 u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1813,(R Z6203 u82 82),Z1813,Z1813⟩,⟨(R u113 Z2743 113),Z7067,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3724⟩,⟨⟨(R u79 Z749 79),Z5572,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2048,(R Z6423 u104 104),Z2048,Z2048⟩,⟨(R u127 Z3056 127),(R (R Z7215 u28 28) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4138⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),Z5765,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2338,Z6591,Z2338,Z2338⟩,⟨(R u127 Z3252 127),(R Z7379 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4520 u38 38)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z5105,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R (R Z6095 u70 70) u118 118),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u49 Z2543 49),(R Z6919 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3572,(R Z7754 u44 44),Z3572,Z3572⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u28 28),(R (R Z5282 u38 38) u84 84),(R (R u12 (R Z586 u4 4) 12) u28 28),(R (R u12 (R Z586 u4 4) 12) u28 28)⟩,⟨(R u68 Z1859 68),(R Z6230 u82 82),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u127 Z2847 127),(R (R Z7113 u28 28) u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3765⟩,⟨⟨(R u15 Z766 15),Z5611,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2128,(R Z6464 u28 28),Z2128,Z2128⟩,⟨(R u124 Z3113 124),(R Z7248 u82 82),(R u124 Z3113 124),(R u124 Z3113 124)⟩,(R Z4211 u84 84)⟩,⟨⟨Z1268,(R Z5803 u38 38),Z1268,Z1268⟩,⟨(R u42 Z2360 42),(R Z6629 u104 104),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3273 63),(R (R Z7468 u85 85) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩,(R Z4601 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4628,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1286,(R Z5810 u38 38),Z1286,Z1286⟩,⟨Z2376,(R Z6639 u104 104),Z2376,Z2376⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z7473 u85 85) u104 104),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u15 Z305 15),Z5112,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6104 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2548 49),(R (R Z6945 u70 70) u85 85),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3613,(R Z7759 u44 44),Z3613,Z3613⟩⟩,⟨⟨(R (R (R u12 (R Z591 u4 4) 12) u28 28) u44 44),(R Z5300 u84 84),(R (R (R u12 (R Z591 u4 4) 12) u28 28) u44 44),(R (R (R u12 (R Z591 u4 4) 12) u28 28) u44 44)⟩,⟨(R Z1892 u38 38),Z6242,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2859,(R Z7130 u104 104),Z2859,Z2859⟩,Z3799⟩,⟨⟨(R u79 Z792 79),Z5629,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2135,(R Z6472 u28 28),Z2135,Z2135⟩,⟨(R u124 Z3118 124),(R Z7254 u82 82),(R u124 Z3118 124),(R u124 Z3118 124)⟩,(R Z4234 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4759 u38 38),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u94 Z1327 94),Z5856,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6668 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3375,(R Z7624 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R Z5161 u38 38),(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6144 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),(R (R Z7018 u70 70) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3656,(R Z7819 u104 104),Z3656,Z3656⟩⟩,⟨⟨Z682,(R Z5477 u38 38),Z682,Z682⟩,⟨Z1920,(R Z6288 u118 118),Z1920,Z1920⟩,⟨(R u113 Z2943 113),(R Z7158 u44 44),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3868⟩,⟨⟨Z888,(R Z5720 u38 38),Z888,Z888⟩,⟨Z2217,Z6540,Z2217,Z2217⟩,⟨(R u127 Z3164 127),(R Z7282 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4356⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4863,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1392,(R Z6031 u70 70),Z1392,Z1392⟩,⟨(R Z2501 u104 104),(R Z6695 u118 118),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3455,(R (R Z7662 u28 28) u44 44),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5226 u38 38) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1786,(R (R Z6174 u82 82) u85 85),Z1786,Z1786⟩,⟨(R u124 Z2684 124),(R (R Z7051 u82 82) u118 118),(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3696,(R (R Z7848 u44 44) u118 118),Z3696,Z3696⟩⟩,⟨⟨(R u15 Z734 15),Z5550,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z2024 u104 104),(R Z6338 u85 85),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2998,(R Z7182 u82 82),Z2998,Z2998⟩,(R Z4014 u38 38)⟩,⟨⟨(R Z1046 u22 22),Z5747,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u124 Z2285 124),Z6567,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u63 Z3233 63),(R (R Z7338 u28 28) u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4448⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u84 84),Z4897,(R (R (R u68 Z192 68) u76 76) u84 84),(R (R (R u68 Z192 68) u76 76) u84 84)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z6071 u70 70),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u113 Z2530 113),(R Z6895 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3524,(R Z7684 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z512,(R Z5265 u84 84),Z512,Z512⟩,⟨Z1819,(R Z6211 u82 82),Z1819,Z1819⟩,⟨(R (R Z2778 u22 22) u38 38),Z7097,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3742⟩,⟨⟨(R u79 Z754 79),Z5580,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2053 u38 38),Z6439,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u124 Z3099 124),(R (R Z7222 u44 44) u82 82),(R u124 Z3099 124),(R u124 Z3099 124)⟩,Z4160⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),Z5779,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2343,(R Z6603 u104 104),Z2343,Z2343⟩,⟨(R u127 Z3257 127),(R (R Z7416 u85 85) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4554 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4648,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1297,Z5823,Z1297,Z1297⟩,⟨Z2383,(R (R Z6647 u104 104) u118 118),Z2383,Z2383⟩,⟨(R u127 Z3299 127),(R Z7569 u28 28),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z320 15),Z5143,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6120,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2569 113),(R (R (R Z6975 u28 28) u70 70) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3617,Z7763,Z3617,Z3617⟩⟩,⟨⟨(R u79 Z645 79),(R Z5307 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1897,Z6254,Z1897,Z1897⟩,⟨Z2873,Z7134,Z2873,Z2873⟩,Z3814⟩,⟨⟨Z811,Z5647,Z811,Z811⟩,⟨(R u42 Z2144 42),(R Z6479 u28 28),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u124 Z3122 124),(R (R Z7260 u44 44) u82 82),(R u124 Z3122 124),(R u124 Z3122 124)⟩,(R Z4244 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4781 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1341,Z5865,Z1341,Z1341⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6675 u44 44),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3394,(R Z7643 u28 28),Z3394,Z3394⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),Z5167,(R u88 (R u68 Z385 68) 88),(R u88 (R u68 Z385 68) 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6151 u44 44),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),(R (R Z7027 u44 44) u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3666,(R (R Z7824 u44 44) u104 104),Z3666,Z3666⟩⟩,⟨⟨(R u94 Z703 94),Z5532,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z6304 u28 28) u85 85),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2953 113),(R Z7163 u44 44),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3880⟩,⟨⟨Z934,Z5726,Z934,Z934⟩,⟨Z2229,Z6547,Z2229,Z2229⟩,⟨Z3177,(R (R Z7286 u44 44) u82 82),Z3177,Z3177⟩,Z4370⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4870 u38 38),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u124 Z1427 124),(R (R Z6036 u70 70) u82 82),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R Z2505 u104 104),(R Z6702 u118 118),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3462,(R (R Z7670 u28 28) u104 104),Z3462,Z3462⟩⟩,⟨⟨Z459,(R Z5236 u84 84),Z459,Z459⟩,⟨Z1791,(R (R Z6188 u28 28) u82 82),Z1791,Z1791⟩,⟨Z2700,(R Z7056 u28 28),Z2700,Z2700⟩,Z3707⟩,⟨⟨(R u79 Z742 79),(R Z5556 u38 38),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2035,(R Z6348 u85 85),Z2035,Z2035⟩,⟨Z3009,(R Z7187 u82 82),Z3009,Z3009⟩,Z4034⟩,⟨⟨(R Z1153 u24 24),(R Z5756 u38 38),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2318,(R Z6576 u104 104),Z2318,Z2318⟩,⟨(R u63 Z3239 63),(R Z7355 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩,Z4458⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5064 u38 38) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z6080 u70 70),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u113 Z2534 113),(R (R Z6904 u70 70) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3542,(R Z7741 u104 104),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z531 15),(R Z5271 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1842 u4 4) u44 44),(R (R Z6216 u44 44) u82 82),(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,⟨(R u63 Z2815 63),Z7104,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3756⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z5598,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u42 Z2084 42),(R Z6454 u28 28),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u124 Z3106 124),(R (R Z7229 u28 28) u82 82),(R u124 Z3106 124),(R u124 Z3106 124)⟩,Z4176⟩,⟨⟨Z1235,Z5785,Z1235,Z1235⟩,⟨Z2348,(R Z6612 u44 44),Z2348,Z2348⟩,⟨(R u127 Z3261 127),(R (R (R Z7427 u28 28) u85 85) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩,Z4572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4684,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5828,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2390,(R Z6652 u104 104),Z2390,Z2390⟩,⟨Z3320,(R Z7577 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z335 79),Z5149,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),Z6131,(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨Z2594,(R (R (R Z6980 u28 28) u70 70) u118 118),Z2594,Z2594⟩,⟨Z3632,(R Z7768 u118 118),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z657 79),Z5427,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1905,(R Z6268 u104 104),Z1905,Z1905⟩,⟨(R u88 Z2892 88),Z7144,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3829⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5708 u38 38),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u42 Z2154 42),(R Z6484 u28 28),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u63 Z3128 63),(R Z7271 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4314⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4818,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1369,(R Z5907 u28 28),Z1369,Z1369⟩,⟨Z2454,(R Z6680 u44 44),Z2454,Z2454⟩,⟨Z3405,(R Z7648 u28 28),Z3405,Z3405⟩⟩,⟨⟨(R u1 Z415 1),Z5179,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1751,Z6158,Z1751,Z1751⟩,⟨Z2654,(R (R Z7041 u28 28) u82 82),Z2654,Z2654⟩,⟨Z3683,(R (R Z7830 u104 104) u118 118),Z3683,Z3683⟩⟩,⟨⟨Z710,Z5537,Z710,Z710⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z6314 u85 85),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨Z2961,Z7167,Z2961,Z2961⟩,Z3978⟩,⟨⟨(R Z964 u84 84),Z5731,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2236,Z6555,Z2236,Z2236⟩,⟨Z3209,(R (R Z7295 u28 28) u85 85),Z3209,Z3209⟩,Z4408⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4875 u38 38),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1464,(R (R Z6055 u28 28) u70 70),Z1464,Z1464⟩,⟨(R u49 Z2518 49),(R Z6711 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3491,(R Z7675 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u42 (R u12 Z475 12) 42),(R Z5244 u84 84),(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨Z1808,(R Z6198 u82 82),Z1808,Z1808⟩,⟨(R u49 Z2718 49),(R Z7063 u44 44),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3718⟩,⟨⟨(R u79 Z746 79),Z5562,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2039,Z6411,Z2039,Z2039⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z7196 u82 82) u85 85),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,(R Z4123 u84 84)⟩,⟨⟨(R u88 Z1165 88),Z5762,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2329,(R Z6584 u44 44),Z2329,Z2329⟩,⟨(R u127 Z3249 127),Z7361,(R u127 Z3249 127),(R u127 Z3249 127)⟩,Z4514⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5072 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z6088 u70 70),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 Z2540 113),(R (R (R Z6912 u44 44) u70 70) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3560,(R Z7751 u104 104),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5279 u38 38) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u68 Z1853 68),(R Z6223 u82 82),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u127 Z2840 127),(R Z7110 u28 28),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3762⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z5607,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z2109,(R Z6459 u28 28),Z2109,Z2109⟩,⟨(R u124 Z3110 124),(R (R Z7235 u28 28) u82 82),(R u124 Z3110 124),(R u124 Z3110 124)⟩,(R Z4202 u84 84)⟩,⟨⟨Z1259,(R Z5793 u38 38),Z1259,Z1259⟩,⟨(R u42 Z2354 42),(R Z6624 u118 118),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3267 63),(R (R Z7446 u85 85) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩,Z4588⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4710,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u94 Z1320 94),Z5834,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2398,Z6660,Z2398,Z2398⟩,⟨Z3326,(R Z7612 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z344 79),Z5154,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1659,Z6139,Z1659,Z1659⟩,⟨(R u113 Z2621 113),(R (R Z6996 u44 44) u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3641,(R Z7788 u44 44),Z3641,Z3641⟩⟩,⟨⟨Z669,Z5463,Z669,Z669⟩,⟨Z1912,Z6282,Z1912,Z1912⟩,⟨(R u49 Z2920 49),(R Z7154 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3847⟩,⟨⟨Z879,Z5714,Z879,Z879⟩,⟨(R (R u42 Z2160 42) u44 44),(R Z6491 u28 28),(R (R u42 Z2160 42) u44 44),(R (R u42 Z2160 42) u44 44)⟩,⟨(R u127 Z3153 127),(R (R Z7275 u82 82) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4334 u38 38)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4850 u38 38),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1381,Z5939,Z1381,Z1381⟩,⟨Z2478,(R Z6686 u44 44),Z2478,Z2478⟩,⟨Z3436,(R (R Z7653 u28 28) u104 104),Z3436,Z3436⟩⟩,⟨⟨(R u65 Z437 65),Z5189,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1762 u106 106),(R Z6164 u118 118),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2670,(R (R Z7046 u82 82) u104 104),Z2670,Z2670⟩,⟨Z3690,(R Z7836 u44 44),Z3690,Z3690⟩⟩,⟨⟨(R u15 Z727 15),(R Z5542 u38 38),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2002,(R (R Z6330 u44 44) u85 85),Z2002,Z2002⟩,⟨(R u42 Z2984 42),(R (R Z7173 u82 82) u85 85),(R u42 Z2984 42),(R u42 Z2984 42)⟩,Z3998⟩,⟨⟨Z969,Z5742,Z969,Z969⟩,⟨Z2241,(R Z6562 u118 118),Z2241,Z2241⟩,⟨(R u94 Z3219 94),Z7331,(R u94 Z3219 94),(R u94 Z3219 94)⟩,Z4432⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u76 76) u84 84),Z4880,(R (R (R u68 Z188 68) u76 76) u84 84),(R (R (R u68 Z188 68) u76 76) u84 84)⟩,⟨(R u94 Z1479 94),(R Z6064 u70 70),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2526 113),(R (R Z6886 u70 70) u85 85),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3498,(R (R Z7679 u28 28) u44 44),Z3498,Z3498⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5259 u38 38) u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1814,(R Z6204 u82 82),Z1814,Z1814⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R Z7070 u28 28) u85 85),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3733⟩,⟨⟨(R u79 Z750 79),Z5573,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2049,(R Z6430 u44 44),Z2049,Z2049⟩,⟨(R u127 Z3057 127),(R Z7217 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4146⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),Z5774,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2339,(R Z6595 u118 118),Z2339,Z2339⟩,⟨(R u127 Z3253 127),(R (R Z7381 u104 104) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z4522⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),(R Z5106 u38 38),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R Z6098 u70 70),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u49 Z2544 49),(R (R Z6920 u28 28) u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3575,Z7755,Z3575,Z3575⟩⟩,⟨⟨(R (R u12 (R Z587 u4 4) 12) u44 44),(R (R Z5284 u38 38) u84 84),(R (R u12 (R Z587 u4 4) 12) u44 44),(R (R u12 (R Z587 u4 4) 12) u44 44)⟩,⟨(R u68 Z1860 68),(R Z6231 u82 82),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u127 Z2849 127),(R Z7114 u28 28),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3771⟩,⟨⟨(R u15 Z767 15),Z5613,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2130 u106 106),(R (R Z6466 u28 28) u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u124 Z3114 124),(R Z7249 u82 82),(R u124 Z3114 124),(R u124 Z3114 124)⟩,(R (R Z4218 u38 38) u84 84)⟩,⟨⟨Z1273,(R Z5804 u38 38),Z1273,Z1273⟩,⟨(R u42 Z2361 42),(R Z6631 u104 104),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3274 63),(R (R (R Z7469 u44 44) u85 85) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩,(R Z4606 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4634,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1287,(R Z5811 u38 38),Z1287,Z1287⟩,⟨Z2377,(R Z6640 u104 104),Z2377,Z2377⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7474 u44 44) u85 85),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z5118 u38 38),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6106,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6961 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3614,(R Z7760 u44 44),Z3614,Z3614⟩⟩,⟨⟨Z618,(R Z5303 u84 84),Z618,Z618⟩,⟨(R Z1893 u38 38),Z6244,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2860,Z7131,Z2860,Z2860⟩,Z3810⟩,⟨⟨(R u79 Z793 79),Z5639,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u42 Z2141 42),(R (R Z6474 u28 28) u44 44),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u124 Z3119 124),(R (R Z7255 u82 82) u118 118),(R u124 Z3119 124),(R u124 Z3119 124)⟩,(R Z4236 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4774 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1330,Z5857,Z1330,Z1330⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6671,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3378,(R (R Z7625 u44 44) u118 118),Z3378,Z3378⟩⟩,⟨⟨(R (R Z376 u4 4) u24 24),(R Z5162 u38 38),(R (R Z376 u4 4) u24 24),(R (R Z376 u4 4) u24 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6147,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),(R (R Z7019 u70 70) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3661,(R Z7820 u104 104),Z3661,Z3661⟩⟩,⟨⟨Z689,Z5484,Z689,Z689⟩,⟨Z1922,Z6290,Z1922,Z1922⟩,⟨(R u113 Z2946 113),Z7159,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3874⟩,⟨⟨(R Z889 u22 22),(R Z5721 u38 38),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2219,(R Z6543 u104 104),Z2219,Z2219⟩,⟨(R u127 Z3165 127),(R (R Z7283 u44 44) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4358⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4864,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1393,(R Z6032 u70 70),Z1393,Z1393⟩,⟨(R Z2502 u104 104),(R Z6696 u118 118),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3456,(R (R Z7667 u28 28) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z449 65),(R Z5229 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1787,(R (R Z6176 u82 82) u85 85),Z1787,Z1787⟩,⟨(R u124 Z2687 124),(R Z7052 u82 82),(R u124 Z2687 124),(R u124 Z2687 124)⟩,⟨Z3697,Z7850,Z3697,Z3697⟩⟩,⟨⟨(R u15 Z735 15),(R Z5551 u38 38),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2025 u104 104),(R Z6339 u85 85),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u124 Z3002 124),(R (R Z7183 u44 44) u82 82),(R u124 Z3002 124),(R u124 Z3002 124)⟩,(R Z4016 u38 38)⟩,⟨⟨(R Z1048 u22 22),Z5751,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6568,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3235 63),(R Z7340 u28 28),(R u63 Z3235 63),(R u63 Z3235 63)⟩,Z4450⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),Z4898,(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨(R u94 Z1530 94),(R (R Z6074 u70 70) u104 104),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2531 113),(R (R Z6899 u70 70) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3525,(R (R Z7685 u28 28) u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z5267 u84 84),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1821,(R Z6212 u82 82),Z1821,Z1821⟩,⟨(R (R Z2779 u22 22) u38 38),Z7098,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3746⟩,⟨⟨(R u79 Z755 79),Z5581,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2054 u38 38),(R Z6443 u118 118),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u124 Z3100 124),(R Z7224 u82 82),(R u124 Z3100 124),(R u124 Z3100 124)⟩,Z4166⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),Z5780,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2344,Z6607,Z2344,Z2344⟩,⟨(R u127 Z3258 127),(R (R Z7424 u28 28) u85 85),(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R Z4556 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4676,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1298,Z5824,Z1298,Z1298⟩,⟨Z2384,(R (R Z6648 u104 104) u118 118),Z2384,Z2384⟩,⟨(R u127 Z3300 127),(R (R Z7571 u28 28) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z328 79),Z5144,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6123 u28 28),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2570 113),(R (R (R Z6977 u28 28) u44 44) u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3618,Z7765,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z646 79),(R Z5309 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1899,Z6256,Z1899,Z1899⟩,⟨(R Z2881 u24 24),(R Z7135 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3816⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5654 u38 38),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u42 Z2145 42),(R Z6480 u28 28),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u124 Z3123 124),(R Z7262 u82 82),(R u124 Z3123 124),(R u124 Z3123 124)⟩,(R Z4250 u84 84)⟩⟩,⟨⟨⟨Z35,(R Z4804 u38 38),Z35,Z35⟩,⟨Z1356,Z5867,Z1356,Z1356⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6676 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3395,(R (R Z7645 u28 28) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),Z5168,(R u88 (R u68 Z396 68) 88),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1712,(R Z6152 u44 44),Z1712,Z1712⟩,⟨Z2645,(R (R Z7028 u44 44) u70 70),Z2645,Z2645⟩,⟨Z3668,(R (R Z7826 u44 44) u104 104),Z3668,Z3668⟩⟩,⟨⟨Z704,(R Z5533 u38 38),Z704,Z704⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z6310 u85 85),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u113 Z2955 113),(R Z7164 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3881⟩,⟨⟨Z940,Z5727,Z940,Z940⟩,⟨Z2230,Z6548,Z2230,Z2230⟩,⟨Z3188,(R (R Z7290 u82 82) u118 118),Z3188,Z3188⟩,Z4378⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4871 u38 38),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u124 Z1433 124),(R Z6038 u70 70),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u49 Z2510 49),(R Z6703 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3465,(R (R (R Z7671 u28 28) u104 104) u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u42 (R u12 Z463 12) 42),(R Z5237 u84 84),(R u42 (R u12 Z463 12) 42),(R u42 (R u12 Z463 12) 42)⟩,⟨Z1796,(R Z6194 u82 82),Z1796,Z1796⟩,⟨(R u49 Z2705 49),Z7058,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3710⟩,⟨⟨(R u79 Z743 79),(R Z5558 u38 38),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2036,(R Z6402 u28 28),Z2036,Z2036⟩,⟨(R Z3016 u106 106),(R (R (R Z7190 u28 28) u82 82) u85 85),(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z4036⟩,⟨⟨(R Z1154 u24 24),(R Z5757 u38 38),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2319,Z6579,Z2319,Z2319⟩,⟨(R u63 Z3241 63),Z7356,(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4460⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5065 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u94 (R u86 Z1537 86) 94),(R (R Z6082 u44 44) u70 70),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u113 Z2536 113),(R (R (R Z6905 u28 28) u70 70) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3543,(R Z7743 u44 44),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z550 79),(R Z5273 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1846,(R Z6219 u82 82),Z1846,Z1846⟩,⟨(R u63 Z2826 63),(R Z7105 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3759⟩,⟨⟨(R u15 Z760 15),(R Z5599 u38 38),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u42 Z2086 42),(R Z6455 u28 28),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u124 Z3107 124),(R (R (R Z7231 u28 28) u82 82) u104 104),(R u124 Z3107 124),(R u124 Z3107 124)⟩,Z4180⟩,⟨⟨Z1236,(R Z5790 u38 38),Z1236,Z1236⟩,⟨(R u42 Z2349 42),Z6616,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3263 127),(R (R (R Z7429 u28 28) u44 44) u85 85),(R u127 Z3263 127),(R u127 Z3263 127)⟩,Z4574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4694,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u94 Z1315 94),Z5829,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R Z2395 u106 106),(R Z6655 u44 44),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3321,(R Z7592 u44 44),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z340 79),Z5151,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1629 u28 28) u30 30),Z6132,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u49 Z2597 49),(R (R Z6981 u28 28) u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3633,(R (R Z7777 u44 44) u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z658 79),Z5454,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1906,Z6272,Z1906,Z1906⟩,⟨(R u88 Z2903 88),Z7146,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3830⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5709,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u42 Z2155 42),(R (R Z6487 u28 28) u118 118),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u63 Z3140 63),(R (R Z7272 u82 82) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4318⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4822,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1370,Z5915,Z1370,Z1370⟩,⟨(R Z2475 u44 44),(R (R Z6682 u44 44) u118 118),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3432,(R Z7649 u28 28),Z3432,Z3432⟩⟩,⟨⟨(R u1 Z426 1),Z5183,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1757,Z6159,Z1757,Z1757⟩,⟨Z2657,(R Z7043 u82 82),Z2657,Z2657⟩,⟨Z3684,(R (R Z7832 u104 104) u118 118),Z3684,Z3684⟩⟩,⟨⟨(R u94 Z713 94),Z5538,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1977,(R Z6316 u85 85),Z1977,Z1977⟩,⟨Z2965,Z7169,Z2965,Z2965⟩,Z3980⟩,⟨⟨(R Z965 u84 84),Z5738,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2237,Z6556,Z2237,Z2237⟩,⟨(R u94 Z3210 94),(R Z7320 u28 28),(R u94 Z3210 94),(R u94 Z3210 94)⟩,Z4412⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4877,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1468 u30 30),(R (R Z6056 u28 28) u70 70),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2522 49),(R Z6712 u118 118),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3493,(R (R Z7676 u28 28) u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u42 Z478 42),(R (R Z5249 u38 38) u84 84),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1809,(R Z6199 u82 82),Z1809,Z1809⟩,⟨(R u49 Z2719 49),Z7064,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3719⟩,⟨⟨(R u79 Z747 79),Z5563,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2040,Z6412,Z2040,Z2040⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R (R Z7197 u44 44) u82 82) u85 85),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,Z4130⟩,⟨⟨(R Z1181 u85 85),Z5763,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2330,Z6587,Z2330,Z2330⟩,⟨(R u127 Z3250 127),(R Z7377 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4517 u38 38)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z5093 u38 38),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z6090 u70 70),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨Z2541,(R (R (R Z6915 u70 70) u82 82) u118 118),Z2541,Z2541⟩,⟨Z3566,(R (R Z7752 u104 104) u118 118),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5280 u38 38) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u68 Z1854 68),(R (R Z6227 u82 82) u118 118),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u127 Z2841 127),(R (R Z7111 u28 28) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3763⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R Z5608 u38 38),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z2121,(R Z6460 u28 28),Z2121,Z2121⟩,⟨(R u124 Z3111 124),(R (R (R Z7236 u28 28) u82 82) u118 118),(R u124 Z3111 124),(R u124 Z3111 124)⟩,(R Z4204 u84 84)⟩,⟨⟨Z1261,(R Z5795 u38 38),Z1261,Z1261⟩,⟨(R u42 Z2355 42),Z6627,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3268 63),(R (R Z7448 u44 44) u85 85),(R u63 Z3268 63),(R u63 Z3268 63)⟩,(R Z4592 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4712,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u94 Z1321 94),Z5836,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R Z2399 u106 106),Z6663,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3327,(R (R Z7613 u44 44) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z346 79),(R Z5157 u38 38),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6140,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),(R Z6998 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3642,(R Z7800 u104 104),Z3642,Z3642⟩⟩,⟨⟨Z671,(R Z5464 u38 38),Z671,Z671⟩,⟨Z1917,Z6283,Z1917,Z1917⟩,⟨(R u49 Z2921 49),(R Z7155 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3854⟩,⟨⟨(R Z885 u22 22),Z5716,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z2211 u44 44),(R Z6492 u28 28),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3154 127),(R (R (R Z7276 u82 82) u104 104) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4346⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4859 u38 38),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1388,Z5943,Z1388,Z1388⟩,⟨(R Z2479 u44 44),(R Z6687 u44 44),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3437,(R (R Z7655 u28 28) u44 44),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z440 65),Z5191,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1763 u106 106),Z6167,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2671 u60 60),(R Z7047 u82 82),(R Z2671 u60 60),(R Z2671 u60 60)⟩,⟨Z3691,Z7839,Z3691,Z3691⟩⟩,⟨⟨(R u15 Z728 15),Z5545,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2015,(R (R Z6331 u44 44) u85 85),Z2015,Z2015⟩,⟨(R Z2987 u60 60),(R Z7175 u82 82),(R Z2987 u60 60),(R Z2987 u60 60)⟩,Z4000⟩,⟨⟨Z974,Z5743,Z974,Z974⟩,⟨Z2273,(R Z6563 u118 118),Z2273,Z2273⟩,⟨(R u94 Z3222 94),(R Z7333 u28 28),(R u94 Z3222 94),(R u94 Z3222 94)⟩,(R Z4434 u38 38)⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u76 76),Z4889,(R (R u68 Z189 68) u76 76),(R (R u68 Z189 68) u76 76)⟩,⟨(R u94 Z1480 94),(R Z6066 u70 70),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2527 113),(R (R Z6889 u28 28) u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3510,(R (R (R Z7680 u28 28) u44 44) u118 118),Z3510,Z3510⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5260 u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1815,(R (R Z6206 u82 82) u104 104),Z1815,Z1815⟩,⟨(R Z2774 u38 38),(R (R Z7075 u85 85) u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3735⟩,⟨⟨(R u79 Z751 79),Z5576,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2050,(R Z6431 u44 44),Z2050,Z2050⟩,⟨(R u127 Z3061 127),(R Z7218 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4152⟩,⟨⟨(R u88 Z1217 88),Z5775,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2340,(R Z6596 u118 118),Z2340,Z2340⟩,⟨(R u127 Z3254 127),Z7387,(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4530⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),Z5107,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z6099 u70 70),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u49 Z2545 49),(R Z6922 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3578,Z7756,Z3578,Z3578⟩⟩,⟨⟨(R (R (R u12 Z588 12) u28 28) u44 44),(R Z5288 u84 84),(R (R (R u12 Z588 12) u28 28) u44 44),(R (R (R u12 Z588 12) u28 28) u44 44)⟩,⟨(R u68 Z1864 68),(R Z6232 u82 82),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u127 Z2850 127),(R Z7115 u28 28),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3773⟩,⟨⟨(R u15 Z768 15),Z5614,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2131 u106 106),(R (R Z6467 u28 28) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 Z3115 124),(R (R Z7250 u82 82) u104 104),(R u124 Z3115 124),(R u124 Z3115 124)⟩,(R Z4224 u84 84)⟩,⟨⟨Z1274,(R Z5806 u38 38),Z1274,Z1274⟩,⟨Z2364,(R Z6632 u104 104),Z2364,Z2364⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R Z7470 u85 85) u104 104),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩,(R Z4608 u38 38)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24603 ok24603)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s27229 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13086851136) (lf 57349) (lf 57349)) (node (lf 31339772813353) (lf 1116994970222805044) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956933029675162) (lf 990896932522786854) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105535) (lf 990895278289027108) (lf 2105535) (lf 2105535))) (node (node (lf 13892968591) (lf 95661806960668) (lf 13892968591) (lf 13892968591)) (node (lf 680003) (lf 1080966172667019322) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 122609103208522) (lf 7315693605) (lf 7315693605)) (node (lf 3162411) (lf 8117414167024857743410) (lf 3162411) (lf 3162411))) (node (node (lf 6509830173) (lf 819747494782468136) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173196812426) (lf 9298239987019668127816) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584210991) (lf 97862440861704) (lf 7584210991) (lf 7584210991)) (node (lf 3293523) (lf 7453376426261984362564) (lf 3293523) (lf 3293523))) (node (node (lf 1540236) (lf 95661807009838) (lf 1540236) (lf 1540236)) (node (lf 132506252353743) (lf 108858027065352) (lf 132506252353743) (lf 132506252353743)) (node (lf 2039929) (lf 9002839847275296391180) (lf 2039929) (lf 2039929)) (lf 3539327))) (node (node (node (lf 4630585349) (lf 1117002671837872200) (lf 4630585349) (lf 4630585349)) (node (lf 136351858475176) (lf 119852807847988) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103322218715) (lf 936846585403932722) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658034785) (lf 111057922768932) (lf 8658034785) (lf 8658034785))) (node (node (lf 1761431) (lf 136347495333916) (lf 1761431) (lf 1761431)) (node (lf 98530627489893313900199942) (lf 1008916274136809536) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892519) (lf 115461539430482) (lf 1892519) (lf 1892519)) (node (lf 3211577) (lf 8117504239017405317170) (lf 3211577) (lf 3211577))) (node (node (lf 10773348927598900822020) (lf 8855256902879259574312) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 51132727140365) (lf 1135030259721961548) (lf 51132727140365) (lf 51132727140365)) (node (lf 13577380161132323242064) (lf 107758045659144) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3244381) (lf 945863681135755332) (lf 3244381) (lf 3244381))) (node (node (lf 925743) (lf 8855274920576303972398) (lf 925743) (lf 925743)) (node (lf 133605361377491) (lf 105012755988492) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615707) (lf 9002902897670079692812) (lf 8389615707) (lf 8389615707)) (lf 107213658423336))) (node (node (node (lf 9740205152082650513412) (lf 1080977173353726030) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7010609527555859234970) (lf 1117024657037197364) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106390194929471084095471648) (lf 990895278490615868) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3252619) (lf 7674728331454972461094) (lf 3252619) (lf 3252619))) (node (node (lf 10478020867438799962124) (lf 963880277192015900) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 44535120453701) (lf 1135020364117164096) (lf 44535120453701) (lf 44535120453701)) (node (lf 16711983273) (lf 134153237332076) (lf 16711983273) (lf 16711983273)) (node (lf 3195205) (lf 8117450199120411656248) (lf 3195205) (lf 3195205))) (node (node (lf 8486322021408760414342) (lf 900812289551695912) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912858267791) (lf 9298140915524447191126) (lf 114912858267791) (lf 114912858267791)) (node (lf 16309182643) (lf 115454627168264) (lf 16309182643) (lf 16309182643)) (node (lf 3244397) (lf 108858899628102) (lf 3244397) (lf 3244397))) (node (node (lf 64325255864371) (lf 9298059828740921819182) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106587159) (lf 105012756578316) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727329235005) (lf 1098955282677694476) (lf 68727329235005) (lf 68727329235005)) (lf 107214061273134))) (node (node (node (lf 7453250302387237781643) (lf 1135039060579942512) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16980091067) (lf 963870381587398710) (lf 16980091067) (lf 16980091067)) (node (lf 1925349) (lf 1098986069003329604) (lf 1925349) (lf 1925349)) (node (lf 3359007) (lf 7674755355251759988778) (lf 3359007) (lf 3359007))) (node (node (lf 1319063) (lf 1135026961187029020) (lf 1319063) (lf 1319063)) (node (lf 14027399365) (lf 981894675969966152) (lf 14027399365) (lf 14027399365)) (node (lf 7181262891) (lf 107756703219720) (lf 7181262891) (lf 7181262891)) (node (lf 3293515) (lf 9002947957855609290808) (lf 3293515) (lf 3293515))) (node (node (lf 10994736874783047434250) (lf 9150512894450206359592) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5436465225) (lf 105012755791880) (lf 5436465225) (lf 5436465225)) (node (lf 1135043461982863588) (lf 1098955282677268492) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3473785) (lf 114356457766992) (lf 3473785) (lf 3473785))) (node (node (lf 93696104730989123407757334) (lf 8855446057362144362542) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526963769417) (lf 14965997604) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153060609606779068) (lf 945853783786012708) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 107214598045750)))) (node (node (node (node (lf 90119) (lf 123158389325888) (lf 90119) (lf 90119)) (node (lf 66524279136297) (lf 113254932676660) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555817037) (lf 882810541734133802) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056383) (lf 936856480001851428) (lf 2056383) (lf 2056383))) (node (node (lf 663565) (lf 1080959575597105180) (lf 663565) (lf 663565)) (node (lf 1728707) (lf 8855337977568157040698) (lf 1728707) (lf 1728707)) (node (lf 2007269) (lf 111057922941002) (lf 2007269) (lf 2007269)) (node (lf 3359023) (lf 7748515314347014651954) (lf 3359023) (lf 3359023))) (node (node (lf 1843361) (lf 92364077432872) (lf 1843361) (lf 1843361)) (node (lf 59928820162635) (lf 1008919572671742028) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175194343) (lf 882806686598234120) (lf 16175194343) (lf 16175194343)) (node (lf 3473751) (lf 891820485607211076) (lf 3473751) (lf 3473751))) (node (node (lf 96218744414351) (lf 963865983540690990) (lf 96218744414351) (lf 96218744414351)) (node (lf 131956429430990) (lf 122609505796104) (lf 131956429430990) (lf 131956429430990)) (node (lf 13872528070710259515448) (lf 7305793435686459179020) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 107214597963804))) (node (node (node (lf 1105927) (lf 117660831105100) (lf 1105927) (lf 1105927)) (node (lf 67623924949035) (lf 1008919572671742004) (lf 67623924949035) (lf 67623924949035)) (node (lf 1826911) (lf 105015306715186) (lf 1826911) (lf 1826911)) (node (lf 8657838145) (lf 114356457701412) (lf 8657838145) (lf 8657838145))) (node (node (lf 1515671) (lf 900822184887795740) (lf 1515671) (lf 1515671)) (node (lf 118211393167559) (lf 113254932774976) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577781927) (lf 1099000918718709842) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 9003001997752602951730) (lf 3391803) (lf 3391803))) (node (node (lf 88859811084653856798556166) (lf 8264979106917989695528) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551661581) (lf 8043744299713359953998) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990771) (lf 936857579513495560) (lf 1990771) (lf 1990771)) (node (lf 3318163) (lf 1098986069003272260) (lf 3318163) (lf 3318163))) (node (node (lf 1369155863667130408) (lf 963865983540789294) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 1810643) (lf 860290892316508172) (lf 1810643) (lf 1810643)) (node (lf 16980599019) (lf 8117477196528920117260) (lf 16980599019) (lf 16980599019)) (lf 107213658619944))) (node (node (node (lf 2885804043) (lf 1080981569252753494) (lf 2885804043) (lf 2885804043)) (node (lf 9224227823600260169882) (lf 900819985864589366) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564942032) (lf 1004413780731969604) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211529) (lf 936839987864404006) (lf 3211529) (lf 3211529))) (node (node (lf 10478164998020038606860) (lf 117653516156956) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 44535120453641) (lf 1117010363385823296) (lf 44535120453641) (lf 44535120453641)) (node (lf 16174882985) (lf 882782497342062600) (lf 16174882985) (lf 16174882985)) (node (lf 3342661) (lf 7674737348549831868472) (lf 3342661) (lf 3342661))) (node (node (lf 22542605918217) (lf 9150485872852442087464) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405532717199) (lf 9298276023513268551766) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528306044981) (lf 120953527566344) (lf 66528306044981) (lf 66528306044981)) (node (lf 3408241) (lf 936859780415881290) (lf 3408241) (lf 3408241))) (node (node (lf 33538930286629) (lf 1116988373153185838) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038939215151126) (lf 105014500835364) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 114852675792889672121417788) (lf 891803990382395428) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1116999921649516590))) (node (node (node (lf 5167620109) (lf 837761893560287260) (lf 5167620109) (lf 5167620109)) (node (lf 516155) (lf 8265069186607118663734) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 1004417079401119814) (lf 1925351) (lf 1925351)) (node (lf 3522847) (lf 9002956957358282653738) (lf 3522847) (lf 3522847))) (node (node (lf 1269911) (lf 1117024657037197340) (lf 1269911) (lf 1269911)) (node (lf 99740291233317385855918146) (lf 8043708267617806041160) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846250155) (lf 7248052232) (lf 16846250155) (lf 16846250155)) (node (lf 3359055) (lf 9003002001051137835064) (lf 3359055) (lf 3359055))) (node (node (lf 15772016811) (lf 9298122875837170237480) (lf 15772016811) (lf 15772016811)) (node (lf 62127843418185) (lf 14965571592) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986798679) (lf 7305712370893166362636) (lf 7986798679) (lf 7986798679)) (node (lf 3219847) (lf 1098992666073202768) (lf 3219847) (lf 3219847))) (node (node (lf 135802102669491) (lf 9298239972726016966702) (lf 135802102669491) (lf 135802102669491)) (node (lf 1794139) (lf 134148203995172) (lf 1794139) (lf 1794139)) (node (lf 1056887) (lf 846777889042399268) (lf 1056887) (lf 1056887)) (lf 1008913531129298998)))) (node (node (node (node (lf 1138823) (lf 138551552344128) (lf 1138823) (lf 1138823)) (node (lf 66524816023593) (lf 131948912050228) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398229021) (lf 105014769680426) (lf 51133398229021) (lf 51133398229021)) (node (lf 1958079) (lf 1098986069003108388) (lf 1958079) (lf 1958079))) (node (node (lf 5570224147) (lf 102258474123292) (lf 5570224147) (lf 5570224147)) (node (lf 97926681079912863791333380) (lf 1135009369000869946) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927751) (lf 114355585351760) (lf 7449927751) (lf 7449927751)) (node (lf 3309875) (lf 7453376416366379712562) (lf 3309875) (lf 3309875))) (node (node (lf 417827) (lf 1008898681950601256) (lf 417827) (lf 417827)) (node (lf 42336231399437) (lf 1080981565829988428) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943791) (lf 101160975794184) (lf 16040943791) (lf 16040943791)) (node (lf 3277145) (lf 909834882774548548) (lf 3277145) (lf 3277145))) (node (node (lf 1071961176664260750) (lf 1135002771930906670) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12470512453668972421186) (lf 6376062984) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13872528070710125068344) (lf 882782498684698636) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 13086851100))) (node (node (node (lf 11208351879) (lf 123158389325900) (lf 11208351879) (lf 11208351879)) (node (lf 94905178124558541550600218) (lf 1008923970718318644) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 122607895248952) (lf 778319) (lf 778319)) (node (lf 17249018097) (lf 134148203937828) (lf 17249018097) (lf 17249018097))) (node (node (lf 1946378259) (lf 109955995140124) (lf 1946378259) (lf 1946378259)) (node (lf 118210990497927) (lf 131948912148544) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175128745) (lf 7248535640) (lf 16175128745) (lf 16175128745)) (node (lf 3350935) (lf 846777890921480248) (lf 3350935) (lf 3350935))) (node (node (lf 127005338443943) (lf 92364077531176) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535523139655) (lf 8855419053356566134862) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577896691) (lf 936859778536783880) (lf 16577896691) (lf 16577896691)) (node (lf 3473761) (lf 909835983628353606) (lf 3473761) (lf 3473761))) (node (node (lf 92487031319405306755432466) (lf 1116988373153087534) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443482309) (lf 909832137485139980) (lf 16443482309) (lf 16443482309)) (node (lf 16846315707) (lf 936825694213242892) (lf 16846315707) (lf 16846315707)) (lf 1080971124227833896))) (node (node (node (lf 10403029131) (lf 1008926174237950042) (lf 10403029131) (lf 10403029131)) (node (lf 68723839311931) (lf 981884780365217846) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564843680) (lf 1004418178778546244) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3375377) (lf 1098969576328855590) (lf 3375377) (lf 3375377))) (node (node (lf 778273) (lf 136347495530524) (lf 778273) (lf 778273)) (node (lf 48933166948361) (lf 1135026961187029056) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080990369708572840) (lf 945832893064773640) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3260743) (lf 7748542339243313807416) (lf 3260743) (lf 3260743))) (node (node (lf 3825541157) (lf 1008898681950797864) (lf 3825541157) (lf 3825541157)) (node (lf 8781650092566125265038) (lf 9298276025712291807322) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13724936101522781798452) (lf 846753699786424332) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3277173) (lf 111057922883658) (lf 3277173) (lf 3277173))) (node (node (lf 11363464596172608782372) (lf 8855364992568851546158) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1108007568553951430) (lf 107764957872164) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105067049149) (lf 936842186350477348) (lf 139105067049149) (lf 139105067049149)) (lf 113262784528436))) (node (node (node (lf 647183) (lf 963862685005709340) (lf 647183) (lf 647183)) (node (lf 1564855) (lf 9150548930943806783542) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 990900776048754758) (lf 1990891) (lf 1990891)) (node (lf 3260709) (lf 7305739413381651562546) (lf 3260709) (lf 3260709))) (node (node (lf 1237135) (lf 783718698434543656) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385788735498) (lf 8855401035659521736776) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930637) (lf 936839987327189000) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490127) (lf 891816086218522684) (lf 3490127) (lf 3490127))) (node (node (lf 102816082649227) (lf 9298140890235679752232) (lf 102816082649227) (lf 102816082649227)) (node (lf 7583965261) (lf 105015306240008) (lf 7583965261) (lf 7583965261)) (node (lf 16712130775) (lf 7231952416195958210572) (lf 16712130775) (lf 16712130775)) (lf 3441021)) (node (node (lf 135801968418983) (lf 1008906378532012084) (lf 135801968418983) (lf 135801968418983)) (node (lf 104575551798932480008470554) (lf 860288695038050342) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1007727) (lf 936849882931986468) (lf 1007727) (lf 1007727)) (lf 107214866481210)))) (node (node (node (node (lf 1597579) (lf 981894683016511560) (lf 1597579) (lf 1597579)) (node (lf 12416639145) (lf 1008916274136809524) (lf 12416639145) (lf 12416639145)) (node (lf 68725987057693) (lf 882810542271004722) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067569) (lf 1098987168514752548) (lf 8658067569) (lf 8658067569))) (node (node (lf 3691175943) (lf 117653515960348) (lf 3691175943) (lf 3691175943)) (node (lf 125357748953282) (lf 109956263641152) (lf 125357748953282) (lf 125357748953282)) (node (lf 6912794663) (lf 1004423677142073424) (lf 6912794663) (lf 6912794663)) (node (lf 3424567) (lf 9002902918560800620594) (lf 3424567) (lf 3424567))) (node (node (lf 10773132748219717271556) (lf 819747495453573160) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 51132727140421) (lf 1117012562409111628) (lf 51132727140421) (lf 51132727140421)) (node (lf 8855513644349823500462) (lf 103359999082504) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3473755) (lf 936856480538820676) (lf 3473755) (lf 3473755))) (node (node (lf 385065) (lf 8855256906177794457646) (lf 385065) (lf 385065)) (node (lf 102158438020456222074355730) (lf 7248535560) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712114361) (lf 7453376395475658784780) (lf 16712114361) (lf 16712114361)) (lf 123158389325852))) (node (node (node (lf 13356032135) (lf 963883583041880142) (lf 13356032135) (lf 13356032135)) (node (lf 103916399583387) (lf 1117012562409111604) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827023) (lf 936852082962071612) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 9002812839971183280166) (lf 3162371) (lf 3162371))) (node (node (lf 12550627467) (lf 123151745286172) (lf 12550627467) (lf 12550627467)) (node (lf 8486430125394151096454) (lf 981897974504865856) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712081637) (lf 134155384815704) (lf 16712081637) (lf 16712081637)) (node (lf 3506497) (lf 7453367412465659838520) (lf 3506497) (lf 3506497))) (node (node (lf 127005875364007) (lf 1008898681950699560) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912858300615) (lf 9150666037728258162766) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880275) (lf 114355115524104) (lf 16577880275) (lf 16577880275)) (node (lf 3162467) (lf 8117504250012521594950) (lf 3162467) (lf 3162467))) (node (node (lf 133053122240674) (lf 8043681231726390607918) (lf 133053122240674) (lf 133053122240674)) (node (lf 134155184259268) (lf 76972190007308) (lf 134155184259268) (lf 134155184259268)) (node (lf 9298289549712696230074) (lf 945832894810177548) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 107214061076526))) (node (node (node (lf 13624270987) (lf 1080987068958376032) (lf 13624270987) (lf 13624270987)) (node (lf 35738221977629) (lf 1135007169977516086) (lf 35738221977629) (lf 35738221977629)) (node (lf 876647) (lf 1004423676336767044) (lf 876647) (lf 876647)) (node (lf 3440925) (lf 828755795830571050) (lf 3440925) (lf 3440925))) (node (node (lf 188431) (lf 981902372551442460) (lf 188431) (lf 188431)) (node (lf 12101460473106039078920) (lf 1135039055815114816) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1925227) (lf 1098955282677071880) (lf 1925227) (lf 1925227)) (node (lf 3457353) (lf 7748569360841078079544) (lf 3457353) (lf 3457353))) (node (node (lf 12416524455) (lf 7896134297435675148328) (lf 12416524455) (lf 12416524455)) (node (lf 62127843434573) (lf 14965792804) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104933028069) (lf 936825693676011532) (lf 139104933028069) (lf 139104933028069)) (node (lf 3375481) (lf 945870276863344720) (lf 3375481) (lf 3375481))) (node (node (lf 31339772796951) (lf 8855401021365870575662) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798001593970114710) (lf 114355585286180) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664395965) (lf 846774590507466788) (lf 139104664395965) (lf 139104664395965)) (lf 131954482479156))) (node (node (node (lf 11745222795) (lf 1116985074618007580) (lf 11745222795) (lf 11745222795)) (node (lf 1597507) (lf 900822184887844922) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 936859779543466058) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211559) (lf 8117396152626348228658) (lf 3211559) (lf 3211559))) (node (node (lf 1826959) (lf 8264925063722461151272) (lf 1826959) (lf 1826959)) (node (lf 129207314768011) (lf 9150566955237920948296) (lf 129207314768011) (lf 129207314768011)) (node (lf 13429788191944845590604) (lf 828760191729549320) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3162451) (lf 936852083834486844) (lf 3162451) (lf 3162451))) (node (node (lf 1540266) (lf 9150666016837537234984) (lf 1540266) (lf 1540266)) (node (lf 7584096337) (lf 107764957872136) (lf 7584096337) (lf 7584096337)) (node (lf 16577781975) (lf 7748461250260765179916) (lf 16577781975) (lf 16577781975)) (lf 3383707)) (node (node (lf 9076653869361651826838) (lf 102258876825652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733373595) (lf 1004410480183771174) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105595) (lf 101162317971492) (lf 2105595) (lf 2105595)) (lf 1116999922454822970))))) (node (node (node (node (node (lf 90117) (lf 113262784528448) (lf 90117) (lf 90117)) (node (lf 66524279136309) (lf 1135009369000722484) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029609626) (lf 105014501408806) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056439) (lf 1098981670956531748) (lf 2056439) (lf 2056439))) (node (node (lf 122893) (lf 900815587817930780) (lf 122893) (lf 122893)) (node (lf 1614019) (lf 1116994970222854202) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 990902981514461258) (lf 7852564549) (lf 7852564549)) (node (lf 3195179) (lf 9002857882564526833714) (lf 3195179) (lf 3195179))) (node (node (lf 532513) (lf 837761893560385576) (lf 532513) (lf 532513)) (node (lf 8634058124478159274122) (lf 9298276015816687157320) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927759) (lf 97863783038984) (lf 7449927759) (lf 7449927759)) (node (lf 3342675) (lf 7674737355146901635140) (lf 3342675) (lf 3342675))) (node (node (lf 1433647) (lf 900815587817979950) (lf 1433647) (lf 1433647)) (node (lf 132506252353737) (lf 122608834625544) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926621122649) (lf 7674692288364302270476) (lf 70926621122649) (lf 70926621122649)) (lf 107213658325020))) (node (node (node (lf 2483134469) (lf 1135017070347386952) (lf 2483134469) (lf 2483134469)) (node (lf 1531963) (lf 123151745384500) (lf 1531963) (lf 1531963)) (node (lf 16980353243) (lf 1004418177570586674) (lf 16980353243) (lf 16980353243)) (node (lf 8658034753) (lf 945870276460675108) (lf 8658034753) (lf 8658034753))) (node (node (lf 12282159239) (lf 138546787024924) (lf 12282159239) (lf 12282159239)) (node (lf 98531217785703672605851654) (lf 1080973869248479296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911047) (lf 115455096979538) (lf 16040911047) (lf 16040911047)) (node (lf 3277113) (lf 9002947954557074407474) (lf 3277113) (lf 3277113))) (node (node (lf 1368103) (lf 9150404808059149271080) (lf 1368103) (lf 1368103)) (node (lf 59928820162573) (lf 1117024657037197388) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194321) (lf 990899676335603720) (lf 16175194321) (lf 16175194321)) (node (lf 3277149) (lf 9002956971651933814852) (lf 3277149) (lf 3277149))) (node (node (lf 532521) (lf 900815587818078254) (lf 532521) (lf 532521)) (node (lf 1089990970954113218) (lf 76972189581324) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8389615675) (lf 7674755338759085572108) (lf 8389615675) (lf 8389615675)) (lf 878301994170105896))) (node (node (node (lf 1138699) (lf 981902379597906006) (lf 1138699) (lf 1138699)) (node (lf 9224227824150620029098) (lf 1135039055815114804) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471083827036192) (lf 891820484734795844) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3285391) (lf 7674737338654227218470) (lf 3285391) (lf 3285391))) (node (node (lf 10478164982626875817996) (lf 1008916274136809500) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 48933166964805) (lf 981902372551442496) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369576617) (lf 76968229961736) (lf 15369576617) (lf 15369576617)) (node (lf 3227973) (lf 882806689282687032) (lf 3227973) (lf 3227973))) (node (node (lf 8486322024707295297670) (lf 7896107275837910876200) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405666967695) (lf 8855446079352376918102) (lf 131405666967695) (lf 131405666967695)) (node (lf 9224480056519836713138) (lf 120952453791752) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3260781) (lf 1098987168514900038) (lf 3260781) (lf 3260781))) (node (node (lf 33538661834789) (lf 927837185985052718) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426915254295) (lf 76973062479884) (lf 65426915254295) (lf 65426915254295)) (node (lf 68726792364093) (lf 990868891083964428) (lf 68726792364093) (lf 68726792364093)) (lf 963877534318641198))) (node (node (node (lf 1155085) (lf 1135043458626453624) (lf 1155085) (lf 1155085)) (node (lf 16912982202) (lf 1080963973643862070) (lf 16912982202) (lf 16912982202)) (node (lf 1990885) (lf 1099000917779185732) (lf 1990885) (lf 1990885)) (node (lf 3408159) (lf 936842186887659562) (lf 3408159) (lf 3408159))) (node (node (lf 1319055) (lf 1080987063388209180) (lf 1319055) (lf 1319055)) (node (lf 114362699792580) (lf 1008916274136842312) (lf 114362699792580) (lf 114362699792580)) (node (lf 16040943819) (lf 108856349065224) (lf 16040943819) (lf 16040943819)) (node (lf 3342667) (lf 101162318233656) (lf 3342667) (lf 3342667))) (node (node (lf 10994736881380117200906) (lf 8265105207707556298792) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62128917192783) (lf 76972189384712) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023543) (lf 6789203536828359393292) (lf 2023543) (lf 2023543)) (node (lf 3506553) (lf 1098992666073038928) (lf 3506553) (lf 3506553))) (node (node (lf 93696104730988573316399126) (lf 9150593962542034059310) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1549291054346977352) (lf 120959097602084) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1139548161054572732) (lf 97862440861732) (lf 1139548161054572732) (lf 1139548161054572732)) (lf 107214598144054)))) (node (node (node (node (lf 155655) (lf 131952334995520) (lf 155655) (lf 155655)) (node (lf 35737953542185) (lf 117653516058676) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725987057755) (lf 882798991828877354) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023663) (lf 945863679390810148) (lf 2023663) (lf 2023663))) (node (node (lf 663561) (lf 1116988373152940060) (lf 663561) (lf 663561)) (node (lf 1613893) (lf 1008908577555447866) (lf 1613893) (lf 1613893)) (node (lf 1876165) (lf 122609103372362) (lf 1876165) (lf 1876165)) (node (lf 3244337) (lf 882803389405626418) (lf 3244337) (lf 3244337))) (node (node (lf 303139) (lf 927833887449972776) (lf 303139) (lf 303139)) (node (lf 44535388921869) (lf 1080977167783411788) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194319) (lf 891813885987192840) (lf 16175194319) (lf 16175194319)) (node (lf 3490135) (lf 9002902928456405270596) (lf 3490135) (lf 3490135))) (node (node (lf 131403384971431) (lf 1008901980485484590) (lf 131403384971431) (lf 131403384971431)) (node (lf 1080987069898670280) (lf 115455096930312) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 113643749955258445950812216) (lf 7453367388276404027404) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 107214866432028))) (node (node (node (lf 2617319431) (lf 119857706909772) (lf 2617319431) (lf 2617319431)) (node (lf 67623924883483) (lf 1080977167783411764) (lf 67623924883483) (lf 67623924883483)) (node (lf 794719) (lf 1099000916571226162) (lf 794719) (lf 794719)) (node (lf 17249050873) (lf 1098992666072973348) (lf 17249050873) (lf 17249050873))) (node (node (lf 1515681) (lf 102259682131996) (lf 1515681) (lf 1515681)) (node (lf 127007486189767) (lf 117653516156992) (lf 127007486189767) (lf 127007486189767)) (node (lf 15503777959) (lf 120959097602136) (lf 15503777959) (lf 15503777959)) (node (lf 3440955) (lf 1098976173398786098) (lf 3440955) (lf 3440955))) (node (node (lf 88859811120682653817520134) (lf 8855274917277769089064) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59929625468941) (lf 8265105228598277226574) (lf 59929625468941) (lf 59929625468941)) (node (lf 7852679251) (lf 108857557303304) (lf 7852679251) (lf 7852679251)) (node (lf 3375457) (lf 990899677409542212) (lf 3375457) (lf 3375457))) (node (node (lf 1466419) (lf 981880382318706734) (lf 1466419) (lf 1466419)) (node (lf 16443400389) (lf 882810539720867852) (lf 16443400389) (lf 16443400389)) (node (lf 16980599003) (lf 909804097791148044) (lf 16980599003) (lf 16980599003)) (lf 963877533915988008))) (node (node (node (lf 2885902347) (lf 1080981571400237142) (lf 2885902347) (lf 2885902347)) (node (lf 1548349) (lf 100060658925622) (lf 1548349) (lf 1548349)) (node (lf 1013431976714698912) (lf 936856481008582724) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293449) (lf 8117504232420335550502) (lf 3293449) (lf 3293449))) (node (node (lf 10478164998020239958028) (lf 119852807847964) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 48933166964745) (lf 1135024762163740736) (lf 48933166964745) (lf 48933166964745)) (node (lf 16711753897) (lf 891789696731021320) (lf 16711753897) (lf 16711753897)) (node (lf 3162439) (lf 891813887195267128) (lf 3162439) (lf 3162439))) (node (node (lf 3825541159) (lf 927833887450169384) (lf 3825541159) (lf 3825541159)) (node (lf 8781650092566125297862) (lf 8855446081551400173658) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13724936103172250681444) (lf 134148204101640) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3457393) (lf 9002947967751213940810) (lf 3457393) (lf 3457393))) (node (node (lf 64325524332597) (lf 1135002771931103278) (lf 64325524332597) (lf 64325524332597)) (node (lf 103367511432038939215052822) (lf 122606686879780) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792886373586534460) (lf 936839987327189028) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 107214597963828))) (node (node (node (lf 9887797112474035109892) (lf 92363272028188) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 516151) (lf 8043744286519220420662) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 945864779774967878) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 1098971775352111146) (lf 3178789) (lf 3178789))) (node (node (lf 1269903) (lf 1135039055815114780) (lf 1269903) (lf 1269903)) (node (lf 99739700883462732043010058) (lf 8265069196502723313736) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15772246187) (lf 134148203511816) (lf 15772246187) (lf 15772246187)) (node (lf 3408207) (lf 1098979471933669432) (lf 3408207) (lf 3408207))) (node (node (lf 12550758539) (lf 8265123222106065813544) (lf 12550758539) (lf 12550758539)) (node (lf 5436448841) (lf 105014500835336) (lf 5436448841) (lf 5436448841)) (node (lf 7986667575) (lf 801717705391882252) (lf 7986667575) (lf 7986667575)) (node (lf 3375485) (lf 120953527566424) (lf 3375485) (lf 3375485))) (node (node (lf 101717107859607) (lf 9298276001523035996206) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278219) (lf 134155384815652) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056879) (lf 882806686598234148) (lf 1056879) (lf 1056879)) (lf 1080971125167358006)))) (node (node (node (node (lf 1335431) (lf 109964249628744) (lf 1335431) (lf 1335431)) (node (lf 94300641436780481776877608) (lf 136347495432244) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 68725718605853) (lf 122606955724842) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445859000902036996286) (lf 909835981346619428) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5570256915) (lf 4295393308) (lf 5570256915) (lf 5570256915)) (node (lf 11953940559313576148996) (lf 8265069188806141919290) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449927719) (lf 122609505861712) (lf 7449927719) (lf 7449927719)) (node (lf 3424565) (lf 7674737345251296985138) (lf 3424565) (lf 3424565))) (node (node (lf 1368227) (lf 1080956277062271016) (lf 1368227) (lf 1368227)) (node (lf 59929625469003) (lf 1117010363385823308) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040911055) (lf 101162317971464) (lf 16040911055) (lf 16040911055)) (node (lf 3359067) (lf 8117477227315245695044) (lf 3359067) (lf 3359067))) (node (node (lf 1071961176664227982) (lf 819750793988456494) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12470404365078690807826) (lf 14965997576) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130805) (lf 8117450174931155845132) (lf 16712130805) (lf 16712130805)) (lf 113262784528412))) (node (node (node (lf 13355835527) (lf 131954482479180) (lf 13355835527) (lf 13355835527)) (node (lf 103916399648939) (lf 1080981565829988404) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843423) (lf 882808887433527356) (lf 1843423) (lf 1843423)) (node (lf 17249018081) (lf 1098999263142838308) (lf 17249018081) (lf 17249018081))) (node (node (lf 3959660571) (lf 5100797980) (lf 3959660571) (lf 3959660571)) (node (lf 127008023109831) (lf 136347495530560) (lf 127008023109831) (lf 127008023109831)) (node (lf 16711999689) (lf 14966161496) (lf 16711999689) (lf 16711999689)) (node (lf 3375425) (lf 846777892263657528) (lf 3375425) (lf 3375425))) (node (node (lf 100616656707719) (lf 927833887450071080) (lf 100616656707719) (lf 100616656707719)) (node (lf 100949364644900102929465414) (lf 8855446074954330406990) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846332147) (lf 111056580591624) (lf 16846332147) (lf 16846332147)) (node (lf 3490145) (lf 9002920943954426413126) (lf 3490145) (lf 3490145))) (node (node (lf 133603213631667) (lf 1135002771931004974) (lf 133603213631667) (lf 133603213631667)) (node (lf 1810629) (lf 936825694683004940) (lf 1810629) (lf 1810629)) (node (lf 16846250203) (lf 8117504218126684389388) (lf 16846250203) (lf 16846250203)) (lf 1116985077504344104))) (node (node (node (lf 11476770955) (lf 1008926176385433690) (lf 11476770955) (lf 11476770955)) (node (lf 33539064504349) (lf 1008906378532094006) (lf 33539064504349) (lf 33539064504349)) (node (lf 843877) (lf 107758515585092) (lf 843877) (lf 843877)) (node (lf 3457297) (lf 9002812842170206535722) (lf 3457297) (lf 3457297))) (node (node (lf 221207) (lf 138546787221532) (lf 221207) (lf 221207)) (node (lf 48933703852041) (lf 1080987063388209216) (lf 48933703852041) (lf 48933703852041)) (node (lf 1117019166727536808) (lf 76971719622664) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3293511) (lf 909828285704781880) (lf 3293511) (lf 3293511))) (node (node (lf 2751766537) (lf 1080956277062467624) (lf 2751766537) (lf 2751766537)) (node (lf 8781650092016033906830) (lf 9150666047623862812768) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028083) (lf 882782497342259212) (lf 139104933028083) (lf 139104933028083)) (node (lf 3309941) (lf 1098989367538155594) (lf 3309941) (lf 3309941))) (node (node (lf 11363716799950966136882) (lf 9150512897748741242926) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 999917328870719638) (lf 107758515421220) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141304224719069) (lf 945849385739436068) (lf 141304224719069) (lf 141304224719069)) (lf 117660831105076))) (node (node (node (lf 5301723147) (lf 981877083783626780) (lf 5301723147) (lf 5301723147)) (node (lf 1564847) (lf 9150593966940080570422) (lf 1564847) (lf 1564847)) (node (lf 1925315) (lf 1004423676470984774) (lf 1925315) (lf 1925315)) (node (lf 3309861) (lf 7674674294856513683506) (lf 3309861) (lf 3309861))) (node (node (lf 1564823) (lf 7379481348182792060968) (lf 1564823) (lf 1564823)) (node (lf 129207314800843) (lf 9298122893429356281928) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314408036) (lf 91265370996744) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3539279) (lf 9002920938456868274236) (lf 3539279) (lf 3539279))) (node (node (lf 129204361715851) (lf 8855446054063609479208) (lf 129204361715851) (lf 129204361715851)) (node (lf 62128917192777) (lf 97862910623752) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130743) (lf 7305739392490930634764) (lf 16712130743) (lf 16712130743)) (lf 3506557)) (node (node (lf 7010591510958326464662) (lf 1080963973643681844) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961242) (lf 860290894061338662) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007711) (lf 945857082320945188) (lf 1007711) (lf 1007711)) (lf 963877535123947578)))) (node (node (node (node (lf 106663500660870) (lf 1008916278633300040) (lf 106663500660870) (lf 106663500660870)) (node (lf 136901614297257) (lf 1080973869248479284) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725718491165) (lf 882803389875388466) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067553) (lf 936859778536783908) (lf 8658067553) (lf 8658067553))) (node (node (lf 5838921751) (lf 119852807651356) (lf 5838921751) (lf 5838921751)) (node (lf 1630279) (lf 927851479636181056) (lf 1630279) (lf 1630279)) (node (lf 1958119) (lf 114356457824336) (lf 1958119) (lf 1958119)) (node (lf 3506487) (lf 9002920932959310135346) (lf 3506487) (lf 3506487))) (node (node (lf 10773348927599102173218) (lf 7379517376979811090472) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 59928820162629) (lf 1135026961187029068) (lf 59928820162629) (lf 59928820162629)) (node (lf 1974385) (lf 891820483057057800) (lf 1974385) (lf 1974385)) (node (lf 3490139) (lf 8117504248913009967172) (lf 3490139) (lf 3490139))) (node (node (lf 7583686697) (lf 9150404811357684154414) (lf 7583686697) (lf 7583686697)) (node (lf 14698602707) (lf 134153237331976) (lf 14698602707) (lf 14698602707)) (node (lf 17249018041) (lf 7748524300655548481548) (lf 17249018041) (lf 17249018041)) (lf 131954482479132))) (node (node (node (lf 891803995751956615) (lf 981897979403911246) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 138001394393259) (lf 1080987063388209204) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843297) (lf 1004418178241675324) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 7231952430489609371686) (lf 3187075) (lf 3187075))) (node (node (lf 14698111115) (lf 131948912050204) (lf 14698111115) (lf 14698111115)) (node (lf 8486466154191170060422) (lf 1008919572671742016) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175112393) (lf 120959097733212) (lf 16175112393) (lf 16175112393)) (node (lf 3522881) (lf 7674728341350577111096) (lf 3522881) (lf 3522881))) (node (node (lf 6715398561535624495238) (lf 1080956277062369320) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131405666967755) (lf 8265123247394833252438) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577880243) (lf 990906273405468680) (lf 16577880243) (lf 16577880243)) (node (lf 3342691) (lf 936857581392625734) (lf 3342691) (lf 3342691))) (node (node (lf 133053390676130) (lf 8265042160611307880494) (lf 133053390676130) (lf 133053390676130)) (node (lf 1761367) (lf 122604942458892) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 9002956940865608237068) (lf 2072701) (lf 2072701)) (lf 95662008434734))) (node (node (node (lf 11476885643) (lf 1117015865977405536) (lf 11476885643) (lf 11476885643)) (node (lf 68723839311925) (lf 900819986133090358) (lf 68723839311925) (lf 68723839311925)) (node (lf 942183) (lf 107764958199876) (lf 942183) (lf 942183)) (node (lf 3473693) (lf 7674728333653995716650) (lf 3473693) (lf 3473693))) (node (node (lf 778263) (lf 1008923970718318620) (lf 778263) (lf 778263)) (node (lf 114912455614661) (lf 1135043453861691456) (lf 114912455614661) (lf 114912455614661)) (node (lf 8255283307) (lf 91262015537160) (lf 8255283307) (lf 8255283307)) (node (lf 3162443) (lf 936849883469054008) (lf 3162443) (lf 3162443))) (node (node (lf 12349415590) (lf 8043708250025619996712) (lf 12349415590) (lf 12349415590)) (node (lf 5436465229) (lf 122607492390962) (lf 5436465229) (lf 5436465229)) (node (lf 16980582645) (lf 945832893064970252) (lf 16980582645) (lf 16980582645)) (node (lf 3408249) (lf 8117513262709334491216) (lf 3408249) (lf 3408249))) (node (node (lf 30239992635415) (lf 9150548926545760272430) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348809) (lf 115455096930340) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153060609606975708) (lf 882803388063301668) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 136350381572148))) (node (node (node (lf 13892706443) (lf 1134999473395925020) (lf 13892706443) (lf 13892706443)) (node (lf 565315) (lf 102259682181178) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 1004417079669555274) (lf 1876069) (lf 1876069)) (node (lf 3227943) (lf 828760195219259442) (lf 3227943) (lf 3227943))) (node (node (lf 8191210140627507527822) (lf 8855220874082240544808) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053962173398212802) (lf 8855446071655795523656) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13429788193594314358860) (lf 882803388063301640) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3195219) (lf 9002947960054632546364) (lf 3195219) (lf 3195219))) (node (node (lf 1392780) (lf 9298239969427482083368) (lf 1392780) (lf 1392780)) (node (lf 101553901350691461298487368) (lf 107758515421192) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16577781943) (lf 828739303156154380) (lf 16577781943) (lf 16577781943)) (lf 3408255)) (node (node (lf 9076653868811560468630) (lf 900822184887795764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855819) (lf 1004411579695415334) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105591) (lf 1098979471933243428) (lf 2105591) (lf 2105591)) (lf 1135014320964337722))))) (node (node (node (node (node (lf 155653) (lf 117660831105088) (lf 155653) (lf 155653)) (node (lf 35737953558569) (lf 109955995140148) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956382669815962) (lf 1098983323579875366) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056431) (lf 891820483057057828) (lf 2056431) (lf 2056431))) (node (node (lf 106505) (lf 95662612267036) (lf 106505) (lf 106505)) (node (lf 1630403) (lf 1135009369000771642) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 1004423676739420234) (lf 7852564517) (lf 7852564517)) (node (lf 3309867) (lf 7305793456577180106802) (lf 3309867) (lf 3309867))) (node (node (lf 794657) (lf 92363272126504) (lf 794657) (lf 794657)) (node (lf 44535388921925) (lf 963883575726948428) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449731119) (lf 1098976173398310920) (lf 7449731119) (lf 7449731119)) (node (lf 3359063) (lf 891820484265033796) (lf 3359063) (lf 3359063))) (node (node (lf 3154468903) (lf 95662612316206) (lf 3154468903) (lf 3154468903)) (node (lf 123159329751240) (lf 111057050353672) (lf 123159329751240) (lf 123159329751240)) (node (lf 66528305946681) (lf 846753701665669132) (lf 66528305946681) (lf 66528305946681)) (lf 107214061027356))) (node (node (node (lf 4630618117) (lf 113262784528460) (lf 4630618117) (lf 4630618117)) (node (lf 33539064487979) (lf 131948912148532) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980386013) (lf 105015306551346) (lf 16980386013) (lf 16980386013)) (node (lf 8657969249) (lf 114355115524132) (lf 8657969249) (lf 8657969249))) (node (node (lf 14429642887) (lf 100059853537308) (lf 14429642887) (lf 14429642887)) (node (lf 98531217821732469624815622) (lf 1117002666804314176) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 990907373118521426) (lf 16040911015) (lf 16040911015)) (node (lf 3309881) (lf 9002956961756329164850) (lf 3309881) (lf 3309881))) (node (node (lf 30239724216359) (lf 837761893963087912) (lf 30239724216359) (lf 30239724216359)) (node (lf 59929625468997) (lf 1135039055815114828) (lf 59929625468997) (lf 59929625468997)) (node (lf 17248952529) (lf 107759387836424) (lf 17248952529) (lf 17248952529)) (node (lf 3293533) (lf 990899676335767620) (lf 3293533) (lf 3293533))) (node (node (lf 925737) (lf 95662612414510) (lf 925737) (lf 925737)) (node (lf 14832787653) (lf 860280996711710732) (lf 14832787653) (lf 14832787653)) (node (lf 8255135803) (lf 7748542315054057996300) (lf 8255135803) (lf 8255135803)) (lf 107213658521640))) (node (node (node (lf 2885787659) (lf 1008923975214694486) (lf 2885787659) (lf 2885787659)) (node (lf 9224227824150620029082) (lf 1135043453861691444) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345474257) (lf 1004411581708681284) (lf 141302345474257) (lf 141302345474257)) (node (lf 3318163) (lf 891803991590617126) (lf 3318163) (lf 3318163))) (node (node (lf 10478164998020239958042) (lf 1080973869248479260) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 40136939708425) (lf 1008923970718318656) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712081609) (lf 801717702841434120) (lf 16712081609) (lf 16712081609)) (node (lf 3260741) (lf 9002893914660080746552) (lf 3260741) (lf 3260741))) (node (node (lf 1384489) (lf 8265042157312772997160) (lf 1384489) (lf 1384489)) (node (lf 131405532717255) (lf 9150593984532266614870) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007157) (lf 7248478216) (lf 2007157) (lf 2007157)) (node (lf 3342701) (lf 936859779073704010) (lf 3342701) (lf 3342701))) (node (node (lf 64325524299827) (lf 1008901980485681198) (lf 64325524299827) (lf 64325524299827)) (node (lf 65426781003799) (lf 122604942622732) (lf 65426781003799) (lf 65426781003799)) (node (lf 114852675792889672658419772) (lf 1098955282677858316) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 1008913530592428078))) (node (node (node (lf 1946263563) (lf 783718697226534940) (lf 1946263563) (lf 1946263563)) (node (lf 1564735) (lf 1116992771199696950) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 909835982755938374) (lf 1876163) (lf 1876163)) (node (lf 3440927) (lf 936842188229836842) (lf 3440927) (lf 3440927))) (node (node (lf 1564833) (lf 1117015860944044060) (lf 1564833) (lf 1564833)) (node (lf 1663051) (lf 1080973869248512072) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 114354578292744) (lf 16040943787) (lf 16040943787)) (node (lf 3391821) (lf 1098979471933505592) (lf 3391821) (lf 3391821))) (node (node (lf 12550791339) (lf 8855401018067335692328) (lf 12550791339) (lf 12550791339)) (node (lf 6510223439) (lf 12818087944) (lf 6510223439) (lf 6510223439)) (node (lf 8121147479) (lf 6936777489418304241676) (lf 8121147479) (lf 8121147479)) (node (lf 3539321) (lf 990906274479308880) (lf 3539321) (lf 3539321))) (node (node (lf 101717107957927) (lf 9298167915131978907694) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248956297302) (lf 122610311200804) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1153060609204125884) (lf 990889780730806308) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 963877534855512118)))) (node (node (node (node (lf 155659) (lf 131954482479168) (lf 155659) (lf 155659)) (node (lf 66524816023605) (lf 119852807749684) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332555816989) (lf 909832139498405930) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023615) (lf 107758045659172) (lf 2023615) (lf 2023615))) (node (node (lf 663585) (lf 1135002771930857500) (lf 663585) (lf 663585)) (node (lf 11953940561512800755778) (lf 1080966172667117626) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16443547845) (lf 945870277333106768) (lf 16443547845) (lf 16443547845)) (node (lf 3162419) (lf 882803390747803698) (lf 3162419) (lf 3162419))) (node (node (lf 319523) (lf 963862685005807656) (lf 319523) (lf 319523)) (node (lf 51132458688581) (lf 981902372551442508) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194287) (lf 909828284765110280) (lf 16175194287) (lf 16175194287)) (node (lf 3178841) (lf 7674755369545411149892) (lf 3178841) (lf 3178841))) (node (node (lf 855780147877691534) (lf 1080959575597154350) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 131956429430984) (lf 122609640030216) (lf 131956429430984) (lf 131956429430984)) (node (lf 13872496543863466033208) (lf 7674728317161321299980) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 13086752796))) (node (node (node (lf 4764803079) (lf 119859854393420) (lf 4764803079) (lf 4764803079)) (node (lf 94902964506261946789871642) (lf 1117005965339246644) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778331) (lf 882806688410271800) (lf 778331) (lf 778331)) (node (lf 17249050865) (lf 1098993765584617508) (lf 17249050865) (lf 17249050865))) (node (node (lf 12349341846) (lf 1080966172666970140) (lf 12349341846) (lf 12349341846)) (node (lf 113812943986823) (lf 119852807848000) (lf 113812943986823) (lf 113812943986823)) (node (lf 16712081639) (lf 120952655151192) (lf 16712081639) (lf 16712081639)) (node (lf 3506491) (lf 7231970454783723536440) (lf 3506491) (lf 3506491))) (node (node (lf 100617059377319) (lf 9150422822457658785832) (lf 100617059377319) (lf 100617059377319)) (node (lf 100344827939109294114947084) (lf 8855401038958056620110) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7852679219) (lf 108858899480584) (lf 7852679219) (lf 7852679219)) (node (lf 3408225) (lf 1098986069003436100) (lf 3408225) (lf 3408225))) (node (node (lf 32439284441139) (lf 1008901980485582894) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728709) (lf 882782499154460684) (lf 1728709) (lf 1728709)) (node (lf 16980598971) (lf 9002920912068589207564) (lf 16980598971) (lf 16980598971)) (lf 1008898686447255592))) (node (node (node (lf 5033517067) (lf 1117010368419266646) (lf 5033517067) (lf 5033517067)) (node (lf 35738222026805) (lf 927841584031465526) (lf 35738222026805) (lf 35738222026805)) (node (lf 1153045214564941984) (lf 1004417079266902084) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326217) (lf 936839989206581286) (lf 3326217) (lf 3326217))) (node (node (lf 270363) (lf 123151745384476) (lf 270363) (lf 270363)) (node (lf 48933703852101) (lf 1080983764853276736) (lf 48933703852101) (lf 48933703852101)) (node (lf 1117024664420122824) (lf 909804095508938760) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3211591) (lf 891813888537444408) (lf 3211591) (lf 3211591))) (node (node (lf 2751782921) (lf 963862685006004264) (lf 2751782921) (lf 2751782921)) (node (lf 8191291231262545068174) (lf 9150593986731289870426) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 112434676557187077582389300) (lf 801717702841630732) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3482023) (lf 945866979670638666) (lf 3482023) (lf 3482023))) (node (node (lf 64325255864357) (lf 8043708253324154880046) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164807) (lf 122607492284452) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067245789) (lf 91265370996772) (lf 139105067245789) (lf 139105067245789)) (lf 109964249595956))) (node (node (node (lf 1155210) (lf 900812289282998300) (lf 1155210) (lf 1155210)) (node (lf 516143) (lf 8265105215404137693238) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 108858027212870) (lf 1892547) (lf 1892547)) (node (lf 3195173) (lf 6936804531906789441586) (lf 3195173) (lf 3195173))) (node (node (lf 1564827) (lf 783718697629237288) (lf 1564827) (lf 1564827)) (node (lf 99740291179273090748661770) (lf 8043744296414825070664) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1126030764498567338) (lf 801731996492808200) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3440975) (lf 7674728343549600366652) (lf 3440975) (lf 3440975))) (node (node (lf 15772115115) (lf 8855419032465845207080) (lf 15772115115) (lf 15772115115)) (node (lf 62128917192781) (lf 122606686879752) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130803) (lf 801717706734059532) (lf 16712130803) (lf 16712130803)) (lf 3391869)) (node (node (lf 135802102669479) (lf 100059853537332) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626072694859) (lf 860285396503117862) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056863) (lf 891813885987192868) (lf 1056863) (lf 1056863)) (lf 1116999922186387510)))) (node (node (node (node (lf 1597575) (lf 927851487487967304) (lf 1597575) (lf 1597575)) (node (lf 11511308765289750364200) (lf 138546787123252) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 68725987057741) (lf 990896932791222314) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105473) (lf 936857579513495588) (lf 2105473) (lf 2105473))) (node (node (lf 5570453523) (lf 109955995041820) (lf 5570453523) (lf 5570453523)) (node (lf 11953940561512599404548) (lf 8265105217603160948794) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7986798663) (lf 990906280049344592) (lf 7986798663) (lf 7986798663)) (node (lf 3359031) (lf 7748524321546269409330) (lf 3359031) (lf 3359031))) (node (node (lf 1400995) (lf 1116985074618105896) (lf 1400995) (lf 1400995)) (node (lf 51132458688525) (lf 1008926169741606988) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911023) (lf 1098979471933243400) (lf 16040911023) (lf 16040911023)) (node (lf 3391835) (lf 909834884116725828) (lf 3391835) (lf 3391835))) (node (node (lf 8781505959233624260750) (lf 7379517380278345973806) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12470512451469747699730) (lf 120952655151112) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130745) (lf 882782500026875916) (lf 16712130745) (lf 16712130745)) (lf 117660831105052))) (node (node (node (lf 11208417415) (lf 136352529055820) (lf 11208417415) (lf 11208417415)) (node (lf 103916399648923) (lf 1008926169741606964) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827035) (lf 1004410481660166204) (lf 1827035) (lf 1827035)) (node (lf 17248952545) (lf 134148204101668) (lf 17248952545) (lf 17248952545))) (node (node (lf 6107144219) (lf 117653516058652) (lf 6107144219) (lf 6107144219)) (node (lf 8486466157489772093634) (lf 138546787221568) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16711999657) (lf 134153237332056) (lf 16711999657) (lf 16711999657)) (node (lf 3408193) (lf 9002857885863061717048) (lf 3408193) (lf 3408193))) (node (node (lf 127005875314855) (lf 963862685005905960) (lf 127005875314855) (lf 127005875314855)) (node (lf 100949364644900102929465358) (lf 9150593980134220103758) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662547) (lf 111057922768904) (lf 16443662547) (lf 16443662547)) (node (lf 3514795) (lf 7748569368537659473990) (lf 3514795) (lf 3514795))) (node (node (lf 102266796662946) (lf 900815588086579246) (lf 102266796662946) (lf 102266796662946)) (node (lf 2007261) (lf 1004417075508805644) (lf 2007261) (lf 2007261)) (node (lf 16846250171) (lf 936825695555420172) (lf 16846250171) (lf 16846250171)) (lf 1116999921246863400))) (node (node (node (lf 13624254603) (lf 1117012567442522202) (lf 13624254603) (lf 13624254603)) (node (lf 68723570860085) (lf 1080963973643763766) (lf 68723570860085) (lf 68723570860085)) (node (lf 876645) (lf 122608700555332) (lf 876645) (lf 876645)) (node (lf 3375389) (lf 7305739408983605051434) (lf 3375389) (lf 3375389))) (node (node (lf 221199) (lf 1008919572671741980) (lf 221199) (lf 221199)) (node (lf 12101460473106039095364) (lf 1117015860944044096) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1117024664419893416) (lf 990868890009567240) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3342663) (lf 8117477220718175928376) (lf 3342663) (lf 3342663))) (node (node (lf 31338833158153) (lf 1116985074618302504) (lf 31338833158153) (lf 31338833158153)) (node (lf 1712209) (lf 9298240000213807661152) (lf 1712209) (lf 1712209)) (node (lf 16712114419) (lf 891789696731217932) (lf 16712114419) (lf 16712114419)) (node (lf 3342709) (lf 990902975944425546) (lf 3342709) (lf 3342709))) (node (node (lf 1499191) (lf 9298086850338686091310) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951382) (lf 122608700391460) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224719037) (lf 93464394285092) (lf 141304224719037) (lf 141304224719037)) (lf 119859854393396))) (node (node (node (lf 5301723143) (lf 1008898681950502940) (lf 5301723143) (lf 5301723143)) (node (lf 8657575993) (lf 9150666024534118629430) (lf 8657575993) (lf 8657575993)) (node (lf 1990851) (lf 108858899685446) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 7748461271151486107698) (lf 3326245) (lf 3326245))) (node (node (lf 1826967) (lf 783718699239850024) (lf 1826967) (lf 1826967)) (node (lf 120410416439435) (lf 8265123239698251857992) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429734148749317144652) (lf 936842186350477320) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3178833) (lf 936852082492309564) (lf 3178833) (lf 3178833))) (node (node (lf 8633913991695749628042) (lf 9150593959243499175976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6510223433) (lf 122607492284424) (lf 6510223433) (lf 6510223433)) (node (lf 16577880279) (lf 7453313345080875483148) (lf 16577880279) (lf 16577880279)) (lf 3539325)) (node (node (lf 9076653869361651925158) (lf 1116992771199516724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357895706) (lf 1004406082137194534) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974959) (lf 101160975794212) (lf 974959) (lf 974959)) (lf 1008913531397734458)))) (node (node (node (node (lf 872488965) (lf 1008916280780783688) (lf 872488965) (lf 872488965)) (node (lf 16711622839) (lf 1135017065582231604) (lf 16711622839) (lf 16711622839)) (node (lf 12839492374438441861196) (lf 1004410480989077554) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 8658067521) (lf 945866977925742628) (lf 8658067521) (lf 8658067521))) (node (node (lf 1237127) (lf 123151745187868) (lf 1237127) (lf 1237127)) (node (lf 47834058006599) (lf 963880277192015936) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023655) (lf 122609506025552) (lf 2023655) (lf 2023655)) (node (lf 3522871) (lf 7748569357542543196210) (lf 3522871) (lf 3522871))) (node (node (lf 10773348921001831055364) (lf 819747496258879528) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535388872717) (lf 1080987063388209228) (lf 44535388872717) (lf 44535388872717)) (node (lf 8657969261) (lf 909834881834975240) (lf 8657969261) (lf 8657969261)) (node (lf 3539291) (lf 936856481880997956) (lf 3539291) (lf 3539291))) (node (node (lf 532527) (lf 9297978763947629002798) (lf 532527) (lf 532527)) (node (lf 16309215443) (lf 134148203995144) (lf 16309215443) (lf 16309215443)) (node (lf 1153058410315284664) (lf 891789697939456012) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 136352529055772))) (node (node (node (lf 4899020805) (lf 1008919577168183374) (lf 4899020805) (lf 4899020805)) (node (lf 102816351084699) (lf 1117015860944044084) (lf 102816351084699) (lf 102816351084699)) (node (lf 106389051217826615441096736) (lf 105015977639996) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3195139) (lf 7674674288259443916838) (lf 3195139) (lf 3195139))) (node (node (lf 14698373275) (lf 136347495432220) (lf 14698373275) (lf 14698373275)) (node (lf 8486466157489704943750) (lf 1080977167783411776) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175112361) (lf 120953527591004) (lf 16175112361) (lf 16175112361)) (node (lf 3547567) (lf 7748515317645549535288) (lf 3547567) (lf 3547567))) (node (node (lf 8486322024707362447522) (lf 1116985074618204200) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 114912858300559) (lf 8855419057754612645974) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846315731) (lf 114356457701384) (lf 16846315731) (lf 16846315731)) (node (lf 3178861) (lf 9002947965552190685254) (lf 3178861) (lf 3178861))) (node (node (lf 33538930286643) (lf 8855337970971087274030) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106587207) (lf 990896930777956364) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727329366109) (lf 990868890010189836) (lf 68727329366109) (lf 68727329366109)) (lf 107214061174830))) (node (node (node (lf 13624369291) (lf 1135030264486920288) (lf 13624369291) (lf 13624369291)) (node (lf 68723839311901) (lf 8855337975369133785142) (lf 68723839311901) (lf 68723839311901)) (node (lf 106994141370981130044981282) (lf 107759388057668) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490077) (lf 891806190613872682) (lf 3490077) (lf 3490077))) (node (node (lf 86441664369572614215221262) (lf 1008926169741606940) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13490512069) (lf 927851479636213832) (lf 13490512069) (lf 13490512069)) (node (lf 7315742795) (lf 97859890610184) (lf 7315742795) (lf 7315742795)) (node (lf 3244363) (lf 8117504242315940200504) (lf 3244363) (lf 3244363))) (node (node (lf 1400875) (lf 8265069178910537269288) (lf 1400875) (lf 1400875)) (node (lf 53331750412361) (lf 105015977697340) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712114405) (lf 76971719819276) (lf 16712114405) (lf 16712114405)) (node (lf 3424633) (lf 9002956978249003581520) (lf 3424633) (lf 3424633))) (node (node (lf 93696104730989123407855654) (lf 9298122879135705120814) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769431) (lf 122609640030244) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153060609606975676) (lf 891810587452260388) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 136352529055796))) (node (node (node (lf 11745222791) (lf 95661001654300) (lf 11745222791) (lf 11745222791)) (node (lf 581699) (lf 927843783054721082) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 111063492919370) (lf 7852630117) (lf 7852630117)) (node (lf 3309863) (lf 9002839868166017318962) (lf 3309863) (lf 3309863))) (node (node (lf 270365) (lf 9150368779262130241576) (lf 270365) (lf 270365)) (node (lf 981897982089117834) (lf 9298167929425630068808) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1957999) (lf 891810587452260360) (lf 1957999) (lf 1957999)) (node (lf 3227987) (lf 1098981670956761148) (lf 3227987) (lf 3227987))) (node (node (lf 12617859212) (lf 9298275998224501112872) (lf 12617859212) (lf 12617859212)) (node (lf 123709085573321) (lf 122608700391432) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577650871) (lf 8117396131735627300876) (lf 16577650871) (lf 16577650871)) (lf 3473791)) (node (node (lf 1515577) (lf 102259682132020) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 105014501244966) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105583) (lf 936852081955274788) (lf 2105583) (lf 2105583)) (lf 109964249595968))))) (node (node (node (node (node (lf 286725) (lf 119859854393408) (lf 286725) (lf 286725)) (node (lf 66524816023607) (lf 5100798004) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 1099000915765919782) (lf 1810525) (lf 1810525)) (node (lf 2056415) (lf 909834881834975268) (lf 2056415) (lf 2056415))) (node (node (lf 5435924489) (lf 1008901980485435420) (lf 5435924489) (lf 5435924489)) (node (lf 1663171) (lf 900822185156345914) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 111063493083210) (lf 6778560549) (lf 6778560549)) (node (lf 3326251) (lf 7674728338052042227762) (lf 3326251) (lf 3326251))) (node (node (lf 6510092321) (lf 900812289283096616) (lf 6510092321) (lf 6510092321)) (node (lf 51132727140427) (lf 981897974504865868) (lf 51132727140427) (lf 51132727140427)) (node (lf 16175194347) (lf 846777889042399240) (lf 16175194347) (lf 16175194347)) (node (lf 3424599) (lf 8117459212916736180292) (lf 3424599) (lf 3424599))) (node (node (lf 91277957943849737030778894) (lf 927837185984856110) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131955422773448) (lf 114355585286152) (lf 131955422773448) (lf 131955422773448)) (node (lf 13872528070710259515480) (lf 9002857861673805905932) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 13086654492))) (node (node (node (lf 4630814725) (lf 117658683621452) (lf 4630814725) (lf 4630814725)) (node (lf 33539064487963) (lf 136347495530548) (lf 33539064487963) (lf 33539064487963)) (node (lf 138553499295962) (lf 122607492595762) (lf 138553499295962) (lf 138553499295962)) (node (lf 8657969217) (lf 990906273405468708) (lf 8657969217) (lf 8657969217))) (node (node (lf 14429905047) (lf 102258876825628) (lf 14429905047) (lf 14429905047)) (node (lf 98531217821735768159698950) (lf 1135017065582231616) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781959) (lf 115455969452114) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 1098976173398622258) (lf 3359035) (lf 3359035))) (node (node (lf 88858040197222780681601030) (lf 837761894768394280) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132458639373) (lf 1135043453861691468) (lf 51132458639373) (lf 51132458639373)) (node (lf 140753663541456) (lf 1098986069003108360) (lf 140753663541456) (lf 140753663541456)) (node (lf 3342685) (lf 107759388000324) (lf 3342685) (lf 3342685))) (node (node (lf 925761) (lf 927837185984954414) (lf 925761) (lf 925761)) (node (lf 16443482323) (lf 860285394758287372) (lf 16443482323) (lf 16443482323)) (node (lf 16980599027) (lf 909804096448970764) (lf 16980599027) (lf 16980599027)) (lf 900827139132686376))) (node (node (node (lf 5033271307) (lf 1008923977362178134) (lf 5033271307) (lf 5033271307)) (node (lf 9224227824150619963546) (lf 837769590544482358) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890896033) (lf 909834883244310596) (lf 123709890896033) (lf 123709890896033)) (node (lf 3350935) (lf 7748569350945473429542) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280076) (lf 1135017065582231580) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 48933703852103) (lf 1080981565829988416) (lf 48933703852103) (lf 48933703852103)) (node (lf 16712081577) (lf 828739301008310280) (lf 16712081577) (lf 16712081577)) (node (lf 3293509) (lf 7453376419664914595896) (lf 3293509) (lf 3293509))) (node (node (lf 2751782949) (lf 8855337967672552390696) (lf 2751782949) (lf 2751782949)) (node (lf 113813078204559) (lf 9298167937122211463254) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867061) (lf 134148203937800) (lf 68727597867061) (lf 68727597867061)) (node (lf 3285391) (lf 8117504252211544850506) (lf 3285391) (lf 3285391))) (node (node (lf 64324987412517) (lf 1080959575597350958) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215151174) (lf 1098983321835044876) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 114852675792889672658288700) (lf 828753594659684388) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 1080971124630487086))) (node (node (node (lf 1946263557) (lf 92362466721820) (lf 1946263557) (lf 1946263557)) (node (lf 532543) (lf 1135007169977614390) (lf 532543) (lf 532543)) (node (lf 1876131) (lf 936857580520210502) (lf 1876131) (lf 1876131)) (node (lf 3490079) (lf 9002947950159027896362) (lf 3490079) (lf 3490079))) (node (node (lf 1826977) (lf 1135030259721961500) (lf 1826977) (lf 1826977)) (node (lf 50033081294923) (lf 1117002666804346952) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250187) (lf 5905874952) (lf 16846250187) (lf 16846250187)) (node (lf 3457357) (lf 990893080339775544) (lf 3457357) (lf 3457357))) (node (node (lf 11745452171) (lf 9150548923247225389096) (lf 11745452171) (lf 11745452171)) (node (lf 7583965263) (lf 6375637000) (lf 7583965263) (lf 7583965263)) (node (lf 8121147447) (lf 7231925394598193938444) (lf 8121147447) (lf 8121147447)) (node (lf 3187075) (lf 9003002014245277368400) (lf 3187075) (lf 3187075))) (node (node (lf 101717107957911) (lf 9150666020136072118318) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549304248486510664) (lf 12818677796) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 1056891) (lf 1098976173398310948) (lf 1056891) (lf 1056891)) (lf 981891933365026870)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136352529055808) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 66524279119913) (lf 123151745286196) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718605901) (lf 936842187357421610) (lf 68725718605901) (lf 68725718605901)) (node (lf 1958111) (lf 107759387836452) (lf 1958111) (lf 1958111))) (node (node (lf 10035389081661311385608) (lf 100059182432284) (lf 10035389081661311385608) (lf 10035389081661311385608)) (node (lf 11953832472922519257092) (lf 1116994970222952506) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892455) (lf 114362027802704) (lf 1892455) (lf 1892455)) (node (lf 3195187) (lf 9002893911361545863218) (lf 3195187) (lf 3195187))) (node (node (lf 352291) (lf 981877083783725096) (lf 352291) (lf 352291)) (node (lf 59928551710789) (lf 1008923970718318668) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943823) (lf 936849882931986440) (lf 16040943823) (lf 16040943823)) (node (lf 3211609) (lf 7748542345840383574084) (lf 3211609) (lf 3211609))) (node (node (lf 1071961176664260774) (lf 1116988373152989230) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728595) (lf 5906096136) (lf 1728595) (lf 1728595)) (node (lf 13872528070710259286072) (lf 7748515293456293724172) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 109964249595932))) (node (node (node (lf 4765048839) (lf 123156241842252) (lf 4765048839) (lf 4765048839)) (node (lf 94905178124558541550665754) (lf 981902372551442484) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 105015709204536) (lf 778327) (lf 778327)) (node (lf 17249050849) (lf 7248478244) (lf 17249050849) (lf 17249050849))) (node (node (lf 1269787) (lf 1135009369000722460) (lf 1269787) (lf 1269787)) (node (lf 127008023060679) (lf 123151745384512) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175128777) (lf 12818677848) (lf 16175128777) (lf 16175128777)) (node (lf 3522875) (lf 7674692312553558081592) (lf 3522875) (lf 3522875))) (node (node (lf 96218610196615) (lf 900812289283194920) (lf 96218610196615) (lf 96218610196615)) (node (lf 1695823) (lf 8265123242996786741326) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 1098987168514752520) (lf 7718199347) (lf 7718199347)) (node (lf 3440993) (lf 909835982286176326) (lf 3440993) (lf 3440993))) (node (node (lf 92487031301390908245950482) (lf 1080959575597252654) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2007251) (lf 1004410478438940684) (lf 2007251) (lf 2007251)) (node (lf 16846315739) (lf 7748569336651822268428) (lf 16846315739) (lf 16846315739)) (lf 1008913530189774888))) (node (node (node (lf 9597722763) (lf 1135024766928781398) (lf 9597722763) (lf 9597722763)) (node (lf 35738222026781) (lf 963870381587300406) (lf 35738222026781) (lf 35738222026781)) (node (lf 9445746397716005126304) (lf 945863680263340100) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3293453) (lf 9002947947960004640806) (lf 3293453) (lf 3293453))) (node (node (lf 270359) (lf 131948912148508) (lf 270359) (lf 270359)) (node (lf 44535120437257) (lf 1117012562409111616) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117024664420122792) (lf 936825693675814920) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3227975) (lf 7674755362948341383224) (lf 3227975) (lf 3227975))) (node (node (lf 31338833174537) (lf 981877083783921704) (lf 31338833174537) (lf 31338833174537)) (node (lf 8781650092566125297806) (lf 9298167939321234718810) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13724918087124272316468) (lf 828739301008506892) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3178869) (lf 9002956974950468698186) (lf 3178869) (lf 3178869))) (node (node (lf 64325524299813) (lf 8265069182209072152622) (lf 64325524299813) (lf 64325524299813)) (node (lf 135804116066455) (lf 122608163455012) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067245757) (lf 891806189405683748) (lf 139105067245757) (lf 139105067245757)) (lf 13086851124))) (node (node (node (lf 385039) (lf 92364077334556) (lf 385039) (lf 385039)) (node (lf 1564859) (lf 8855401025763917086774) (lf 1564859) (lf 1564859)) (node (lf 1892515) (lf 122608834773062) (lf 1892515) (lf 1892515)) (node (lf 3227941) (lf 7231952437086679138354) (lf 3227941) (lf 3227941))) (node (node (lf 1826971) (lf 6862972514117985091624) (lf 1826971) (lf 1826971)) (node (lf 99740291233316286277107722) (lf 8265105225299742343240) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727060930667) (lf 828753594659684360) (lf 68727060930667) (lf 68727060930667)) (node (lf 3457359) (lf 9002893916859104002108) (lf 3457359) (lf 3457359))) (node (node (lf 15771984011) (lf 9150566937645734903848) (lf 15771984011) (lf 15771984011)) (node (lf 6510223437) (lf 93464864047112) (lf 6510223437) (lf 6510223437)) (node (lf 16712130791) (lf 9002812825677532119052) (lf 16712130791) (lf 16712130791)) (lf 3416479)) (node (node (lf 100617327796375) (lf 900819985864507444) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961290) (lf 1004400584578973734) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007735) (lf 909828284765110308) (lf 1007735) (lf 1007735)) (lf 1135014320695902262)))) (node (node (node (node (lf 1335435) (lf 963880284506996808) (lf 1335435) (lf 1335435)) (node (lf 11511308769138242404392) (lf 963880277192015924) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 53332555702301) (lf 105014769844266) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658067577) (lf 108857557303332) (lf 8658067577) (lf 8658067577))) (node (node (lf 1237015) (lf 5100699676) (lf 1237015) (lf 1237015)) (node (lf 15369576645) (lf 8855419042361449857082) (lf 15369576645) (lf 15369576645)) (node (lf 7986798631) (lf 990906273606893648) (lf 7986798631) (lf 7986798631)) (node (lf 3408183) (lf 891810588660383794) (lf 3408183) (lf 3408183))) (node (node (lf 1466531) (lf 1134999473396023336) (lf 1466531) (lf 1466531)) (node (lf 59928551710733) (lf 1080983764853276748) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040714415) (lf 936852081955274760) (lf 16040714415) (lf 16040714415)) (node (lf 3440987) (lf 9002920942854914785348) (lf 3440987) (lf 3440987))) (node (node (lf 4362461225) (lf 8264961095818015064110) (lf 4362461225) (lf 4362461225)) (node (lf 12470512453668770955282) (lf 122610311200776) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 17249018101) (lf 9002893890470824935436) (lf 17249018101) (lf 17249018101)) (lf 119859854393372))) (node (node (node (lf 13355901063) (lf 138551552344140) (lf 13355901063) (lf 13355901063)) (node (lf 138001394393267) (lf 1080983764853276724) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827031) (lf 1004411581171810364) (lf 1827031) (lf 1827031)) (node (lf 1157563659344281824) (lf 7674647266661679644710) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 6107389979) (lf 119852807749660) (lf 6107389979) (lf 6107389979)) (node (lf 7896134315035445444742) (lf 963883575726948416) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15503794345) (lf 134148203995224) (lf 15503794345) (lf 15503794345)) (node (lf 3440961) (lf 7305793459875714990136) (lf 3440961) (lf 3440961))) (node (node (lf 100617059360903) (lf 981877083783823400) (lf 100617059360903) (lf 100617059360903)) (node (lf 100949364644900102929432590) (lf 9298167932724164952142) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662515) (lf 945870276460675080) (lf 16443662515) (lf 16443662515)) (node (lf 3539297) (lf 936857580050448454) (lf 3539297) (lf 3539297))) (node (node (lf 1089973376620322978) (lf 7896107279136445759534) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 2007237) (lf 105012756414476) (lf 2007237) (lf 2007237)) (node (lf 16846119099) (lf 9002947933666353479692) (lf 16846119099) (lf 16846119099)) (lf 1135014319756378152))) (node (node (node (lf 11476787339) (lf 1135026965952036954) (lf 11476787339) (lf 11476787339)) (node (lf 68723570860061) (lf 1116992771199598646) (lf 68723570860061) (lf 68723570860061)) (node (lf 942181) (lf 990899676537126980) (lf 942181) (lf 942181)) (node (lf 3391773) (lf 7748461266753439596586) (lf 3391773) (lf 3391773))) (node (node (lf 778267) (lf 1080977167783411740) (lf 778267) (lf 778267)) (node (lf 12101460473106039095304) (lf 1117024657037197376) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1117024664285675688) (lf 76973061799944) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3424585) (lf 909828287046959160) (lf 3424585) (lf 3424585))) (node (node (lf 3825541129) (lf 1134999473396219944) (lf 3825541129) (lf 3825541129)) (node (lf 53331750412365) (lf 9298276029010826690656) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980549875) (lf 909804095509135372) (lf 16980549875) (lf 16980549875)) (node (lf 3252619) (lf 1098989367538319434) (lf 3252619) (lf 3252619))) (node (node (lf 31339772796967) (lf 8265105211006091182126) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553853078) (lf 122608834625572) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304224522429) (lf 828760191729549348) (lf 141304224522429) (lf 141304224522429)) (lf 123158389325876))) (node (node (node (lf 5301985295) (lf 1080956277062172700) (lf 5301985295) (lf 5301985295)) (node (lf 96718788228421268288241696) (lf 9298276005921082507318) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990819) (lf 1099000917913403462) (lf 1990819) (lf 1990819)) (node (lf 3162407) (lf 828760193877082162) (lf 3162407) (lf 3162407))) (node (node (lf 1564815) (lf 7895990182247599030312) (lf 1564815) (lf 1564815)) (node (lf 129206509461643) (lf 8855419050058031251528) (lf 129206509461643) (lf 129206509461643)) (node (lf 13429788193594314408012) (lf 93464394285064) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3211601) (lf 8117504244514963456060) (lf 3211601) (lf 3211601))) (node (node (lf 12684976269) (lf 9298167911833444024360) (lf 12684976269) (lf 12684976269)) (node (lf 7583965257) (lf 122608163454984) (lf 7583965257) (lf 7583965257)) (node (lf 16577880247) (lf 7674674273965792755724) (lf 16577880247) (lf 16577880247)) (lf 3359103)) (node (node (lf 9076653869361651925142) (lf 1135007169977434164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439179) (lf 882810541465698342) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138689183988937637950) (lf 990893079265738788) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 1080971125435793466)))) (node (node (node (node (lf 2483101701) (lf 1080973874818842696) (lf 2483101701) (lf 2483101701)) (node (lf 16711622825) (lf 117653516156980) (lf 16711622825) (lf 16711622825)) (node (lf 15101305051) (lf 1004411580500721714) (lf 15101305051) (lf 15101305051)) (node (lf 8658034801) (lf 111056580591652) (lf 8658034801) (lf 8658034801))) (node (node (lf 1499287) (lf 131948911951900) (lf 1499287) (lf 1499287)) (node (lf 98531217821735768226848834) (lf 981894675969933376) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892551) (lf 1098992666073096272) (lf 1892551) (lf 1892551)) (node (lf 3178809) (lf 936846584934170674) (lf 3178809) (lf 3178809))) (node (node (lf 88255274414891845003001860) (lf 8264961092519480180776) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 59929625501773) (lf 1117015860944044108) (lf 59929625501773) (lf 59929625501773)) (node (lf 7584194641) (lf 936856480001851400) (lf 7584194641) (lf 7584194641)) (node (lf 3178845) (lf 9002947964452679057476) (lf 3178845) (lf 3178845))) (node (node (lf 7583834159) (lf 837765192497971246) (lf 7583834159) (lf 7583834159)) (node (lf 16309248211) (lf 134155384815624) (lf 16309248211) (lf 16309248211)) (node (lf 2056315) (lf 891789699281633292) (lf 2056315) (lf 2056315)) (lf 138551552344092))) (node (node (node (lf 4899282953) (lf 1008919579315667022) (lf 4899282953) (lf 4899282953)) (node (lf 138001260109979) (lf 1135030259721961524) (lf 138001260109979) (lf 138001260109979)) (node (lf 106390194929471084095537184) (lf 122608163684412) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3219847) (lf 828753596807315494) (lf 3219847) (lf 3219847))) (node (node (lf 119859250946186) (lf 138546787123228) (lf 119859250946186) (lf 119859250946186)) (node (lf 1646665) (lf 1117005965339246656) (lf 1646665) (lf 1646665)) (node (lf 16711983305) (lf 122610311331932) (lf 16711983305) (lf 16711983305)) (node (lf 3178821) (lf 882806687940509752) (lf 3178821) (lf 3178821))) (node (node (lf 8486285992611741450374) (lf 1134999473396121640) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131405666967751) (lf 9150566962934502342742) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846315699) (lf 1098992666072973320) (lf 16846315699) (lf 16846315699)) (node (lf 3195245) (lf 945864779305205830) (lf 3195245) (lf 3195245))) (node (node (lf 31339638579237) (lf 9150485876150976970798) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426915254355) (lf 1004423672578670604) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727329366077) (lf 76973062422540) (lf 68727329366077) (lf 68727329366077)) (lf 900827139535339566))) (node (node (node (lf 13624500363) (lf 1117024662070427760) (lf 13624500363) (lf 13624500363)) (node (lf 68723570810909) (lf 9150485880549023481910) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892581) (lf 122608700719172) (lf 1892581) (lf 1892581)) (node (lf 3522845) (lf 9002902914162754109482) (lf 3522845) (lf 3522845))) (node (node (lf 1319067) (lf 1117012562409111580) (lf 1319067) (lf 1319067)) (node (lf 14027399367) (lf 963880277192048712) (lf 14027399367) (lf 14027399367)) (node (lf 7315742763) (lf 101158828146696) (lf 7315742763) (lf 7315742763)) (node (lf 3260747) (lf 936849884811231288) (lf 3260747) (lf 3260747))) (node (node (lf 10994736881380318601250) (lf 8855364989270316662824) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 62127843434569) (lf 107764958093380) (lf 62127843434569) (lf 62127843434569)) (node (lf 16980549861) (lf 76973061996556) (lf 16980549861) (lf 16980549861)) (node (lf 3449251) (lf 990906273405534288) (lf 3449251) (lf 3449251))) (node (node (lf 93696104730989123407855638) (lf 8855419035764380090414) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882121) (lf 12818513956) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445872513900345000124) (lf 936846584397053988) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 138551552344116))) (node (node (node (lf 13892706439) (lf 819750793317302300) (lf 13892706439) (lf 13892706439)) (node (lf 614467) (lf 963872580610555962) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 111057050468426) (lf 7315693637) (lf 7315693637)) (node (lf 3326247) (lf 7674692309255023198258) (lf 3326247) (lf 3326247))) (node (node (lf 4362346525) (lf 9297942731852075089960) (lf 4362346525) (lf 4362346525)) (node (lf 1053955576127045770) (lf 9150666034429723279432) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211023) (lf 936846584397053960) (lf 7584211023) (lf 7584211023)) (node (lf 3277139) (lf 9003002003250161090620) (lf 3277139) (lf 3277139))) (node (node (lf 12617859212) (lf 819750793317351470) (lf 12617859212) (lf 12617859212)) (node (lf 132505178595529) (lf 108864469516296) (lf 132505178595529) (lf 132505178595529)) (node (lf 9150697582724241866934) (lf 828739304498331660) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3506559)) (node (node (lf 35737953558581) (lf 1080966172666970164) (lf 35737953558581) (lf 35737953558581)) (node (lf 8191345281055680184474) (lf 122606687289382) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105567) (lf 103359999082532) (lf 2105567) (lf 2105567)) (lf 10939367488))))))
set_option maxRecDepth 524288 in
private def p27229 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10d42024401886a10021ffc43507fd100e21a8402889710cc225444988661122227c433089d41a61429068a0c708748314fa5886e3e92340c1170d013eb61388fac83d7044c0f5507d80d2289a83dc4890ac1064609d8141094a064283cc4a10281198e33180dc8e171cd438546998ebe1a6283bd06f0a9d41d60b28240a0e7284c0d18914a0e3153c149906f8d8e1d4a836c03120ce04fa835c109015941a601c84ab0579419e03e807900350a4e13d8292a0cb11b400a813ea0c709c42b9809f03ed41862158629087d417e212844c9cfb02e473e50478142411a82ec0ff049e416e05980c4a0b3040482bc737018a197e35e865e888710ac22150558942134a829c5090a0e11e20f9c271013e07ca828c587209f1cbc3aec75f0eb9413625084ce9b5b0c3c1948daca09717ec30185daa09318b42ee5047886e15e415783d6a08b0a1c2758478a08710cc084862f089909161378244a083042422646878d621a1a81fc4a9094a184a81ec165048506be08881aea0772b5c81cc1a113613ec63168fb08c971ca43255037813e07e281ac113094204f2123c26f048d40ce13785ad048d40c630b85470b8d064e1398192a05f063c816c5150a2211e21f3c3bd07cd11461c1863508a140ae815902d1b260c3c6e1502da05640b41868d94a05b0c4c815cdab1b520c946c55029937e067455250278112022c66350258c32171a811c0a107a9408613785330a6e092218ac31506223caa80fc02520354076087804d02c5406e23f82948d8f1ca4363501981be03a40565017864a0c9c66b501588d211ac2dc4f7f89563dfa3a4c76d0ede1d22809c61d04ed4046215862506f21102807c27b063611fc148500d88fa16fc27c500b9f1619aa804cfed0c56184a803c5950b36184a802c04d02c11a363b3868ca007400c24284811e59400e707847d1c2140068008f1d09063da2800c47d08fe3c7a0efc26b03bd191632286c09fff00841484ffd850a00cc04082bc9ff707947bf4ff99e320c947af4ff79e320ca46d84ff580aa0bf2344c7790d11030e215844101863fce3968ff18ede195a7f7c0a101593fb62d485a708f13fae2718518827f044c09f4fe980aa0bfa7bfc1131efd3f8e7f48f1d1fc63c327f4cfe906220c3c6da4fe99e920ca46d14fe79a3e34f41878d309fcb02d41fa4fe3862e0c3c6c6434f887202041a74fe180aa0c027efc5af073e10027eecd1f1a7a0ca46674fdb89ce11e27eccfd91e3a0c9c6da4fd9864a0cac6c64fd79b663d941948f1a9fab1ae4399c7350e653f4e2d280b7045d3f3613785b51f63141c3094faf886a09bc2db86128e83156c2ef46818a8206e2336c499005e0a92324c66d0c8b1da432446418a1a149a31dc46308ce11ec24584891bea3b8c75f8ee50216009c3228fcd1f7a3ac47d78121038e3f4c73b86bf0d8606ec31d8641044608cc34087411cb2137c0af819b09e93ebe2448ee309163afc7d88faf00da35ea322c6730c8a1b1c7e9c48b1d7e12247718faf1af609ec6fa802708f60a547e8cfb100d93f362458ebf1bea009c7e64fcf802201b27e6c47b02393f2e31685da9f93047427b8fc79f6a19ba7e2c5bd065613e27e1c6cb0d7d3f06085802302413efe26e84f49f7b042c0e781209f77137c27a4fb9852213e47dbc6c31f6b1d5c3a04fb3839e16fc2a84fab9f561a027d8c30f06523b4c02a8d7a9f5f37d40118ee5021611ec233846304f60ca47d88faf024239dc0e781bb1d62088c1198e59008a137c0b186810c761afc14a4fb1865209ec23d86730c8a1b1c14a4faf822211ec2448df51dca071c0904fad8afa029c0fb46db8db63eae3b386be9f53146c1c34fa78a7e16dc0dd4fa58afa029c1ea4fa381ba1c543b786629f43164c2cb86129f3f142c2934f9d8a1a064a7cdc6950ef21d627ccc5ab08013e5e07380e107aa184c1ce84e908f13e3e219845089f70a1c7c741eb894205640f58035028113de27d845509ed3e560558f93815203ea7c7c4eb00be0bfa003c007000a3e3a1a7c517069d3e4613981908bcb10e428b83528bc7178c2fc85e49c07045c7014f8f8a5a06ba33fc439069d191e323867e8da71ca43694f8d8ece1b6a365c63b0d951b9e3a686e69f171d9c3404f89800e000c26f81608dff028407d46438c861bfa366c48b1f1118fe31f86cc8dc31b743ab86fc8d0b1b8434246798ed219e27c4c28305c20a620c6c27303191b8632286e08d0719e43b486828cef1d9c33b4f878e62194e3a686529f0b029400d4f838146006a7c0c09d00353dfe01c81409efb18042fe81670321248e7be820d03fe082c4914f7d9efa295c100893c9efb080c10789189d6b0c9469d4e038a6e06e26ecc09f0159361e6c38ed706523ae26c3c31706223b0a08ec10b02393596089846b0366050a0dec1bd1bb23ad26a8cd651aa2071c6c34dd99bb2380c0df8e829cfb18042fc816b048d06f673e81cb037a07246f34dd9838207346ec4f779eee20347bcc1a10f793dde0d3819d0f8d3ad675a8e7d9cfa07140e78dd69cfb37ec0e18e7c9d6b37a473681c71d693dd67bb8f751ef23dee1bc8ae29ef30dcc1af8b089eef3ddc58e837515c93dde1b58afb86de2bea7bac36906da0d645754f738c0217fc7b8c031006a03ea147c27b051d3dbe7b78dbf064e3daa7b7c329064a36f27b6c10704ed) (q (ReplayFast.packedGroup 6 0x14ec30949158d721ccc22147dd8206284a3edc5b5048d07668398a27114241f43ee87db1426429452081a3122a27d4522841b03b127d631a84bd09623fb421285e083b322845139073214a29045098381145a06744c7850d03462454038843100d203f40ec90b11401076612e82670166168c85486551fe21a9c31e86b5045e08c43ab81d902ba27d4096818ea1b3059485580eb206542a6059824f018d41ce8549072a16f03f486b8257216d42a651388a1147a105c03480fd20fa1f743ed90a9142618a4220819d131e09cc2868a39148a18b425e84c909623fb41c29049087202043098f910a6205a423c4a398e5a3fc407e907d04ba42dc0638a01015e02d40b28a390b6e091a86bc4190c36110286ac0b321a7168c11846ff886e1bfa868c7510d69433e36c8730a19b1bc439c50cb8e0e0f2a864c39b2045431e1728334a16719d4364507da0fa28f421990b3215218b44508a1301fe0984500907304961f743ed819d131e09cc2868641097a12c45138fed0c26431c20384110bb628e4298847902d23e440c780eb025a3e641cd857ea18f289c0348381145a18b405980c70caa1c4c084908114724316210844ca103169417383f4a0fb3f1485982611402284c450908120f9430e0b484eca0fb18a445080b301fe092c220872d1fe241f2860cf8303f142fe03b8336a0fb41f406350bd8b6e1012058c0b1018942ee14e90b98ad6026c1e550b78166106482c50b5813e07da841c4ff210542ce8548a1304c606744c790b18a1a42be855807902ca42b6036817aa15705947c850a9a14a2902853c681049142960d38a12a14702f420150a18b921dd632f8774a13f02dc2d28230a13b02dc1fa509b82ea05ea84cc15d02f5425e1558478a05f40bc2205095894204fa849c50b20d1424625582baa11f3f04846cfc709f1422e05e85b708054226118815d1f21421e7f980c6a10b3f54220508380e20cd2840c417144d41e60638ff3088141d627f829d066d41c62868f90a0db145c7c8505f80c605ea82dc6430d8940f62d083f2a06f1d4439d502f8b92407e3a8872ca03718f4395501381ba1ce2802c48320e13ffe15483d69fcb16843944fd983263e7428a84ce9faf01e40c64fc586de289a7dec50d031d3ee62a081ba9f2f04547cb4fb384f63ee20c8c11303213ec608990789edb09c481b478184e640ba061c10101851dfe089906c8efb12147d9477b88fa3f123bccfd91fad1dbe13790748edb10cc82f4315862e0c523b4c329203d1d9e2d48fb08ebf09cc81e475784ce404a3a6c27b20351d0613d8ffe8e6b13848024729885a3f9238dc4851f790bc631587408233042c08c415f821e057a0b1c10f02c50586087816084ff09fc17844418856110214fc27d053d0a9613e82a483c309ac0f0412b821a04aa094c10d0251049e086812685db09fc17641e384d6078a0eec26b03b9061e1368186823f042c08f411b8216046a090c10b024106c608881b08d7b099c7b6427784ce09da148c27b05210a3613d828c852b09ec14a439585020e52150c27d05410a8e13e82a2854f09f4153439185020e421ccc28107310e4e140839287e310b41f843f5885a0fd219ac43106690fbe21683ee8ccb1af433246bb8d7a1aea357c6bd0d5d1a7635e869c81bb1cd406e465d8e6a1972378c7350de11ac639a871a8ceb1ac433a464d8d621932392c7290e49193e394864e8e031ca4380474b8e9a1d2a377c74d0ddd1b663a686d88d271d7c34947078ebe1c1a36bc75f0dad1d463b7876c8e2b1dbc38a46e58ede1b92354c76f0d5119a63bc86688c7b1de431e47138ef21c4a382c7790e091ba63bc86e88d4f1de435346958ef21a523a3c7470ea11c8e3a387228e231d1c38846a38e8e1a8a390c7570e411b763ab86dc8d171d5c345470f8ed21c3a37bc7690ded1a863b486a088bb1d9c22e46398ece18e237cc7670df117de3be85f68eef1e042fb473b8ef617da39cc77f0bed19a63bb85f688bb1ce422e46678e76117206ec66701b9199633480dc8cc3199406e463d8cc20372007c63d001d18e631c800e8caf040421584410e5a1dbc32b905a845b09a4116422f84d208ba118c26904610fce21683f2878f10bc1e343c9885e0f221e5c42f07950cce2188332866f10c419b42eb84fe0baa177c27f05dd0ba613f82e8872f0a041cb443f885610fa21ec42b0879418608390609f3310d47cc445188661142820c4332081408e21b9022a08b04548224ffb89563fea808c10520214076270901c9feb0a1c7fa43a38a820e8a7f0c2871fc13f062408fc09f4f045c7d34fd384d23f4a7f4c2871fd119b613e866c9fbf10d47ef4f9d84e63e720c7c273031d0656139819486a710e41a9429985060a621fec43507f90c0e143830285fb0a1c17e42fb850e0bea1a6c43906990d2e21c834a86a310e41a841f584e207d20fcc27103f107ee13881fa849309bc124424384de090a120c26f048105060898140827b044c09e41438226050a0dac117036906e608b81b8a0ff0a241d1413b822604ea15dc28505750f6621b83d887af10dc1eb43d5886e0f520fbc27103ed3df603c8f7c836f045c0db41bb822e06ea0bac11502e90af614282bc85730a1415c42b5850a0ad215bc285056d0bfe14382fe86030a1c18043d1886e0f421e9c43707a51136219844c880b) (ReplayFast.packedGroup 6 0x4a28dec4d109a6142c8034679894219e2380c49f05711a463808690a37716ac1fe4fa989d60c02176c4dd062e0bb47d484f485db011c26e82ec8cf307940a0400f8cf2003a176c31705d946e605083d2a36f0ca4148512d8afa44b28dac46108be0ce415c91b180220bfa8d6c02702414586011801f19911a2e04a81c3036246b4090467b8d1619ea5d4c271028a45825b0c487004e2e9c5b081c3175246a48d88bbca367121c013811ca36346c424380272342065a8d8c6730d8e0a541928bc096c32edc2438027024219cc363829305a22d828d7c629088146b6346866aa3570c3c5e04397812a0e5a8d4c26f0bb2098a1cbc52f072d469e35d8764a3172f445f3847f17be065c5b2919100560b440a6918aa34b0b7c26651a38cee04a28d0c1470239467e14a8fb709e946760a38196a33711c40db519989be1dea8cbc11b232b3f1c27a5193a32619aa5d2cba522fe2ec28c9cf8d05d945d608f90b30521065e8ba8196a323009c0108b64a31f3e2c0b1518d88e215828c5d17b0525462601388a1023d461e0168040a30b014c0ba5183914204728c0d17b052145fe137827322fb13ac02f8174a2f71b243268040a2f3007c324c649023945d607980e504e209cc8ba9034a2ef069c0d089a4a2eb05640565173872a45c632186d08c9319240204fa9865e3ea28b7c36f06d60d6c5754c05895600e40a14c0385f60bf423480110285300602386730c9e01aa5fec33909f52fde1fb8fe097e7013427082ee97db3ed4279498d942206744c64bc98a6e06da501c24f1405065e0cb8bc896d701540364197832e05145b5801f17da19cc08e848118052fb65b5801f17fa1b1c5f68bf7090e45b25f6d15d17da2fcc0e383b718092fce8b78bf722ba2fb413791710ce21d1c1db83b3180a3004242852d0aa216ec2e0826317e545c60cb8b6b003e051408c516f832e2dac00f8145090e047c33986c717fa45b616882929123224c4488251114545ae01682a4a2d3127c15d51638a5e02541ca419784de09c40cb81b517d92fc68b38120832f2f24138916304e22fc44f6890104e6065c4bf515f8a5a153a5f8cbc916d6054c138826f22ca06d45f68bf116d61664602852d1792121400f858122be047c8b3c6710e8e153a8b2c0f301ca02b25f8d15f04e207641108bf1040e08244825163837e071c5f88c0522c31664110515fa2ba2fb41378271179206fc0e381c317e230145f982210ab6098a8aec26f04e206d23eec3810fb9456e12d8756a2b309a42d18668a2af009c1469155a16604728a9c1150226063a29dc53f0a75454652983751491453e2b381ad04060772875c01b20ce43aa8a6c06901fa031a8a5c5570abe40b28a4cf91032605a40988478a28f0424050844d0bf60f5a887c56507be161a883c0e90809280603b8a008e13102c2d0861b0202435c12f91068e0b0414038910f088517ae03887090e0a1bbc39583370bd644d28a2c01f02aa12140e691438082192408f428f805600840208645051d450605e85b7080144fe315855b0b3944f6319859ca27702cc2d1822ea273098481951378af607ea89ac10506ea110a899c56b01360782898c6990d5544be20d8b48a1431aa439d5087890e0a4a80fd01f0b952d2612b90a096071a7439b4af980a6045400d4af3820202d42069087087d23065a488c107ba2be42058b029183230420c8af296930f841ed8b3f08162d22896c0a707b13d562b2858a9e2740ac18a8f1306523d5286ac92b12f6435443b4f519ea236fc1888f2691c3105420b840911c144ae1cd83d09edf3dbc7924a978b46168454b4a1380fe142c50951298bf2149a893c12d03292ce68938b3916a5449e1bc83671669449628b808106a143ee04d90faa24706d40de512195aa2a941ae8abea23f169484e4ae786de0dd45734b3996460d5c59c44d789ae0dbc1bc8b2289af2d4c1b88b1e89ab135422f84d6a23b0594123511b813615ac06e869b03bd446603e81370325445e1cd83d4a1fb145c87e511582020db486b45c98b421722889d0ed0189444688888e508362c7a888c419082a2342887c335221b1bbc3984fd3835a3f4a885c1ad045d441604d9104a213029c1eb5107a03e171a882c42f04d215ac0d681df0d3a1dda881c07100de274a817c61b205d44068338192a1ff0a2414383fea1fb02040c950fb8ad6077a865d0cb0dd943e633286f2a1ef17e42fe90f5880643ce075867ea1e317ec2fe8fc4a1df1dd406350ed8cba1ab2850c0b30b46428406350c789fe431a32bc4190cad43ae0b38f90a1d302847ff50a5839a389a836c0eb08052906096818f031a182c5204fc5825a064c520c0f103f128f61cd8fa4945b0594513c08120d907668528a4103b20d545138a2d0a163f1451e86350a4d289e0ec835b144d27d613789f4a1cf129c15d507d8d6202d42d080dd07820fca7e2cfc503b129167c080ac947305ac00d4a13855a0d424c7c0c70cba1ae2450d0b305251f7631a8f8e83b3284c3ee81d91142069c0ce8a41131e4394522907d00c628e451e86350c8128e686b8419147141f60ec90e520fa2912872c62d0c8141f683e825d144e01a46c150e38c0a42aa870c72b0885434e05990d2a1bf02841eb50d384ae434a86ec7150dd5436e2fd86030bc142c62ba8612a0e70b9c500c505066927d62d882450a77))) (q (q (ReplayFast.packedGroup 6 0x1622067c567249a06b49298759019e1a5491a52cd8e5e1cb43ae87510b1617bc81852cb95322a6c8398a9ea5930cac6c850dda0ea437483952c7880a03a41ec50cb8136432a962c5a1016a171c3ba80c4a587151c50350cb853a15ac86552c18d32077a95fc56724a54af63ad858aa577179c11849cf885a42824e1c9c3138a0d6c4e749c386ca0dbc4e152b98c42110a95bc0a703f54ad612f9286a56710ec1b7923ea14309ac85052b1816a199282cd05908814abe2069114a55b18844bc524986e64922955c67d237d4aa606f8400a197432c19b52a7883209747ea40c99fe20322842c41721094a963149085a10a1af23adc7510eb544162d29104a547108420152a181b20cda924c3e124914a7e01382949e773cec69e52498c4a49242214d8789f635d66c38d7f1ae20c3c6ba529d861e331c7f48d0ca53709647ea52999e6e0b1478c5297861e1d328c9c027061e464c08e41f9814e07e28d1d1a30cd54a5626f8f8909e92fb65f6866e9f131cf43a28f8b0cea3e2408e4f3b9e3a0b1479d4f879f0e023a8dfc499237d4a4e3788336a5233aec68782c51d911d5e07f825d0ead4a3e38a86b49a5b02d487785c8819b032c6a28d2d05863492065c0cb1e120b2c79340cb858a0b447a040c981920334065528d8a8e186432c865d0eba1dcc818928b8bde1622944c54721ae413c2c44d6d838e35b2943c41921ae3fcc06546578c36195a942d0691ffa0632941c2b900fa0632940d2710072145c914527f94560d9451d527392be49cc4b94cdb806a05020a5c1570296336a93ecfb903f538867078d5f0622388293dc62124a549e693c927b05a60b34670527b9c120b44672527999ce38941678e0ca4ef2ac45698357157949d605e8248a4e70d5c4a95271807204fa6e6cce7029a3732937d26f04ed496e672925b1c1149be8d3858ea4af18142fe9256a4db168c882526b8c2e151c2c5526983d603ea933cd59010a3392932ce2b0382377a92ccdeb24b2337a369c6f10ec51a0e34181288cfb19f4369866ca4bb49749328ce10586338a932c2cb05a2381248ac1071229498e19f8039057149861c3925f82123e3a92ecce71c1a0b1470b525b858a385292cc2c51bd9433e86784428ec31d643b286950d76078406782768db31b643b0517b805645ea923c29d0795418692387609fab41847ea86bc922b18a448a86bca4af10942ed52558a2e0e22929c3e123a7474c2215251825a07e2927c12d238149362b3858ea497413c22152498e62491e3a58520a48b151c5914e0795b22b5c2a38a109aaf355c70383171aa5355e194830f1aad3d5e7968f5706223712921c33b1fd1465e24091968d1714bc34550eba2a643aa8a4d02d2291446e217911aa25318148944fb388fe3eca91dc57524752d868ae8b608a9711f42a5519f861e467a2f5c3610bd51c161b287048caf095432b52178202485a903c40d240d4746011811ca10300948e8507380ee41ca83ac0b721010d7e1af9074a483121c9205221814648828e0c09f2381470e28591c2a2c3009c8b0513b84ae44ea86bc10121ad1da60848fee8e6b18bc3b6427b84f61da2087c10f0e691af631486bc94270dfc5095241804e0a428e7c487239d48fe4a5836512a10116022923d89be05828b6c48322d948ee23b84751f0a006c15883d6a21315f4884523989361274309523789160a6291ac56703bd48ce029804f1f214456220910d066d407e31284f1203e4452918c60b0c0a150c829522f88da1194266522d806e0ada915d22b059e0b24782522b9a560b04690522989460ae2913c03301f548961b5837506c22c22911c37506ee0dac58e5221826607e290fcabb06c22a8290ed21d01160224669521d9a7202146d8521b9e16071c7424b6196c22eaa90cc53b0375485e206843ea4030f7490052158e421bf2909c1ad03a548462878478a41f181433f520d80e20d9c27f8336a41701741fc8300a39f009c8e752098bfa18142ed5089815e03ac8445207816a480a902c1010189480e08080c6a15303fc85452018c423d528ffc30906622c2a8fec437086a105c2068b0c919310cc21b84351192236420488daa3f70ef48b151f98a6e1582579c62115e547de20988da8003000414951f582ca44e28f9c2331f2147c61ac895ca3bb10dc21c91dca017402c80e51db886e10e48ed4bef886e10e460f906917dd47be21b8439170641a45b651ed805619228f5c10f030a1cd28f4c64d0da9479e33a811aa28700ac8a151e58bba109a5a8c40916a1478e0ce89a08a9716f42a551e1871231ea8efca810342267a8eecbcb20d22f5a468c8d1081a2c7a87cd0f90669476e5fc90691889476621984390709475e21b843917fe41a46374c07886e10e4603906918ed46b624391aca3ab10d421c8ff4854700bc24c82a2a3a7413c2c742ef8e0e1982001c30f09ba1bf432186dd0d8a0bbc001874c9443288c44b840d144147461888294a39f0a5485991aca39b017c2758302a2ab14dc0dd4075886610d42dd842680e701cc03a8638874710dc21a83a281eb009c8aa829481cf03d407380ac8d830f8c38786c0a14316948508fd2a397033c22151c9820e18a42d0840b04b6456c86885c6a38f061409443a385120e8a8e2c5b7017a091a8cfc4dd08fe467a848c0392121470e1bf8350a38308640fc51bf805e) (ReplayFast.packedGroup 6 0x126c32484c309923ddc198880b09b7136c0d3903a901713f430583dd0c4204144e881a1033a01bc45d880b158e4bac81190df157a0e6c14d8365255e2b324e8c10509fa182c457902321be0a6c154851909ca05e412588b9135e269c440837900e20e6c88a88e9881a26aa45cc1a70d7a274435c807106ca4a4a457c9a9034e2762324c4d7097a192445788b913762a8245cc8af07be22e40ce9313158922e698989d6915f22bc0ce9313267922be989934e8c93135c367864920511b3e4f1819d15a919261ed932d033a4c4c56444d78662135c26d83e11379136e569819d13c1135e0d381a1135a0f844d1433186622b5c0ce89e68663069c81c42a39dea132415f815903fa126c0a2860b115e0b74170821921be192426b82a30a323fac272808b19e635146958d3319ee147c198818513a10a8e27e832f01162e445c78cf319ce351469584810a3e0a8c9b18a6f0daa1b3c2c786471f6a1d648df8669033a136c569836f09e919267b08e251a72007c240900d0c9122be77a84c9057e126c0a2860b117223a47f588ae91d30b8c15f8145068a22be9bb88ae9173086426481fd06aa0b7c86f88e916a622e45368ad3207706844d64b538c420414221872f0eba163c926856514de069c52748e991d22d4c81d4ef5893605149aa8ef4a70b096493752eb8c164bac9085355897a148c283850b26a94de667382c91c2d4d567e7829905724a649aa537781163c647b0937726f14e0e78c8f6126ef0c3c7a24ef5893605149a5935b26ba13341c6847b1dea26f419793769deb051477a9361834e06844d14ef5865e4d8494c9279068a3bd29c0c01700d94dfe156803aa6fb34446bdc0851af54dee688808b1db54d567f49354937706744dd5355915e022c9aa53799e323d84712847f22ad26f64de819d15454dde94c9279068a488c77a52ff8c0a17f497f52c78c0a182c963537589ba465a9b9c25315054dc61298a78a6df189c13b5249942a492450350cf80b64c9a5abd0cf05ad2d465a88b56a49313c4924536d8c4609da888c40d15592d5e8888b5696a34444593911116a14dae75181c31c5539fe6fe8e7f038e3bea9b4c4a3057940be278902ea6cf28e40dd536591d62844540825311754d8e310862315a549be311926e915f339c6998d451a4212044575193806a4cba806c02d0056391277acd391e323d847a28f63003e13741879193023a01343378e631f6a05dc8068ef4a6c30dcc1b489c5033e2aba537c5650ace29ba9afc0cb1a894c9e2728174a53348ac94c8d3891734c9c45c535d89124bda9adc48b25ed4d6625182b4a693117c9a448e991d222f29abc8bf081a2b429aace251ec23cdc7a28d391e32120416288af861e455a410c24d04b2096c457481d822a05ea40bc821103a4d541ee88169043208442d535587c220729a9c20d14bd4d46311862715fd4d3e1f083dd136d208642683db1041207642383df10394cf61f083dd153949de56a83db159129b631181fd267a4c3435b875d25c2163c2b28a6c86b349dc9a78abb06b22aba9a7c36306da2aa25a9c1fd16a607629a6c101250d2d4e12c8b5291d3222c0cf88e8a64f4c9c471534b8c22181430785fd24724bdc9a4c4610a314c9e0cf88869fab3f5435e84070d6e48243ae9326a68f106c2098b14a67f157c904533b935a2b1455d807726752d4e48a933f16a523ae456889f049e27fa456c259049a22b2446c8eb033e22329a2caa515922afc8658a56911b096412d888c91d7096412d88eaa65f1844302860f0bfa4cba5a9cb53122a2b5a9a1c4f11ead4d0627182fea67f067c4f1533d9476067c4c5533b95422aec8658a52a3970a7419b86ed0dd21c1c39591cb248d4ce6308860f266f014402780faa66b08d40da533380660ae2950c565053a4a841e55331835a43ea4b3c97507b6259a96ac5fd0c16437c22684a325a94cbe81f8142a56b040495a532da626276a988ca09140a4c44505532b87c24c02994c28905060ee2810d0210ac14c9e2a2858ca64b44c411647758b42104c05a8774a647108c4d55321a5ca212a98fc41315594c7620b80c2a637182c9108fad014e48a497183d8a633148c7c7531799e2054c6e552638946498a1aec35d053a110c88690bea62b0a7429b8e15039a3cf2989c5090a16182c2c880a125ca0f5c829801305714c4603b835d21954c3e08484510a12142c2fe860b21be4b54226530d81fe096413b530b820a0d94221530982a633ca94dc20d253540de81b85c6a60f101427d82488eeb03143ba9030814707dc0fa80a3027d4c161ce83d4a603185c98050618c3e151c27890610b114c0e0748f98a603040496652ff8aae176a97ec113022e07d2966c25f25994bee7dc8fa4a59b10642a392cd087d4be624d84cea22744ec12b80b322254bde24d84cca5d70aa496c52118a264842870c5fd0c164baa2f5c071053a17ac19b83cb0dd217a487052f5a5261ae2979c36121954bc604d9246a5df3b8c75f83291af54bb6097803aa5d7087c2aa859ca5d34b9423c52e787aa0f4405282b8a5cb0a2414283d0a5c7045c144854108f14b86103924ca5bf169405b83f2a5bb0d8403890caa5b706ac2a14591873a408a2c6c5910bd2163296cc39d07a14b5e0848450a5ab182c15a92d38752408a968c20b22b54216083825921091dc63b892cf8eba)) (q (ReplayFast.packedGroup 6 0x136c45687c923be4ddc12980b302f626340d683310406159c26d86210c16057411686ab0d3243ec91a88af012e0f5c14d888b21d20cfc26b921c915b2634305819d034e083445689a111121af405986b70d661a643538feb035a43ec91a8fd3115e025c88b89de878b182c1e246af8c22183c2728175219e015c07d469d84d2159c10181ad0eee1a74357880ba46a034c11743c5930e263426d8263078a05f48ef8ac102ba3b6a344c08d1f0e0234305880b0d1240ee85a902b82f608cc0c046898c160cc426d898d130e0f1408286050f92080c34483dd09ae22bc823902321d24064340851909ca0922405c60b0662136c4c68987078a04147bb81fd0d120f7426b88af208e43a49a4880a878b151c0ce81a7041a47244449301078a277a4c3c987034e4d52806c4230bb53fae3e48219216a06ac84c822c9fab02347c3c26103013c4e2b387c89db7136c9bb841923be434c05986ad0e66197486b80892405381e0828e06862b40ac789831506560c9c78a4e0780d2105c83c497f833a25fa599d1a70b191b4e14e83df0da63d52579d1a724d52b9e8138d77010a343a55fc35b06b9274e4e9819d157d1cee0d6873b0d5244ea369c6d3217d2b2e20c825f21ae1cb43a890310bde186c944412b805e04aa4eec0bd260d26765538acb07be2672443c9c1110e0f7c4ee4ac580a605e2560c25304aa22fa52cca0525260f7c50549899312260c1ef903a8eeb097c3ba49e5a63e2ad24e4c35b1665262e10181a70c3e06844d59105133d261e9aa819d13d123a650a820314b122e620588b6911722e41bc888a9173263421584fd0c164d9445c8a81222e428456648b9833a22e2445c10509fa182c0d381a126ee269c0389115222e23a23e4cac1034e3faa344c62126ee4b349aa45eb8c5242121aecab3033a2722151c8bd033a222a0c3cf8708810236151849b0c16023426184c9066226341ae8203041a2b048e08123030e09d426d4187931a0cc4106860b04062b049bb90b500c613f431081050bd626bc9a5806f0f9222bc2b283dd08861cbc395872d0eba1a247f88587030e072c703815d018202bc0599139150117ae4c6860b0406083456090b506f21f242f588ae8f932634305902320324b8c7dc84e5256a44e49aa45eb86f206840828621041a18142fe856507ba110c397875d0b0e15142a381cb26aa2bcc99185da86bb02342648331054617ac1ae84da8bd70414264898d1eee130c24d80630c1617ac9a586cf115e437c40582df1db51b3e310856507ba474a2f5c6210c16069c0ce888904b24c3435c865d240e277c1e292a71faa27a21e2c3dd219222ba1aed06b04ea464c0ad422b85524422046c22b011a0a8c13ac09f20d508ae151860b011a488497e849b00c613f44f284bd0a46141c285931b0572470485a864902464b8c9bd8275078a0d742f5900d1542268c54d8a9d20a610ac310810504da01bc2b28d652616461453c872b0e5a05e434486691fe2092c0c3822b018222c22f5c50b0a461b3c55d921f158a202414e85eb20a614dc79e46cf8a4618841ba91350e5e1d742f5910f100a414c29b8f628bd7073471243c58a1607643e48ac9154a2afc890931520a509d6081819d04ea0f14106898b130626244c383750aca01c48e543c5a2061b3c4ed89d3137e2b9c14e85eb23960f1479a435d941e28144c08a0b14121884082835c93cb0a8c9ad935d09b6135c4de898d06ea0e3495789e4a57f496c0e68f1f1e7a0b1469f52af9ec6073493c4a6f84c605e24f2c49b268902362fe808d0c9204247c7852314dd02362fe808d02124c644f249d5934627544c95293a65a27b281dc983130e262496e897e93cb0a8c24d8331099a26348a8863a811b0a8c24d84fd252612f4285808d2076270c4f282031492293452989930c4204141ae9313149d279628584fd141e26044f693132621270e0ce899b841a081c4bf4997833a21fe0ff899a811b142c81d887f011a142c27e9313267121fe081819d0c464afc4cb92af04b221fa4cbc103033a188c95f89c313ca096c48a934f132d4afe4c5897f1306261c1b292bea077142c27e931320754a4e198898d268a4546106820315834cec52a408da43e454404692f2938702344e1915125e6487a4e1c19d138527564d392dd1351267652c89b315824a4c5654887933a27544e092dd13b921fe43f8887270a220a4f2c99d13ca27049c2c567040e494a9bbc8bb26c30684440535595b206844d9534f8ace081c937534b86f20dbc558531b893612f4283850b26354d1626b863b09994cee0d08992a4a704149295339a676041431092f3149229344c9835d149d3e6e2b38ab7158243ec7cd926aa65b26045028a092526282a979c5670c42494c9268a9b0ec61ccc98552538c420dd492952afa4de3f542b389968f93203c0ce87c8a52701dc979503ba20640ec0ce9345157e0d84552503ba206266c4df89d325e6276a227c0df089d40363df819d0ff93fae0ce8998931b26340d38ef583422602537ca6f09ad2e3e1b7837916a7271c0ce8ab093c70b147a142a38bfa0a8c4f1852324bd2b1e1be925e94df0cc49a58a6f137b4d844de4a6f8bfa182c1ef88af021229b686f833f1f1d278e7bb82a302123f3c9c080a92672006a4ebc9a509e226ca4e8c0ff270922be45781a1033a2b1a151c2a303fa) (ReplayFast.packedGroup 6 0xde41b38a2895c7041c9524adda2de2b8c1b28adca48f09c42b9861283c3158c30581e10246064a7d4c05f1f5112ae01c84aaa4870424225521f897212b423c4f719ee2050a255c4ab0571481e2bc83d6a3e30a2483351d388d2118426950ed8a7606da869c0b321a643b48a64bf1890a2fc2680cd0119fa0b0c67d51cba4d23e728e0c4fb234e0bfa8dec53d0a72184a8d6c5750c2614f41ec51a780f23e428c9c701093e4ccc01c8f9ca2eb14cc2988612a2db056482a5159908a006a618c6310c8130be6188c2f01f515be2b7856d08f1448631a876ca22b15cc831821d22aa44f2053c57d014d441610e8f6ca207109422450f985523ffc0788350a19f15cc92750bf896642fa851c625214542fe25f8feca16718ac2ed50a3820a0de422150a19cee3b940e38df4a13315c41eb5085a10a23ec0ce893aa07740ec26a49e39e52278c6a35085834e23c60d088f0a0fb42440c9851726b141e6319844c92f324f40d389788eb71d6c2e2503b82b61284266503788d64cca324c117013e19227f5c2bb006619fa7f1c4af09763fb27ead2fb1f59029e05391091f4a296493e4f9b897212b47f64f97813e07ea7c3c4b1097a3fb278ac1090c663e3a6e4c86b127e095c4924b5596962d5420988e2971f15d49824b198c3e4d8a55fc5ab25452ade2ba92d88edb04243b64a7d8a0a42fa536c02122d9297e24091d08b2315d42c841f98afa07e252cc4ab24e1295e271924294a303947cb4a4f885a41f24e9c43121f1270e21c91bc840b270c10289d315650816102821114c9274e1048a4a8ddb274c527820904222922252c4a525011b4e36986ec949f297c1028aa4949b3f8c185c30b06360c8c1848d8a948f291c526831b064635c2526cd7706523aea523cedf1d860c746bf443f8c4210fa146cfb7051928061848eb891a3234458c449b8936122c26849eb89c60bea185c9eb06160c7478a49eb9b2a0c146d549dd928e25141b6894093b7181430583d90e7f03a420047218e421b0a37bc487004e45d21b1d27306c60db48f844f78dee1cfc27b49d5894a04f24e9c92f1292081c48d47718ee224ea4e1c9551262081c48e436392a20d8c4a548a1a35a121c01388a0933b00ac0168dc8932f46b4859924093130ab417149679fce0c1418d8d3492c738a41878e1a9287008480248b580060e5a446c52d0aa1221e29585508ee324ac12788768ddb25244a283dd12851b4e4b383df07c2258a2a6c52b0a991a2623f90028b1700b40158e4289fb182c25192e726b10f262439156878f159c0ee40c18cba03021e2c28505060b8a1a1c16504c205e219bca05033a260a151c1090bfa182c53642438372090a046c3c502121a241a1808d078e0f14264930f0212142c2fe84fd05460f2452c858b040629244c98a4d149e0d8414e83df00de159419b86ed0e0e491c04b86af02fa1db4131458b8a1604242fe84fd0b161db44ce458b8c2e151c2c58431111a1b4c1ef8a7924da2922369c5650862185c7aa87630eb21c2c8ac8a7925e2291a2c5ca7d149a49b455b43c98212142c2fe876d110d0f1e046860b171e3f541a183c509924c3c084850b09fa0a8c443899d14b226241e3835b06c22a621e3c3430a160f1498784c91faa0a8c084888709fa267452c898900e210c430b83c9040629244c98a4f053a09b42b283df066e1bb437787070bee0f1c2d0838f14a2107c8a043c98bfa0d0c28583c5261e13247ea82a30212221c27e899d14b2262403884310a8e185c1e4844d080e107c2c58a4f116a2b0c2b3877104be16842e3458b87be268c52488b1153e4b2c136809b13b50f261a1850b078a4c3c2648fd50546042444384fd133a29644c489d504da10c42a386170c0a13f41e48a4f0ace162c3b187590de219a450085a105ca2b0c20f90a2879309b403884310c2e181427e85650da63d5452488b10ec61d6404d80fd0e161bc4334863d079228042d080af071e0b942028a9e9313151c30b860509fa269c5268ab7153609b42b38203013610bc1ef8f9b0b1606ac3b187590e1619a41e485a1071e277455c48878bfa13f40ce81031386188c4c4888722b6151c12d86b70d6a1d743a8844d080e4a2c2e347659f0e1d92151c343078a132498781090a1617f427e89d303b2440c55f844d054606744cb876d13d50a8e21884fd1362295c5648aa504da026c14e841f066e0a8c56789db8de603f49584997833a040c4cb89db137e456c14e92f49f0f1aec9864a7f8b224ba2446ca7f111a293a76dd0510885376620a8440911b09544464b8f843240ea54bc23302f5262e31083dd24964802446c5a30d3919260dc84751f010f161a1808d0992148c324921c86870f141a181090bfa1db23e4c2c51b210d0e198898d130e0f14084808d111a0d0c131817d0d5e028404f88af0f9209ac2b2842f0a8e185c08485fd09fa1134203841f13162a5c81b4343811a0d0c0bd45199b02021468a4343878a023440e816b171e139408485fd0c22183c0c0823901f60d0c28c4b8f9eee3e02446c987111a097c9bb48ad8d5e05ea445c1090d1308646ec4519893614621a1c3431f1d135e96786b6878b02341988689078a263426d86211eee182c456937723be02cc12984d7043242d4910817b0356041440e815d045a1ab49b3873325fe101c5c7844089af1a24198898d011a)))) (q (q (q (ReplayFast.packedGroup 6 0x2b7c5498263085e10ac620841b161d2a4e215842f055620ac2168b3b0b76142c5498489152a2114423908b1f5e0bcc2b78560952b20ac215842f085a2cec2118b4711b62a5456fc25f14612a56155882b085610bc2168b3b0846236c5878b47080e15142f980d70bda171c3b9865d22992a4e217842b11b62d1c2168b3b085214c48ba8a311f5e097c1318b5c94530c8c18e8c5c90570d5492f43fb863a2f0a1e6c603079a20aa159c0f701e210a41aa861307f60a1415982a9055610ac96c84890b650fee1ec83fb06951cf639e8fba909321245144a6986e225ca514cc57063632f2424c3192515144e28982b306a10da658a83691f3e2d2a413d1750a6a14c407983d48e3f04243ee42f5909232241828c5c85570bd41aa925f06aa1c7c17a82ab0bf6209a424c3090636311a413c41f222e0384225437b8bfa17ec87c437788d611bc1598b3085570d5417a871f086210bc155841f089218d4596837116090aae51482f50e3e0dec2178355083e4ca4224844b21ee18d406f80e305e63f7c1a88849104e2c4423c837705562b7a424c42f06d60dc45788849212d28a617a871f06aa17f420f8448905f4ba45a142f594d228a4417871f06f610bc215835515262bb414282a9055a0aac42285b3077220ac2038423168e236c54a82f5085610bc8ac4a95885e10ac42280d1217a19fc54a860b24224b6c8894aed86aa20bc53482e2952729a4417835505c60a24514882f0e3e0dec217842b06aa2bb2534ca29105e1c7c1bd842f08560d541418a6915262bb615482ad108a0e7c00d921105ea01ec33f4a93850610bc215839b108a0e7c1d2921120da0d4417a929294d320bc15f9269086210bc16e8a691722328c9658c6c94d310bc215882f24d20b7415f843114d21bec9448b8b24fa31aa534c42f085620bc15f870f07c528a65148431085620fc41e842f165620bc38f837b05ba2ada514c82f0e3e0dec934835505c6127c2158431085e2cac0688a3d07360ee453484070846235459b8aed217a2a4c88981ad14512bb6218842b08462cdc2178b2b07362bb4218842b107e20f42178b2b1f0a0f542b88a290a8e2cd2576c42b086220f441f842f16560be42c88478956f0e6c55b912b07a6180c2bc80e91f0a11e417c840487430e842ba92e6905f10ac218882f15d60dec576482f8e3e20bc1cd8aee966348441a5835105e603c49038478905f20bc5774aed85324a0241dc0e901e2483c202482f8e3e0d5455c882f0c1618141a2910707a920be050835515720acc142871f06f610ac1ea86030aea20ac33f82f308f2206c1aa8ab906f60f5438f82f3050a10ac41792a4905703ac1a384048e3f10c4216842f08560d54415883b16762cbc55c871f25d52ae61e983d101e2182c1a84a51885a10ac2178b3b0c16408a41dc83b10a310bc2168ab9085a10bc5288aed06d62c3241dc82b20460d542fd925e905710bc41d842d10a220ac528863515c32cf40d38ac2957318d459e837116192946217842d08622b1c59449cd8c5e440a41dc43110560d544288fdb055210b4583843110560d541bd885115c23f6c154842d1572411c071839d10760f341448371166218d4829819d14a241c44e6504788620aa42168ab908a2069c5984fdb8212112c1d282e295c3411c235907e90572144216882b0c6a2b82415c85125e60d54144837b085a10a42178f8f15c2039497d92f50a1646f433f835106d62c3441583cd05663f6c30952fb886210b45748a9f0a1619fc7d4819d144e26e297ac431085a0dac5834ae1a5ea2b8457b52f586d60ddc58b52f386aa038c7c78635085a4bcc1bb8ae186e22b82979c42d15ee0dac58b52eba5e62bd2428c42b085a214457a842b085a4bca428c42b085a21442188b2f085e2cec144837b06aa1c7c975834b06a2016494952f386d62c52978c0f107b14ba61b88b0ea5bb16ac202506d86960d34302906ca1e70ff41ff860521e542f605e90bca5b3206c417c36b105d113e3178421089e2afa963d2c7069516ce2d785b308f14b3624285c1039e221a965c02d251245c4150505b8906416a577c42f08562c3c1b58aeea563127c1a852af8c160d141ec52a5893a15d423c52a38c5a149a949c07f0035403e319844897ef009417586db052109fe218842d009a138413f471f886210b4217842b16760aa459746f585d21c7c20e437b8916403c1bd8c5d06460c245d684f796d6311a1bdc4f7201e49a49408431085631749498bf70dea147c1bd4bf788c23e3437c82e9188e2fdc9448c4ea527403c0448bac89ef403c934928118ba315c18f85bd086210ac28f84f706f5423626f908ca5170c7c62e42eb886210b4175500fa4d24a04807929301162e645b3831b004e1d341d48b8aa01f11ec95180210e82416c807928aa5472e645b38027201d4a4e362872301162e645ca831b08394a2e18c831d060a4a2a82dc29320b64a22945c461197a2f0c6448bf7194d4a26295842d085e0e4290ac42d085e14ac20e921507211076216842b08394a069408c5305a62dea940c2cf059a2e423a6c42d085e14ac940874c883b16f420e5281a0b60e4293ec3e3005a1c3436582a0a4e71be438652718e221b42174c431085a137417442eb808e0baa38fcf8d0e3d49b62b89022a4d3022c5ce41af8a5e06ba8d0c4872341492e3199040a2df) (ReplayFast.packedGroup 6 0x146c17084250719144e1378125187a098c2ec8cb5195e11f42dd806b0092065c0bb8c1117be137c0a381851f1213cc28f86cd191d089644888211582229a092cbdf00d601241db806b009204941d68ca0824b32d41378271036a30940e1806b0092065c304860104e604941d98caa824b121412584070b824b342ef89f713221d5409291e680d732bc1378271108a32d40358bc9184901ae5ef806b182211fc013864f024219bc7da8845196a08942898325195646a40bc42258b76212461e82250d15193e0358c11004e211465a847f01e609bc07b80e501da070c0df8c3d185e46a41318ba9195616ec08e832521190fae0c2804480d701ac0138bde80d70fac61e827304de45f463e830f108a32d423f8851176e2f7c02384dd03863f0484786730c9e01ac12b868b875e1a2c650485187d630f4139826f22fa31f418784dd108a32d40cb8123230a2f7c23484610386051c37b9197057e146c26684d10b32056a1f5c27304de45f41f5484984de098a1f5cc7d108a32d48d48cab075e32841f588b4907b19d45ef826f04e220f47e04845908a0ca41878bb716d631f2422cbdf04de09c48e7883d838e06d4612483b88d6118c269482f835a39b2415c43721610dce059822c819f0f843128373019d209e0cb814d16c9206e2f7822e901716dc85e80bd214d1ffe1b78e0686ef09541bb477788d211c40dd80a28d0720043ff801a8be70c8418f8d94835f02540d745ed896a130423c453596c22e8228ec31b0a69125e7fb832306363642249c46d08ca133a1fdc45f057509967d28f7e8453442452c81f883b7083412d854703a5057e2b981f68097122c24f82dd09a5003e00781288093065c5bc814d0056457460c8c5b0be6302426f85ed16be09bc132827317a205e42408f89003e0fec08e83a704c6012c024866b092e124c2dd8f8b0cee13cc0af81270a3a08a40ed81ad0eee21f44c080ff0cc917ce2f98bab010a2de22f9c05300d90fee60481970bda051c1fd45ed832e0614604453585161de418e83191b85144e26f84f888cf2f942338c590a6a144c6394535886e10e416e82aa8a27144c2338c5923aa32143668c99197e14d421c91ff08ce31643668c990a3e32fa29ac46718b214c6366860f0bfe149a233c513090e2e5c2338531086a10e47fa8c85061e32fa298c15322ad144e5cb8085177d119e15f843708720b141558c7288ab121c168915687f70fec22a84530d0605821fdc11d074e19ac22c8f8b02c10e9e8d1811c86ef080c0d685670b46185c2a383770eb216221bbc6950d4e202a1a2ca59010212aa17ac57107a10ace2ae855508f10ac613985150c250abe6628cd9038e330a155c49f0569034606882ab07620aba068c2b101a210c42168b0705ea3fd415942af86aa490c15742b186aa0abc084841f08950abe06882ab086210bc2158b2b068a0ddc1d382b1055e10c4216842b165e20fc41e85b3085e2cac1cd883f107a0f341da840085670acc1fd8c5c879b02ec00d43a788560344218922515d50dde21580d108620d1441f883d085e2cac2168ab7165d0da61aa82e285e7016417f42b386460c6c5d640d7a1de171a068c2b30bf6034486480d681a310bc21582f305662b7c5a1862d05660bcc217842b068a034456f8b430c621584155434589120aaa179c0d7083e0d5492140d7856617ec1aa82f301ae2142179c42b085a0acc2178b3b0bf60aac1d7902281af4b4c92140d185660bcc317863301ae0aac29b85fb0a8a17cc21680d10bda10bc1aa834516822b0c59f9243080e0da41a481fd040e42d45354369885a10bc12e88d88693171c868936c85e710ac06b842d06aa0acc2fd85fd055614d42178b3b06920bca06bc2ab0a6a0acc2fc80d72282100406f80e906aa112c1558557085e10ac5c78b47161e236c518841b04be098c62040d785660aac20385d3083e0ec42aa85910be6035c068842f08562d1c58788db14622d1412f90310ee6197451480c6868b0acc15585350bf6408a179d2f106a10ace1558355105620bc15985350a620bcc1a2883b07a90d1615585350852294441342f385560acc29a882f08520d54413834515710ace155848906aa20bc1b48377056620ac155842908560bcc1cd83b115720aa440d437785120a1c14292c685e748441bb8b310b6611e4179867f01ee0f343094369856620bc41582ab085a10ac1aa83a706922ae2159c82f105610b421583550566119c154836915e9119e1aa842d105610ac159882f05562ae41d5884916290d2615492ea856720bc1aa82b3073643ca159c82f1056119c07583490566180c1cd840088cf0bcc417882b055610ac1aa851308ce1814299835105524b6414382ab091211e2233c355105e119c15483510736276a233c429055620bc54983550a260bcc143846708f21234422446788ce0a644224a938a6a100407480ed255e45d2422c82f055610a41cd840101d203b49579175091220bc1aa83510552144c1798287105610ac23c881ba502206a417c82b055610b4217842b06aa2cec4238845152a20bc5a385570b56157c90890f505e611e4958842b085e20ac4238845055620bc5a3855f0aae10b459d8355152a16ac90890f505e611e421480f7247120be415842f08562a4c4174adf885610bc9744a93905610ac21788db0b762a54415842b085e)) (q (ReplayFast.packedGroup 6 0x1d6613487c0812f025c0d183d88b1f140427f82278f8231f441241e19f860a4a04bc78d0f4a132426583c50f6a21641be884100e2217c3de87c704d2040c04b820711161faa04bc2690c46099c1be884108621fc42c7926f0eb2092c34a80971096222c3f5809b21f618f40d58227015e1dbc3fb4097850a0a2489692e507a61fac04b80f103c11fc62b1856526411ef60c18f768f6b10ec1c48c7d1eed1ec630185f90b391e961e287a50f620f643da87a303fe1e823dac493078a1a0c2e5838918fa41923d8c3c50f4a13143da83d9041a1e823d2c355050a0a243d28383098a1ebc3da81050c4229ac367872f0f561d74896924d0f451e963d8878d834e0f62341c09f043a41aa095c499025510f630185dc87e7102486e43d984d23ddc00a80190d060f644088cb5195e101c4008809020a0fcc3de880318e61e941bf80eb0ffa321421e872d1fe21fc4403878d00d202d4901824b03011fc6143828925b91ef6400880907e604146578407196a0f64408862d04d21ef4406880720e6437437487f10e5616b413084410bba18842ad880e901b09a400c8473050e0a2485e909a900332bc1ec842510210fce1aa837906ca20343d28802877f0efc1f947a5850a0a1c62c43d987b21e321e1c739077e0f0c7d183f287b30f6440481010c36200420d85bb00320a0c143828900da0dbc18a8441084e1cb485e8ff119b21fc21ecc80100320a0c14387a5101a32ac5a4880310020064141828706aa01b4034831507b20b9c20f880696930a14143850b07020d2a3d2c2691ef1196e32d87a50f3d2016402885b0c4a217a402c61f0c4221623f0c30f1e8d1e9642e840d10ad1ca614382892375196e32d84130832214a32dc79908161e5a134c2690a1a2d22134cc7d10060a1c1448b4910020d6c394880904d21fc485e880705ce32d465f83d985060a141438da31b32362c1c187fd0586369a134c72910122d241349121102109a61348c7d1006200400c82870b461e3403680fd00d2106c12b8cd91b52195417386a7211243fc40342698e5220244008b49084a2044650840704d231f4401835b00e210c414282870512168c3c680690166095c8698cd902ba195432d86a70e2618f43299075012e023c4039089031e101430183d9100a026c3f0812d25ae1e9401f87fc99b301a406347298e52201c6578cd90c36355a66ccc7d100620041ad8caf080e041466c8729100e11043968ff11a5a355e21188109a5b0a2414390bd0fe2101c063878c99b3200465fc0690f191ca663e8803100232bc203810508760d6c5a4807105060a1c65a8a4d070a32fc22087290e5532fe31084c5101d1ca663e880305ce1ba438983350be21ca43c64cb5803201b2657c801003201b414182870629321614483e107b6203c9368804969331f45a48389195d2d266508c991002200c40688110c3213c44008019050e0a243c6806d083601a45a48dab0fe20b9c6424caf900200641418287195701b45264ca181fa1e3264cc62f0ed9323e2ad932898fb145c63e4c85a17a201a63ec285050e02041a94c73850a0a1c285835298b70a1414491b898b3142c1a545e581021792620c57303ea12840514c3d8166040431083dd20ae485a5efcbdf12a130be6ab8e20940709741124821844a20845014c2583462aba60ccee11c56072477d4bb7976e254a4eed26d1f72418a36cd22313b90b5e36c82d69823068c0cc89a491e724bc0ce88f2981323e40ce893897cb0f84106891497bf21bc953895697a30404206905897930f845ab4bc386520c44643423b89d208ec0ba48f59262067447a4bbf920a06744764b41890e2d025dbc51b034e2cba59ecbb7167a28425dbc1a7034a24125d5c1cd03923bf25d4c1a315b12e5e0d18ad296f315cc89f4b4ba1fa4d045a54b2f965e24c25b0c46123192d7e0ce888896bb0c3c7674b4b89f6063a5a2c26303012d0e131806d0301016602b805909d92b7e03d8ade8ab3154c2ac84789683009c8c14b3f86de28ea59ec1a312252cde4bc81a503462b5a59ad0fd09f52a1612f8a8496630fdc2134abb86b62aea46dc47111b52bbe0d2819915dd2cbe0d28ab096572abc1ee8aaa95df068c4d7495d86b62572576ce3f030a3962575c50d01192b16562818095bf0bdc33f4ac3890e462255cc57107a90d7e03883db06be44348514ab7820210342204a9589422942549c20913d929ae08292b894a3027c66d4a298afa4ada4edc16d132316d412448db82d21e0212ac255035a3f4c89890fa91b300ac46c426584ca41a246cc14f008120f641e8329010a33ea45ac4b90add229e7d48a2705f922468f4918690fb11ac23184cc90a313ac0bd4845828240d40188f90907b48dc191832b05c20ecc750468ba36a0a62327c3390571172e2b991048a27097c2a385ca818f02cc12b80c689f3104c6964125834a069c49f406b8a2632ac6578bdf024a30f427c8bb702ee30440358049032e1b34647831f0902051c0c2851f252913e66578bdf09021824289826f024a30f413186010bb61a2c65585bb01e603dc07280ed04e20cac84784f90e8a06d433a8c2514be06fc5d48c2e8a27049461e826f04c616ec2ec8caf196a11f42898bb70c9e1a2c279883d0e891a2e137827309be1374608917d18f9193e657864f0a3e323a327c26f024a30f4131806b0092) (ReplayFast.packedGroup 6 0x11d42328283050e1f4c2b0825f0a8e354477783111de50cce3ca8425108e0f1441441d18f2a005420383d908da213c2128423108e210c0e8833288db06ac3e9846d20c61f92236c25d050e0a240d681ff0fe61d5c85e86b910861974350445186520fd6142828705123d341de8f3087e30f6412d8786878b108c42180b5080e01a41b780c2802b00540c043c19e1e0ef47804333907231f40ce87c283b7040405a905881bb10b406e86630e721c541df41d1816a0a0c142810103a220a41ed881307b218a43e7825906d241620e8c3d906ae0b9c08080b50c521104395871303b61ba40e841db8c52040482c8259078907461fa83f10be20ef4199407785ce09b4839850500ee1bac4e9871507820fc2023c2e71fc9005662d8014803315cc2ce4015802a00641418287076a011c3ca83dd07be1e643c78425021211443c8879f0f36151c9a140478032011c00a416382a6461a023c24b080e0f64106862301fe09dc35b86b90d2619740ed86a109c20f7439e816310ad005600c824b080e0a1c144804703fa0f6400a821d0f3a074435c865d20ba1a843fc90bd10a9074635e8757261a216c43186150ed900561ec81fd0496101c23a801508da06e4324821f0282124c3d5879509c21964349876f03a11386143828920ba1a843f990bd1085124e00a846d0282124c27090fb0ede1e8a270c01508da05041ec824b080e1a6c34a865d0d661af439e84e10d421e0c3b7c153028e33b239ec24b080e175c3b684230f32214c350c0ff016a0312324c84d0f3a1fb407f90fb0d361a5432e86b320ba456c3fc826110c513861ec81631086215c3f390fb0d2a1acc3ab8796833f168430e85c682c70a1c144819e808f006423a8287051219240dc81bb217a011c4268b790ae60ed489e8426808f0ed423a81bb0466088c14182870512058c27083bd1e9e36ec7168e69008e3c8a270c283050a0a1c7998da11e16386472f8047808e0c44011848709c21dbc14a416385060a1414381630e7a12140e68ec71ae639543508eb68edf463c35f473d85060a141438e051c26373c39e8d5482c70a0c1438289077a058c0e68e0b1c3a356c6e9873d89061a8684086bf1f1640720b1c283050e0a247688df31af2395c75e8047062213840b182c31f564902324c019050a0a243508493076a1cf40e686488e7b0a141448ea5077a3a62350c01905060a1c1da88291aea30bc0e68e9b1ade0c4474746499ce20ef473a4493850a0a246f083bd1bb900661da8019078b316c3e94019849611d400c828705121a843c381b90376192485e87d5078a0f7c1ed81d90fae08742b9913c878b1f3424980b520d60f143eb83d906aa18a45e84493843a08640ec849307ba4b5c3eb46a185121cf43b786a1077a22846f046a1850a0a1c3508e908edf1cf4142828705120f7c1618e911bba3a546b48e99090e14ac83b90808e7b0a0c14282891d120ef474246a19ad20c443e7468f81de184a31cc68f0d4208520fac57303e911ce087830f1f161cf213cc42f085a0e6207ac48701e9084e501882080e73d440398f11062e36420d8c427033f42f4131410b9cee071c7724073861e01ca04bc01f0902465408e404d850601346908019010a01b46c8404d87b20064143804d021601b40cf404d812e0514026801900da02145a08d5c812f013404b81a30f4d067e699831119a5042e04b804d102501ce1948da6809b0134142828324ba1e34039876f02160b14679812b0cee19ac8d0410b80e61dbc141828524ba121c3c682871e5e06c4085815b1d96067c3d041b180e60a1472282871e5e0a0c92e84870f1a025c232846d099a146c9af84dd061e46548d0410b85060a1492e807318de0a2479f876f0f1a4a6404b847508ca11b42cc859b1e8614ac08581c7039e3a5c77881b90376086c11b84d10a46491a039c78d05060a1404b846508da0a1c039815909a2146c9af81b1058a467c79741b1850e467c699411189ba0c3c27a407385060a1492e84870f1a013404b828702220b140a98f2f1d96067c3d087cb0f4a047c096922f0ce21ee43518072833f07340df81c91e863a5c77891550466088c0cf8e5c82230a0c142925d090e1e341438d331a22054408881cd037e07246a38d011a324554119822319ee067e805811c82230a0c142935f061e1f3a039c7a10b02131c109819f0fb101361428283002a11b414481d524ba01cc695804d0282050c0ac8c7d04d234440ff82070fa2076414e926d0fa50136142828308ea07540dc925d00e634041438d33090e1e3404b846508da1ed402681c70222351a039c289050a0b1479f847503aa06e474b852f050e3cbc01082832456025c232846d02a601cc3da810b038e3d0c088c599099a146c8cf935e8217121c14282871e5e025c3d2811f245e19c42c085990e8e042a039c153090e0a2414282c51e7e11d40ea81b91d2e025408882871e5e008400a827908da05040a1815918fa09a476581ff040e07643e887a5023e1f64335926d09fe01cc86587d28217153c7a1404d8512350404a852f050e34cc1428d2b021611cc13c876f19e6047c017866b0c7219dc346804d008e46fc0d88cf719a6060c11191848f6b0a143da82c51d2e3b2c0eb8e448f6b0a0c1428d011a22075c67947a58a363d0426e830f232d1e36010802719cd1dbe6e681472611))) (q (q (ReplayFast.packedGroup 6 0x62c0bd430b8a5a0c2a3cacf9904c51a3e076868e833f09740cf4047881e011a03bc56700ed1e4e13090d88a3b0d5428e479186222fda1d0c46b07411e3e2d5900c8f1b009c8d0478ba44a2b723c4c07d25d90a8e08482a28f0f4674413471b80461c6a3c2c50f15bd1a2e16d868a81a30344625478381a22e1a3b6c0d1192d1dae0688c208eb30344607473d81a22f6239dc0d117651ce60688c9a8e53034463c46f381a23232358c0d1193d1aae0688c668d4303446484693802a0fcc833466587be4a82331c28b12cd0a8e15192d48cb708344e84659882a407a324c26b223518f61268ac08b1f01fc9bf455d8c464b82280ca2725091386746883d1acd1086210904289af09340ff882e88eb18d492f41f5843607d2236c0d118711196050909888a3044c08a8fbc87eb168c20782e721390fce9c0881c87e33bfc70081c71d01067e209819e87b304540bc43c59036077a1e1c51726810efe00a90be86d32bf4461841315e90a2694c828785120a1c16682c31a510d5e1ba8a98866700542d885b5243d0c2e0e38bf085130a1c68d82c71a3d0a1e16582d305a23c0a142c4df00423eca141c2571429061e080841706de01a40c3426995de4212104cb2f03462eda100c0150aaa15748a441d389060a4a0e8c0212301066e2d68261209103767ab8dad1e2e0c5c6cb40c586ae0fca03bc20924a501be129840d1879013612d820d0d7900560268c5b002a0a0c14480dd00ee492c3cc83b9078a15143eb885d04be01bc32d8853018a19743b9819f07b1031605a80fd018901be06e801500ee492c0378859078a21743cc87d704be0a2414183b90a8a11d414390bd0fea06ec83187e9035a44ec35586932426080426387ae80df037400a807724960f1442e87d706161e64228842f08ea0a1c144806f0c32066c85e83fd0fea06ec2cf90630fd215ac39d419b81ba005403b924b078a217430c806f0f321f5c12f828905060ee42a2830b08a210bc32d8853016a168481287730ed61ac41df866880ef037403b83c30fad01de03b845103a2159406e801505060a241dc83c30a8a1e6440b84c9100a0f6407f8259041a135c9b6407783a2037400a847508ca0a0c14483b9078615843cc87af0e52074c13487c500ee066c42c407788ea11942b080dd002a1ca4429881705060a1417180dd0f3203f405a845106aa0dfc418883f082201da0e9c853041e03fc12c936d0d72197435084111061074606e83c310b50376228801508ea1194141828908760f7406e88170f3a0ee40ec85610e5221540e880b505060a141ec862906d22f4206ec45107b60054141828901ba1e3c26583b9078a1e0c2a287870f3e0fc41ec82870512041c968820b0d6e4724349879703a642f40d5878b20c606b43c440dd81ba0ccc1ec8259078a1f7a06ec45107b60054141828901ba0f141dc854507ea208c06e801505120a0c1dc854507ea103405a92051fe21cb41e29011098a21821fac40d0202186c96243c5802a323a06ec3f5078a03721fac015265103762ad845107b60054143828901ba42f487f83fd08da4554057859f0832418c41187df0ff61fbc26581ad013615ac3db822f04024b0435540dd820211441ed881910ae0fd4943806301ba20b2236c545050e0a2485e90ff07fa4554057859f20c6481432a865d0d4e1dcc2e387df0ff6442c3f74451802a0a0c14382890f2a0ee42a287d30786211c08084510ab6213c20c861b04be4b1442190bd0fe645548899063035a1f92228c7950786211c0808289002a0a0c3e983b908ea11944268561102e18843948843016a10341fa81d120b10fd6141828506d10f0e144801505060ee423a8465021241e439a8560802b32d400a43c187ce0ef404a852f24e60e520e8c25907b100560e880dd00290cce12e83d88617099c13682690f89089e14e8a7c80df13fc280883f18fa1f1200ac01503a220c41ee83db106a204c26284cb106606943d4401583a20374199842503a2005496b80dd106e20cc2c78619083e20b42d0806f085e101c3c880fd016a293c1e1406f80e201bc11340dd85060a1414480dd06160f0418b84e11b1d0376142828908da0fd41888db9077a367a00ac1d1002a114421281ab10260f7c203841f0f2220d4416883720c63c543f18355013609ac2d080b501fa18f44128c7d16921f04419850100de186406e463d81fa026c13580b5085e01c414e86650c7a1bcc32a8a7d0f8209a412e86a089c30ef46c443c185060a14143828907810c2e194830f061511b6141828505123c841de8f0888a30744228846d0f1e0f7c3ce8f150f262d241c38c7d0f3606843c2446d88a20744141828500d20c2c2708649077a11b2324c283050a0a246cd82c31b1d138640a8c7d16921efc0d0881e88a3107c0e884e10f2e0b9c1858283050a0a1c3c7829d08a23c02270c283050a01a418582e710320a74236cd89061e367a199c26704da1d62185c285050e0a246cc83bd1b49074662d833304960c2c0e8884d08da1e54423884f0c2e0a1c1448427217a1fcc414849381661ffa236c84f0c2e092c203841f0f2a20a442185a1016a03f403480d70a8e1f4a185c24b080e0a0c143842508461e5442388431052040405a830b20b20f1631483d88667074442683c5109e10941998621108d0f160e88795002a06ac41485bb109a) (ReplayFast.packedGroup 6 0x1d6077807508cd02461818843106e03bc23383b30c8a207c048809317d62f745ea8b690906008414986bf0d8a1b2c37c87110cda212a049c0ef08ce0ecc40f816316fa3144016801f01f2024c36a40f9877a204c073860f01f219b41528bf9091e07940ac813d23e606d20b1c487004e03bc23383b3103e0a4c35f86cb1026039c30780f902c6203c0f281b5037208cc23581591f2204f20b1c487004e0a4c36480938c9a058a048c0ef08ce0ecc322881f05360c0c4218837106210a46158bcd16b6308c4108c1d046214ac0168a6d0d7e1b1436586f90e220a94150839507220f9c1f18491092a01c40488093020a0d942c189d307da404a322c0ef08ce0ecc18188371062201c41c884f0cf2208460e864517dd213e6318b9f0c8a301a41cc2bf102e2e0c1688c448cf312140778467076619e45be91db105b007c0a491ec8cf312140738839109e1914416867917f5213e4168b829073009c14986c90cea193401480271072054c02048398f1a47ba403c0ef08ce0ecc1818837086e10e45f58bd517ae2da48ee802120d229b4168802b0d921934403430397c22e4c07784670766315418191d718de191415f88168c8b007c3229086860703bc23383b318aa2e4c00f8831184e204c07384350872207c84386bf0d923e2c3269187107205145ff81e50cf206d40dc9035002208cc238818318260c0c0878c808c8b191441c484786520f22409c83701de119c4098beb19722e7c423884d0766318a426c2d11681211e409815317d5204e4098c3f102603bc2338847076630d2423c81316ee0b4453686c90c9a2f3c00f8437087220e45fa906902c630da41cc01f00560524020467982b219e2409c1cf108e21045ea884310262da453686c50e221b2432686bf0df21b2c16880211072212e5ac852b01de10a48ee8835005a0f9c1ca82a107c6160c048809300e20d94082901b0881211e4218bdd1952073c61d484381de0ea4233483f8596209a418c0ef08ce0ed44188beb107e2f82420c0ef0766119a41fc0ef08ce20fc1d98bd4907f2da4077846707522f74168802114da1afc36486f90c9a47ec8ee8839824600ac403c807008120c60e380ef08ce0ed40d5882101de119c1da8cb902a620c241bc0ef076a119a41acbdd077a4772419c66d24e20f9a418c0ef08ce0ecc6318b41057e0b0c40b8c76905f075c0d7482d886e10e4414417182e23e42414c49f0579209e1de866d22e2458a412c18102f605b4131482382a6025a40fc81f17260b1462a481990322e4c1648c9290432e7c0e38b74903f0b2c1618b7c90371284268481985960b1c5c44817886e10e4155480f97262db45c6866d877a19b2403c53116d2051c5b64531829a054c5e543a3890a071c44643078a5614b45ee83a31799041e08383dd0aca1562118cc23077a307a077c4070c0e17fc07785e1101d03be07784070c0e17fc40c880e81df092c0778307086610d440b88d101de041c298880707ba1594106926e81df0c1c21980ef15162abc51184070c0e17fc40788cd01fe08c440c8b1e84630934133843708662c3c2b2820d0c464db411886b281df10cc18380ef0cd327140ce8aae81df03bc0b29139101d08c62198435162a02dc2d28439161203e421486a70cd208c427f850502ba2c7483889c49033156c2ed4817a22222ca409cc3f17c2073c65c440b92ae102c4a7480f860e10cc21a880d16422c5420988cc901b2024469840b119520262068419163514c61838433086a2882183c433087214c44048813101a202491b82e1060d202621a843910120bea406cc4906324782298c813087210d440782fb0a622034645481386260c34409923718bd20561c28c4c902710e421a880f05f60c34189830705c2317a408c52b0a5a31441d18c1c901f202418386cd101a322c1868c5e901b0c941898c48860f0c1c18f831318f50c1e645830719392026230843508723fd44048299101a0c7c19582e1176920364048bc506420b8464e48099012317c1958bae90130c941938bc4900f47f446448058f521f4a401c19d034623e2400ca59221101fe03d807e8ffb12242cc91f88ff7353c6c081c71ac515c62b8859c819f080c06747f981fa106c66c47f787360f4a3fac1cd03b11fce01b92268fe312fc25984788fdf067447b40198c56006203fc07f00351fb61cd911708464c0a3f5c0b5207a4a3c3ab47e994b20d3c25547e786360f223f2cd451e4e0b3c7b0446f88de128424f803b00351f8e25c83330b6602fa3b0d19f1c3d1576311855d040e159c3b047df8bfe17f4091819701f63dcc04f879d2466050a3eccfe92179172630c84f10b911f5e20f844d01c2445a33ec67d02551f5625081130f3115661068af322b5005600a85588fa7005488047d1802a22d23e7c01511b517b600a85ec8567005415945b3802a16ca3e6c01525490f3600a83cc8f9700547c347c7802a3e6a2b7c0150add1f1600a90c08f8700547f147c1802a487a3dfc01514711ef600a92108f73005491847b7802a452a3dac01521d51ebe00a91488f57005457c47a9802a40b23d3c01514891dfe00a877e8f4b00548294781802a1e023d1c01520111e8600a8fec8f3f00547c1479d802a3e0200dc015003511e600a8478878b1adc35986990d4e0f123cdc4fb114e27ac8d34799802a3e8427482b28f2f)) (q (ReplayFast.packedGroup 6 0x24f448c8925127e0ddc48249299a120ca468946798142437c3068678923f247c4bb891112ea0ddc4944bef8c2e151c2c44beba6e60762542d32700224cba141c28313f118f631e8a8497c3281c50a804714192f7e23884e90afe0fb25b4c7a516d12f765ee8ccd061e335a5eec329062234d250ec895140a097450e4bd9842637225ebc7cb07d915e62bc83ec97ab1f1c22e4bd181421fda599c54707c22ccc0264bcf979a337c0a68dc68bc318b42f040ef861e03ba5e6c14702a605446774bcb846e06da5e4d10904410bf602e82fc978b201c09f4bbb861234725dbc2370c892ed668881531be910d621a87c08423082c10881d8976714dc3d2428d88fe0a3427a4a29a67e28a2233c19708cd28a697f87a4900320045144baf8812105c439490b882a242a487c96b082221d2485c41b10e923b648489031216244447680c5121d19e633c920708f115d62ba882a92472f7c498479992461e62561c03701420af2163c2c71c2a38941658ce4859b073456142c7a6f20b4c1638ce285830b0416382cd1c092e7e13884790af612540514b939a7a05547144b8d837a024a48dc907125e07fc48d4a93802204ea3ccc79903b20844549457f893a15fa1b4c16306d12e2616882cb24352e1e2bd90b49707285c7ce4b7d871a44925bbc0790f4d2dd62bd81fa96db1884828913496d313b423c45838b06056a5add055226d1a2624184870d1238d2501c2490b62280a2b0c4890bfe15825acc05506a5160e2508582914b22f4449820311491f2666987c91b390c1e18383ec96ab062c0ad4b498c1617f42ce4b2f8b6216d42f64b1b893e481a415c26f07da10d441547e58fca2c6c69282cd1a792c6e16882d31e392c3e2d8824895fb2be468482cd1a1d2be616882d31d752bd63018af4858338341608e169173106445c4af589da15ea579c5b724e92bbe7d6909095bf2a9c502854715492b760b18b54958301d415d49eb8ba227aa529c57b07d9293e301823703ed29160188140947318ac29d4a318a1a0fcc13986310ade0fb23f5c87512a224e44b5841b0fd528be2338140905716c423c4579905615e423c486390c62b5250cc3651551285e07880e30159280e2da847893eb0e1c14449eb8bae0fb22bdc57b0aee11e24e9c3cd0805274627383ec938b20ac82249678d0246e24a1c3ed049212542bf49019492080c55248f98f9617821e7c037079d23de6838ead05a23ac2470c4fb1499236e31585dc91a7289c1c348cb927a0f7449a48c982b241321abcaa106de0d5a461c56f087122d61a98388914f0dd450740d7816a168406b48998c5622363d085da90c7080c5294861840e076242fc3cd080121760b684ec87fb16cc1fe485b8bf6182c293485983420e9a42bc331115e0f7c4de45c18b8617047b448558332068c4c0485382f608e40c0484f833a2a72425c23322f9024e04981d884630acc11848499c4a3d8c0e38e9e908712540dc48419eda172c24e84d28fc7004c00884ad0fc520e62d98402906f06640d189a8860f16cc183483584de0ccc1f6409381260f841ef8a3090630fb42ed8848905f02e400d48218b3a15b40dc481f87b6282a1e7c3cf21cd2066138809f01f5205e2b1927a817702ec7d38404902b1884082803f17910e8615a83a12399204e1198fb8902318bc86242ef886209ac1ef809b05de42ea407c487253d20360e0882e900f00d401880fa8fe707fc35e47d589961c023d1c05b01f51e66491890103b2081c482407580ea1fca3b3c0750fa91bde03a87988dab01d487642b180ea0ac233cc0752359191603a92188c2701d48e5460f80ea4cda303c075237917fe03a91748b0701d47b8453b80ea491a298c0752471125603a853a892301d44fa448f80ea1d9a233c075207d117603a9006887301d43d1443780ea3e8221ac0751f9910ce03a8f94885301d47c943ed80ea184a07dc07501f50e5605985a301ad0c1e03a91bd20fd08c62b7859c83b701d43f982b882c7238440640f984ba2b8a077cfc71f7d039e235846309a1024e50c83dd142d024624c845c80eb01d40488b930116324a048c0e701262e4c5f080ef012232cc0a988470dee2eec18791d5190103be1708c5481cf476421984390f16324a049c2bf102e476440c8c6e80eb024c5b4809101de119c07c848501ce21045be8027210e1b143a383a9171a01d444340e781de119c07383b316f9039e14580e681f303bc23383b5173d039e1618838812703e4049809101de119c1da83b317d62284631409381de119c1d9843708660244073823102c6076407c830703b6024c0ac891107ba2432049c09107da1214049839487db2f545e5802122f629b20edc531049610dc048816303b203bc23383a90b0610e4091906905c60d540ed81531069076e04880ef086610dc21a8a2f1462076c44c439595862fe2183c4330a8a03bc23386070bfe10d48f2430385c6127c26742a588c6133a0b1c58101f202442cc8303003e21040b18485054a20442a787550cea054c08f41638122058c631430381f202445f58307128621045ea4231886610e4118878b086610e491b88148463039c07c82310b321604048802106062fac1839004860703e4152c09102c508c60488433086e285c50c83dd03b1058e0a98ac281f310cc21c82bf05960b4c40b838518d1024e00f81492285) (ReplayFast.packedGroup 6 0x250e305860307e612ec29c857a86f7346c75f8d110c76134c47982c51965012e0a58a1720320fcc4a1837b0916012c4a282e10a4614948e986790da5251642d912921be1b4c8e183b707660eb46768fcb080225744a28edc9287285c7ce83f31a0e1e6425d84af1eda07cc2bb87a508f2180c62c8539957601b21bdc14b142e3e748b2837b10761b4c05081f9163606e426984890a72148c29288f3123f2efc64682d10caf39bc6f581c71d8914e657e88f286f7052c50b916520320fcc15f837b0c5a1f0c32b852305be0fb448f8bcf0a72027c0f9803b0c8a1efc89c45398afe210c29c85ff179a32345a08e3b1cde3af441f921a923f18b48dc83af0752176a48ccd75092d195e3168cf712c23e7c91f437b895e12ec0a58a171f3a459480c83f306f60d54291852506fe0b7c32b8bcf19da246404f8f6d03e62e7c01d86030aee316455d801a9233158425784bb07e6210c0de82631056180c2bf89431a16361a32bc1f90cf246e434089db12322f6448f82630cae2b8c75683251d650dee0a58cf712c20dec285923e86f733dc0a58961142e3e74293837b204e285c5b5867f12b230221bdccf706f648fa685cb0f02ee09125d9c16d08f121be275817700e5195e484892710de255c32b8950814712e41f984ad0c6230c442d8527206a028c5d9859c982718c41f987b10b3a14ec3e88d0b0279138e035863107e6146c2ff84e30f812bb66408c131a11138e0358593197e138c72c8aed08e63b4a68dc2bf26f60b8475f8bab168237d247ec93d033a23f255dc05502de13b247acabb11e90e761f988c707a20e748f8847902d241c268cc15102ae3392685c16910890f5e88483d6929314343e9492fa0aa21020cac195125e241c10689489a0f1e6411480930da6083c1059277032933de1468b6b148d0aae7f582aa99e707345e74cef92ea24e4106891092c3343c75d84551be125661b2896107ba2562676c95112aa48fc4a681050d9d1dde25783f3097640d45cf882b0eed2576959895c99230cac6bb4bed9d9e3b7c500c3131db90c165f6811c851b0c147618a011d75025e6488c8d051a025c6f547f58b0a1fd24a3c92f034e251a66ccb411d59323e6478e72879f0f3c1a9414181424424903814099a73ce41de8f5a997f045437b443587e618c483185730b3a455429b8434997318c40508ab9075e15c2624c6030ada2da2534ca69189132160159144916b0b7c45a4bcf921a07641ee89108423127c560419584222a941078a0482e705cc0ca4bcd9b8e337c6428dd697572ed45d581571769052e5e78bcd029532d629884789967127c7654caf89164132654c517195132ae2bd882a995302040ca47db8fb611e2422c4a1108932860519034993f12242674c9d89ca13a421b4c9b94b20b8a05fc23d017d0f5e66d83d6992f44241e88cdb0752412c1eb4c93839e3aba648ceeb1bf2071c0dc8e7a895301ac3d88b490951323e77081c71be1323666f8d15038e210c67c4c8b9efe336c84c4c859bda20fc6f944a9821614ec42143d19f4a3dfc1e883d30952336a640c2d10586342a5d5c15119cd231e114813b14b204f405292068ef32eac6ff81cb1c6117ce2f98aa704be22c22f9c25b04b2231a28ec7790a3a17ca4e4c37113912aee1b78aba8be717cc79583231b2531f60b4857a98f7359c0e38d9698f3383c79681c71d1931de6e28d6d1abd31ce30387f098df3c7c0e38e8698d3145c9b444059f520d3a1e6c3cd0809319e2d9840095eb182c57a46af82f61abc0c049d1a056098a271c4e313a12c26584837906ca2c2a631c37106b628aa534c36f14d1317e8b7927e838b07140e78dde963b2c747b24c5b8a7628ba357c16504c50d2e1a6834b224a038c07886ae98b340ac0dd4c55944a0de45114c51883e02fa58ecf47062e36ca529c27114a504e60b4813896132c241b38b1c989b0d44625c60b0c0a150c3de42a588d60a92471c39f07f9235e46b836511c531264a9837912a12fce88c87b4827304e423c4685821e1a145f943a188d60e8241ac63110693116165918684030fcc1004bcb81e6210a40ac3751029202620b88088b93103c2e447d3a2a61f4a3e7c4610f9d114622887ca9433106c50c47af87e61eba3c0c3f30f0114fe29f8bca987f009c8434c1186ce420a3c4c09d0f112d761f9847888cf048c233400f821a003a309c2730c2511ce23f84728a27185c2894a1984ae434a3dfc1170f7d23d650c8aae892f304447a431d892e3c9c6df831d1ec10c16182831b16b90c1676b83051dbd2da61f98b6896572cac5594c3d9e4e3c6418f8f2498773f3c0bd4c398332068c4d1469183462a621cbc1cf038a37920d7c3970d2206ba61bc9a90d9e26c261acd3b02a6389a5adcb5b09a530ae6158c35041a08444aa4c359262083c5594c2b9212084450347e38c62148c3f183ec984f05ec815817498472b7c54f88b10e122a9a610cd0f02a637c260fcdf116823aea1a4c61706911f1697e87c4907310141d28838818b26044fc8a0d141e03145044901920207fc9a94c1d841a080c5254c1385963ada607c16b0491301e130817497ff254448a893097f737a40a98d0697f30c3c76a4bf79566151c55a4bbd977a0c941938bc0977b32ec1948bbc97eb18c42ce494582c6243a436c90710da25142f5892e97e3242412d89569233))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22ca45bcad1116e22fa44dc89b1441287e51183dd143d226e20484171135307655a81a71649304e0d393608bcb21d443c83dd10e100c67bf85e500612cb61b8835b16592b46208841b15a122de20788b692bb488c4ae4ba9824a2ea44bd4bf9834e22ca54cc12f15312fc609787b493ab12ac1a789d4979f1ed40a1457b8af6088211ac23504c52c3e3c0818d01d62c3a4e2d0fd13892f360f4823707d92ece03f8350975731bc7044b9f84de06d25c6c167050527164e283c296b3340474582c51d2d2d3e3478c049687056440d4b3f866226342a38986966b41fc1dc468f944e1a3a590d07d00fa020415b468f8d1e12ac22f92829637349c0e38cfa96131f3486f4afd964210445a74afb829a051c672434ba2fa0d2a572c0491682462a01dc03b00352b2659a917c9533062c3da495d92ba0dc457d4a739ffa064a4e2c4fb1fad251e4e2894694e3289c7d485e482630454098818b1185287650781a7147527ee51289ef834e281a4edca1b034e2812062c0c5140d22564fd8a05049e22524ead0911f4a3012434c24d10d127266118a048af715ec4a249c5834a068c551468f944e12ac3c09037031918f6584836f13910a0e349818c847f1a4c7c8422585a20b2c742421383ce07a411f868f01f504ee1418225042618f2018ca590276275401883528507084c141822492c3281c459825314f522a612688a892bb488c7bd8ae4921f2ebc48749599532069c57249459f2e08823bcd20b0ef107160e28e7e8f3f382472081491a3d08fe07d823f03750fc63cf81fa872f49b47d282208387070c1f841c5838a4daa0e1c3971c66070c75448d591ae0d9c46a44f598aa0dc459f4291852213d24a1d0171a4a0cac66449359206219c127890491d323a456d492f80d221aa48fc1090c6a113248dc86303b2283c10389f08fb7188476d449189222ecc3ed49199f9e45a2488c7a10bb9241e53881ff159101ee03a80fb03b601ec00d486390c607fc1068a7280771e7401d490182b6012a47cc57b1ed921be480886e91e72acc60e8a068f47015c3d1486f83b227bc1038a048fb712443ed486d856a0adc23491b090a30fcc47c48418f963f2a411caed0da734443698ebe8fdf2a640ce89b48ef30cf407d477789ba208a3a2c3291a451cd60278b588def34840428d908da70b1476545f38be62872307c929198d0c6661e831906363daa148cfb7052115fe5f88930873b15fc1ce832517f115fe7618ee7061a3b5a2bac3f322fa15d4822455fa2fe2712279c95d247d138e010802719bd10d62ab855f08f10e7676083131d71025e307806c8097012c04b924b009618d404b84b9095a0fcc11885070a4e11c42238425076a44f42b9901903721e9c4ed826315890e0626284b905310ac62128262827f30e447940978096025c96b9236827b1fbc49a4097812e012c051d019142e042440c8798812f028c31d845f0096025c1c083830ed2406450b810919320ad440c84e312922bb40a588f28147012c04b838309a6127c24e90551076474c2918635014645944208c990ac206e40a588f3177e496448f810a814718d47de82b103260594071844d0e6a107c2dc409788ea012e50b91650096128404b8435014604f42919071197e304a04bc04b142e13cc04b879903f229641ce8bab027e122425d819524ba2efc0e689e2827f0e7402584a1012e1e640fc813f14b2285c27983f320aa0b8c2918525173e30ac7e7885100e50e7602584a1012e1e640fc813f14b2231c50b84f307e6341c25d82e30a4614945cf8c2b1f9e05ec2758c2f062a0ed40a88cf301b9025e50b804b09e6025c1ce44f38942122c1db83b320aa0b8442d91291f96138c0fc90b5027e3f3c4e8818089c712847d8813d1f9e14348558b44873b012c2508d1b0c76134a04bc04b073a12ec27181f9118e296436980971871138e1ce84bb0912118c02584a122ca285c7bf8fb1027a06e4008850d2156138c2928b430f1e325c83f80930afe0ee40de85d107d9138e42d92a321be098c5c6439d8096128482a839d03f2296409f82e30022148c292877700da15dc0bd904512310e7602584a1073a41548b28a1707e63dfc7d8813d05c6470c008850d20e20d542928bdf05fe01b423c8d75030217fc3038b2b04960ee42038ae3034625420fcc50d17e5025e640925d02a63422025c04b098a12e414c804b012e052c271843507e612b425c8631142e3e748b29019046211c428381b913b607e42ce8bbf092e1de44378c4916d605ea271c4c5086a246c1f984ad097232e431891652032146c11884d908e2141c0dc89db03f2138c48883db1219138e0de82630b760dec168803d200631e427987450cea0474254cddb038238421bdc37b039a070466e437b9a0a06fc6754097809612b43188a171f3a052c04b8ebf1dc64dec6fa8bbf0a46138c254409782960fcc02584ad097210d42628631142e3e748b290190a3608c426c84710a0e06e429389db06aa07e448f890710da025a0fcc6f70ab629ba025c1f90916012c3cc8f6d125e0b8442d404b83f2122c025814b142e3e7468d8df5107621045df83b70372042a0fcc04b0296285c7ce83f30a360dec3cc809f1eda07cc0fc8577093a06ec62c8943032a210424489450076033492e87bf00362efc0e68e6b00aa3ca47288f53030a11ca4a2cfcf0575) (ReplayFast.packedGroup 6 0x2542204c40908152086701882091572c8489248979a9e054c663483d9a2a071c67c4213892a084a40dc82f20651f9e2fd81e910851a2e871875e8c0f258430388ab049a225a303c24f04b227f22e1c29907710e660f8815a868b09cc63c8b210c0e0f42164c1591035047e60084d4808b121400f81cd02aa047a006cd05001a022c751400d859238e46f3800d0cd61e343f3400d8b863a6c1a28de71d5612041648e39028e3e2c33b86f9237e3a643458bfd06723a3c729802709be01140b08d6f001200347fa82df074e0fa4436845b07760e6475283f714463aa22e1ceab0b860c3c3f3c6cd1d1d170e1648e391bce051c3668e8f0792325c68240ef890203bc3c643459a0a0b2471c86cd1d1e3aac01583451d320b143f343459bce0b2471c86cd1d1e1e343378fb5030a394c755848117fa3a6c0d0811085930b246b780851a090b2668282c9068a170c74c47e79bce054c22a45c3805a379c0a98eab08ab12048bc43458592379c0a9834505be0b747518e8f0fce3aaa1a2c03908aa128415d834502b2170a164c455057e0b2474c883d02b20d1652c8345094a05dc7c8483d85923a6401c84a1057e0aec22a85c39f5a05dc5a742c9858a0b2474786cd1d4511567558e831bce120422a8e8f0d9a0ecc7518d051d52147c00f81530b860c7c7e444559a0a3a9c6f38153107a115264bc2d11d4d20f641e830f1ade2dac74d4c9387ee3ea212dc25b04be0974482425b90ce096c43549118bf6251246fc9f9223e28322d4c5a9218512d61ec862b096a130448847818f0219fa21ec5fb0879174e1ec88de8b9b174c2e685ff196932366f7830f1bf1300682a8900860b1204182481b8916206a586c42f085a2c32390c721052923460118c0123a10f3e07883ce805f00bc4684213842606e2640c681228206d263cd0fd232531be0668b9b05960b4478083171b11112e225844d0c6a0e1a62ac2e718212f0e5e1862525592f0e4b9861f12e92ec65e191ab1761153e242811b0ce21d1c2a7915f0a563a7260cc17b158a05ac13148e591ca3dba5eecf1d1e1a0c4c78d47e1864a1f82472c8e525923c9a549cff91ec126de08487a691cb0c9c1928dbe8c9f127c16f864e917f166c29284d48faf107c1cd87d7089a180c9544885910a0674459484f909e26da133c26b04ce2922180ca7115260c0245bc8b7117d0fee57a81fa84cb0fec14c402f84ca2392007c02f001d2e26662883d1a052bee57d9316947f16b431785dc912b2254454ca3f04b222a244dd25d1712226a4b1c9631c112e6e5ee8c5496e330ac5ff48db8b5a236a344c68920052d1e0898a758072006a51fd371116108f611e81b4946b45a414448a39832228a511c32501e925260ff820d14e9218643089f291cf34fc67281c719fd232e024806b23220b44465489b9a02497458d889b038e0b0c4f147f59ba206146e543f980e635d406e87f5185d0bf61fc82fc91bf0efc46d48cb96e22e6c1858b649183058c64a40bf817e20623cad1410f2922b66818ce9038e352a451c8a3082e28fa44dc8ad19c5141e44d8506817f016c05f48ad99fa071c697481f903e281244ed02b2336309a3b7c95507be25322bbc0e904c6092408a816b0f390da61b48b5111820f7c5a391f71675141e44e8a350822288a132c43b11be2342062c2650c5a0fcc26287c30bba176c05480ab018a457404b84c922ba02ac054822103ca07a44a489eb09761e940d988ac818b1324132862d07e61f0c2ed83a90bba109405580a9080e092c26281fd072e0884138809709761ee44f585270aee07b41aa837f100a18b43c7819b02f62b2424b8073185e037406281c70ede232a132c26522ba31bc13180ab0152025c815426587e6131447384c9095e12ec283826505c5239e2628c6f07e602a4055826304de025c2648263095e12ec291852511ce05b40bd482b82da05e2309c82b0c89141e17180ab09920884257885b0a0e25142fe8a59026e1dfc11f801b00b6184a132c22110b644a44a2854314b2099409b84790f0a006a637c4c9015602a4262822104e2025c0c048eda156098a283c4bb095e216c29386410a0e4b8c64d8944818b23b40d180c4943f287c0ec48b991724d5a5ddcbbb1a4931566928d1d062e33224b3d10912cd2e7e09690fc90872e7c4214a45a0e229140c74c219d8a071c7374c099b8235ac0e38d5c977f3464610490b833226c2473c26319560882465c8cb1811237669f80851b6d119e2338142919b0414507480992162efc43d41639012058c46688e7081e2372465cae3119531266a180851b79306620a841b11392efe20b897690ab21545df4985940e06744c24bdf90520b8a53fc1bb037928863e68a7e9013202451045b18b62342a5dbc5f9176d05ce03c81728f9f0fcc3e74839822e006a3efc1130fbd1f8e2d9883889cb13945ef441381da1f8a06bc41301ad2cce1068b3285830b0492d4bb78c0a2eda5b6c3e116d9235e25b8478855b0ab45d945418a82306246ac8d706f2235261cd25101e2449a202c4051951306634987a91f212d366fd83c91d89072e61c8c19039607346fe48e591ca10445a6478185be0d4a152d04d054a1e0261ed04d029530e660c8c931be1308e66c8de891bf105c20488de95fb26348a8833095a301a44404a21a68e2bf24f2c06d00a2013c21948bf93ca)) (q (ReplayFast.packedGroup 6 0x253c84f86a70d6609dc0fe859c84ab03b410484c504aa00f41f9850d022b15cc41a8631022a190488a8384822b12e41f984ad0c62143429d85b3098a289c87e8a71068a045212ac043034600f4104850d01da12b4522816514f612e41f98169146216cc55687c10a7a1f445258cbf044e49b45fa8aab03fa09545034227844e2ad40d18956844f03b401e83f30412143425c84ad0f8e28c451c8169148903b64aa81a3156500f6076835d007a125c264888501fe089c334810919321c7c225844d080e261410685470691089e4428497099202bc1ae803d07e6180404683e1044e113430485630cb62612113c497099202bc1ae803d1666261201ec885044e0a6c30680af01fa26941ae851b092e051413686690c420f8489a837516ae1cbc395803d0dae1ba416a8a7d01ea2aa47128e2f06721d82136c0fd06ba18d44ca8c99155a11343ba8984844f183405780fd06ba125c300808d0a0a158c2fd852706aa089c55580a10afa0f4c13686690752451a136c8f324f5089e21784970c0202342fd852706aa158c30680af134a09b41ae86110cd2265464c871f155a113455485a10c2e089a308c49706ba18340578601011a17ec2b183f316da15149618ab501861e3c4c28a7b00de2ab2282c60d015e26941ae83f3092e18040468609089a185c282866907c244d4397875d21be2aac8878bf7140d1416021826d0c6a265486f871f0a4e0fb45868aab15520d542cf8565044f141486682268c1b132424b435d8c020d72304c0430c5a2f5a300c0ed098e125a2d3c13f0ab616ac2d38b348a6b0ce443643eb82120e32186d25f0c790ab61568f49061a3d92176c48b093e0b74268428f800a206a139c165050509be1308a3e8483059412080eb0d15065e2869254809312042ef40438092182430886010c1a010c1db83b310620602035c90104d101263c38043009209bc13982ed0a3601ac0bd815d22fa2ec40cb8bc117424dd45d2406b80d64574021828f00910bb6035804322ba0124139898d051f0a3c0cb832905da33040e38be685db4574614428f974e2e840e38bc6832f01243c380f5010a2d92035c787008601240cb826f04e60ed429a806b17c61e34243866b0cde3e2c7c68fb5177a0f2415f8cbb07d630548be8c8301120bb464a406b809214d43c38197064e03d40358b6505a20a3a29ac0430a69206e8b9916a8fdf1284650434d80fe0d323f3c085011636d23f0c5250a4615822fbc1a3230d10fe1ee843e8b9b00b424c814d238d15461c280c5071109f64d98199127d09ee23e855120de09ea048c27d0121048624087030cea04821ecc01f02a6047218dc3d910350ab618d87e08027004c15642ab88d60aaa2a0c60b0fcd0f3e30583ce8923062c54240b98172303a1f7c609176d05ce288817286af051461e413184e604c2148c47f0521045e08b85408557118c4714139893e0aaa08ac11502710cde6a783c91ae109ae10d8b78827f156c8594107883e41e2061c4bd04de09840cd885110561732057c10712ee02bc550826b19322a9a057c357205226f409f8aeb066e0fcc31087ef015e2a9c4588069256902be31688b1097a12c420b8069018602bc0598a7904c212421abc9bd027e2bac1aa92a3154e0d5c135c13f137a131c08390290c2e26f43f789b5153e103c2d0842d0c6a268c136925f0e3e0d5454d850520e60b9c37586ef0e2a09ac2fb83ef149215941c78fa5109d041e0838883137526d64de89838c6a2652441c19d130606744de813f1106131c4df4883833a220c64c89c09107040c0ce87ef0a8e220c20d89b48693097431183490ead26d612e8623041a456c1a4c3490d6e17bc9674995883e4102083c337027e26f44bb8aeb205208344de819d020e27049518355110617ac4da4107833a08343148547009a041c8e486b7109e26e43ae8547147a26542b3858892ef04fc26389bc84d709ac30b85670bed2466050809691af130c46b425b84b624fc48b825910f5129e6b28479026b04d40dc43d587aa0f4c25382b891972a841bc8aa28c4f232c313861d1649232e5588619156923065588b23040e298a457c181180e05ea2efc15522f116a60df800c889b272c0ce8ab4832341c40c884b1028509c628885a8828f289c7f7882882233f3c84a40f795ea42d2079c04313c903b68bb8b52808703b4021918a81cb2b14036404381ca1804079844d1f1e03b402487870086184407b860d16820afc5b583871f9e0d4c969916881e701ac076918b032e051c8ae804904e203cc2c088cb168103ce088804301e6183413981c307520f520e1c4db115e0f741984111822209c430486110c021834418411184e20444021915d038609cc4c6411181da012413980430222462c30082710c12177c26d8987082a03d2088c145008609cc13440ed81ca18043668f8f008609c430480ed075a0ecc20086090c2203dc3008b6b0cfe18f42ed88c080871e1c13886110c02149c366804923161a248d9866b0cde3e2c7da8b6b0a36065c021811100da014c8f58c168087065c643806d0086014c6068185247909c6138859922c909c648c916504e2380c0cb81230c1a251248cc9f7076e01240a2806b12ee0b4416180f30c1a0ebc1ea891916fd27de1db8145057e2b924bbc3b715c925860ec89f7040e2852205c13511f110262048977081e) (ReplayFast.packedGroup 6 0x3f2c247843481d7010c0c58766818f106408090d71fe6031a06dc02d03a1036602187a302e9033e1f987a68133159c5f7407782ca05e201ec03d022a01dc2dd809913f501de01e811501da01dc60e835d13f60d1406c821f15660ddc0678a7a81b303b403b821f007a045460e81a706ba0d144fd8b2306ee033c546403d80ee03b401e83f302b23ef47ce816700fa006a067c03d013216ec076816500ee033c24487fd02b22c3a067c09901b600f42dd8165144e033c07585fd0c4e097c0c1817b00c603f406b80d9061a04a206cc03d0132036c51380d9071104a673386851e9503ae28883c31fd2306206cc5fd20be036206dc5bb17ee069c16a40d98b76189c12f80fd01ae265455681a7162d033e857803c813300f406c834301b20fa4067809900ee00f41f9860714f62a3c07f862326da069c35b8a8d0eba1434951860908a20d5426485630b122a1c2a288171f96109454540d981322a441138c1c813301dc1a4809901b20f5c263834481b303641ae8a4a81b301dc01e83f301da0d7453283450a1a182426484bd02b2158c32d8a5b18f21f3c1ef8b0914c1033e0fe80ec813307541f480fd013207fc47940998166094c24a81ad007a060c04c86b90d660f1437886a701b208b47e9822f02ba1a142f785f1144e07740918fbd031e06344e280eb019e069c10440cf962e2c2c55f863d066902660d680b304a6125487d8077007a0fcc22680db0132141435686f1019e04a4986936f0fe64db42f48615163e2c8c58981dd09920a8c0918c79097a1f3c33c412980ee051401e83f303062acc555914f024643f43e78aa902521a7430f8ab1099212f48c98b08825313fc28181a90cf604a2067c043035a43ec03b803d07e6179c2f7859f0b4a09dc0ee8ab3155a2aac09187cf019e143431684bd0af1033e01e812321fa2aa403b814503062ac4608920d05ca4aac15f80cf070e113c5574505835a43ec12980b3007a08b47e9822f02ba179c2f7827703ba2ab45558123031e182c8644495835a00f40c1869b0d2e1a5437886a90d6608b47e9822f02ba1a142f385f1144e09dc5548c1100e22ac419a850d06aa4a8a226d23503be2acc2f4930c87d303b410f8076869301dc1a48b27043e03b21ebc077043603b21a4cab501fe094c0598623041a09dc35b86b30d321a9c1a48a6706bb01dc10c80ec869300f40d6914f045a048c0ae8fbd18390d1652581a714c508266088aa8840b04b452081670f8905063fb8a70822b2fe446740ed81da01dc01e815b025e0454838816704d9045603c8189215903b608a8a1700ee00f41f9814101da064a0a0c11500ee00f40ad806d0f2d045608a8077028a00f47be8167047e29040a08197070e410415f84cb05c20ed492b8c1d040a2d3410482d5a48a2892104c9ef034e2fda102c8c1034e23ca0a0c077007a059c11f8141099604547be925f0c7a144428a801120320fcc0bd84c31fd228845ef83b707661f8c90481631dba389c7af8f67039a287a0a0c03d02ce256434792370511045601e8a2702ce0fcc03b90fd01db04bc00d40b797e21f4a03bc20901da160405b822100ed02de1028115016e00f40a083850c81050601e90fd0a1a446407682d5040a045434880b7184a01dc0fe81a3020a20541ba86cf05360504555407780ee0b561028115016e03b42c0895112820f841ba8b71007a14342bf87930c0d081605b803d01da16042fd834912a20b54102834507ba253486f8f7f04422e0a1a4c1a301da160403b82210bf618b455a80b7184a03b42c0834907c22cac3488a3d21d22ab450388f517ee1c2445943498c5a2ad41a480b7184a03b44599301140d0d260fe8076868b18b44914077816e309407681a305aa292c03b8691022a17ec05b80ed0b0200f41a28b2b21be285c7bf8f9c868b03b42c082051a220d14045834881f3106407c43498246045431685fb016e03b47bf8349184a16040d18a4b21be2aac5959133160629aa1a4c95112ae041486f894d07ba262c5ff85bf1dc50d161a2890085df07e41104115808600f428680ed0b020fcc25d84af022a1f3c4808479092a15ea08ac03d0c820dfc28682e105be0d5425784bb057e146c177835d069204547718d111d7e008414884d909ba47047694115822a03b21a4c0ed0b0230ac1a4435d8a1a0fcc88483d7148a05a43e64349816e03b42c08b2b0206068c4a886cf12990bbe021803d0a1a12bc25d864101da16041f982ef0bfe11e40b48a4503da123c3f042ef807a1904170837f0aa202de01e8635016e0e0c32040b78e3e00f40768581016e0b5491b9193040a1a44177834581da160416a822085df2bb45da42d583f200f2136c3f30035095603e8079003502de05b8927044f010c01e850d215603c40718165012e05ea05bc0b71306253a08ac581185502de111894b00e200f44988103128203b42c080b7022a081448e82ef129a04242258407232646e41c792df0e3a181c35d936c822b00f41f482231296250431a850d01da16041f991d31076464c08a84d314a6326480a4115807a18d428680ed0b02122c08a857d0ede253414e8e1701ea3c1208ac04307d2088c1f68c990b7103b601e83f301da082428684c5022a010c11382551262187408180ed041212b425c8631007a14341f98a4502ba32fc0b481650fa228c449385b304a2))) (q (q (ReplayFast.packedGroup 6 0xeb480c8400812b0f5415b4005862600f2001c489045e11e2000c0030002001404a86a1196200f41878c7f1f9e193a000c005000231b2001c0050006314c24680d082332bbc5a740d1800a000463686a118a60b6c14c4005800a025400180d10292015402980ab0242074c5e98b7b185a311c60586e3003e05543438675203a046411181bf22aa306a068c005012a01b404a8003009e01540288819045a380c1d781e10762074c62780d118350786218842d085e10ac1ff8b2916761c7c570400580060ebc00240238912127c8d24005800a0afc1688b8b000202540018b810292004402a805322d22e145b78fa504fe380c36f802316e505260368094800b0524217842b00090526217842b17b62d9c01082d107c610b4217870d0e221be4362839108ae0a4a002c6c1187d00060008cb105d62e62000c0050002314c1758b7a800310740008003076a0ebc652400b8902007c0a4811c800b000c00083ab04f1000600183b7000a00046294005800210bc21580050df61c3c005831107c5002e36682eb0f0500160008003086210b421783930722002c22d82a70da21c442cf82cb076e2dea000c431085a10bc19382c300020e4c1c8800503c10006218842f0df6190c31f86c5053e0a842298000864f116435f86cb064d1166216842f08b20e4c1c8800508ae0a4c1628b9088b31bec31f83278b062e420f0c00b08ae0784150427999460bac5c540238c86008a068c6e10045025604a80d1007904063eb85fb0201034613c80d106520c9c65e42e9857e48da080c5f902010a562448525031e089c2694279812a000c1db8c5701a23174195803c82430edc00140d1800603441db8bac81a32ee4217842b01a20f8c38886c5187e2e8a068c295177102561da8002804714bc04a82788007000c366812100461164010857f01a215fc1748cac804715fc62e812118ae11b4623802316d62eb222cc45916f511b618986f488b3048422c8b9485d30ba46584459973215fc174802716cd0ba624182e8883b0c9401e42e9864a1c8420e41d380aa014c2f34121875215fc0e98c5d189e14ac94486f90e9e0484619877d17a5048609081d30afe313c94486fd0dba05dc605827f09ed074e09082e91722008465881d316d631fa1f2c3390c9e0bf41c2844700e90ba62bf80d1173216942bf80d102422dac5c24121804604845d640d1885e10ac068429585a22d8a0e9c2e90db64a5a090c0231772008c2bf842f08562d8c068ca6d05a21b02001c12100060ecc0684003824215fc39c80230e76000c1d486f2800710b4944800316d61ca2090c57f0e721db409080d1064a107439186c5101e1cf2090c48b05320afc218842f08560b74350878324fa1aaa011c0230afe1ce40e9876d0e7a048437985e90e4e1c8c39286750e861d4c38d91990af611b43ac88130ed5074e011857f0e721a8423e81d301a2009419482950d8a1c44217842b07c60b443c141d382420e943794121824203440e983b30ed9074e1959214824300942ff402383a61414366857f17a611640e98601188e00f40118c4f0656315c0318c9302f5008e01192890e061bec09086750e1e071c0e781cd14be306c6198c2d028a0fbc2a08c5307ca160445f84d50a4604521f2c42f08560f92300c1d3062e00f22ffc3290e990bae218842f08560b2c93e41d383a6317422c923683a711642bf8483004a32c41758c8903a631d42ff8b99194e0b4482d41d38afe10bc21582c30d82074a2ffc431085a127c19c8b99056a0b441cd8ae888b311641708c5d004a0b7c63a82bf0afe074c35f86cb0c01116617084588bd30cac20e4459857e10c421782df08b2314c5bd8c43005a0a8436887110b3f10bc21583e288b30b7c2bf847d057e10b421580250bd20ca42cf87910d8a1c8c22c8c650bfe10741be8c7107ee2c5222cc2bf004a167c3618fb50d7e1b2c2bf847d0f220ca42f48431085e0a7c2c18459170a3ecc3bd85bb172a17fc1be8b308c03160c5cc45ff886210b42178b0507362c1a2f4c2bf0afe009482d8ca70b3e1afc36585e905be31aa2f4c5831715179e605827f188d0c461658b7a85d70c4417586db210116e64018939033226b22d2c30f007915fe2bf8be88b3f11fc8db4583886210bc01682c5054115fe2bf8c61173a054c4268cb685d30c3c174457f8d9a1ac22bdc5bd074515862b08ae68af3344c6878323198d158615f82e1066f0cdc97785611ae2353c4268cc68ac3021449443479bd60ca46fc4337866e021468483c919bd0aee15d834704591546039803c8a7b03f406b4531862a00f2282c32900790d7630c912e868b0d141ae4503890211f46fd404380862462272c0430fc106460218190892b010c3d142138086084a247c0430b0511760218bcc88a3010c5e2444f8086184a04bc043012d1136021877880f7010c03d42118086084221cc043197d10de0218c9c8867010c62d4429808631ca1f6c04317a90fa602184e487af010c4f543c580862b021e1c0430ac10c1e021830686bb010c51743498086230a1a2c043100d076e02181da80eb010c03a430d80861b5216ac0430c8908be02185fe845b010c37f4227808614c2104c04313850776021845c8353010c21c418f808610da0c6c043086504a60218428822b010c1f640fb808603ea080d11707361cfa076c04307e6) (ReplayFast.packedGroup 6 0x38404f848f006a03c4250811307c61ebc2d8817107ff155c13187ab02f105c607480e1013e123c07887af0b6206f400d87ab04c602dc7be814719321e84061819705c500160f58a9501d2038404f848f028a00d407884a1022606e470181b508c605c41a282bf0f4e05941f1814700aa00f40028b4107d234246898d0d05c20c2468743e9857e0fa40168ecd1d6e3b1c04582e107662802002cdf91bde0ab400283b31bed0fa68bc84850a063baa0b8d0e102e21e9a19bcaed066d0f8e0a2856087ab0eec28c80851ac6071c6a743bb907a337a1d5c48901d615541168f908203107c080439988d211841a2401587e60e64521862b09960eac51984650ae2127c347843700290eae1cc8a43113e132c08183d513e6056c09183ab22660eec34b86950a2e289c35486b30f2605744ff88eb01664aec13b43ab94220f544f983ab144e05a410381d90732290c260813087570f544f983ab1422081c17581d8877728ac1dd8a1b16420d8414e83871d910f5609683b1a49e43c452081f30c16059416a43ab9476041462f83ab14862894508889f082e18a403484410e5a40647f891f5215227fa1d5cc5f14760e640ec8a11113e42dc07c89ff040e059452089f287330e6451d82eb113e289404085172156289c4ff83a382ba28621ccc89f219e087c1d18399216e27fa1d1c43b09e90e66508825d0832187486b872b0e5a0a9c3748751144e28ac03883990b8e15145a48a1721550e662f885a1066a28dc172880a87272d2405b4227844e0d121c8c62b0f1d0d0660280eb169d02561a08094836310244a781b112e10da608a823705a90d2e0e685a8868b134c02784cc860344941a541f98b7a3bda0bacfcb0a6216ac7d4411f892a08fa001c1f9009e000c11887988007000c31685250bf217ec02782310a1a0fcc0fc8a171f3a42ac131811f02762fec24588f71845047e2509055108a3dfc0b4816505c611e40da83b7075a150a001c641046214341f9811f095e0b841bf817509f6059c0b4800300da0fe401e411f809e1904118850d07e6285c7ce9071215612845288167015a04241c2806d023e474c5a2801b0f1e00e409b8300823f122408f4175a0e205d40bd42318a1a0fcc31884ad097230c40a4836904620d1429d84e902f50da61f9850d0b2a20d41f68c3102922d121a2c4b9095a013c2868a4508721ec40b48a30867f038c5bb433d89022342199c2cb0cd90c9e5c68b4a863b0fcc22f846908150a560278294862702cc188c7ff00790c3e278803c860b14fc99a8344804b0094010802719850c06180803085fb3d942df8f6685d73c54265838685630f74851423b8c5a031414b888c84730fcc510849f161108966848d1312524a720d8c41512d50526027814882eb038c0788096829303cc29184b9095a18c41f982311f9e240484a8433029205a41998a6e82df3f3c15c40c387660edc2ed40a5a6264d62027c04f0079024e637855080f734041128b58809f013c07984c9097a0a6402781590472131c57584b102f60ed4052807b0aa213ac27d80ab0152113203dc4b1097a013c0c084c715d608e40ac84c905320ed4052817b00f60e1427d8447012631bc05781650561024e38081db0022214c628407b896212f40278181098e2bac11c815909920a641da80a50a4a08ec344817b028a0fcc38f90fd02de180c03d8c2f173603741e79161023a19cc3638a6d0752051426484bd05320ed4344811d0ce21d1c258823b07e6146c0d880ab0b76030c24a817509b20c141d18e8c80f7157c03d8093113602ba0b7c3f30c1204542d98426814b05ec42d9129254629344708c19192643f40b7407b8a6a193c19c80a5070a0bf4223807a855b32346f54239897a132414c804f02b21324156851d062a149405480ab20820e1419e80fb02f6060411c8ac8855b03cc027c04f120108ee1f9884303d2113a0c8cccd011234c20b7d04509d6309c2a14053855a2f72027c053009e131c25e84c922da05140b78299066d05be02984c709920486437812d015d034618e803c80c33e944098fac80a7013c26384bd099245b425883f32032285c029801b00c20fcc029801b009e034414483b70766210460c40d18a46149425e84b107e605ec60c8bcf02de1f2c5294061a12212ac5108785067205bc0304053898e12f4264916d2032013c1f98011025e04cc01a8039136e014c9be8aed076e0eb41d9884107a6024c0c0889d0f2a0da4090405387e6131c25e84c922da00444db8039026604bc02781230962051448d818102f622741ba824b0476064490e85250a46014c1f488af05d60ecc0688c4916a222e42ae8be512fd0bae066925d0dee1f2407ac32901e9014e28d91b90aea0eb4039805283230f841ed81d9120e46e41d683af1135013e7e7804e80a7033492e80f51a421ddc788404f80da013c029819105d6014c02a84bd07e62bd426484c722da12c407b844f0bf218b45b481b314dd0bae2638aea85b70b7491b42c391fa068c48542b7849601dc15081a526c901de03b8268854f05944c642a1926a0a84435825312490a8612c886883d307a41cc429f84c2455213fcc5f167208341ac4279867e0ad2117c3f30f4908b61f987a88003000433042238baa173c08a41e1949a00f20e9c38911c105563e3853a82931f1c21941219dd237dc0e38e7881a3)) (q (ReplayFast.packedGroup 6 0xc2889095002222ba288c90101b30afc1f686cd02f605d415f83ed03360554275804f0442148c1eb81ed009e05ec11082bf0732027c05587d301b10fb614a85cf09d5055629183f30c5a013c0aa823107da133681a890080870424021445d86e200f21f1c06909990f2e22e8680847712840ac811309160b8465783b3076e0eb411d83cb03ca08821e5c85b2252128408987b90a8611e429c8824878b122c16e83e286c709843af43538ad212641e5405780ae017c1a942bb80ea0aea19fd0190789014e31e805280f74974411807b037e26320f5c49f03d50bc616588910cd90ace07f833f215503fe2888b490a2a0aca040c95301fe25ec040897314d221dc49d806904ba4d3207fc08112e624ec31480ff049609842ae887681ff02044b9893b0c520d8c07f82f10b5616b44b6877112a612c443b4363810225cc07f855b10ee108c4b680b510ee254c49d86290ffe092c46d877081ff244c43b808112e624ec12c855501fe101c5348ae281ff24ec040897310ee09642aa86bd0d721ccc35b875d0abe155c43b8079010225cc2f190db0a8a48044b280a121923ffc4b6836301fd157e040897310ee09645e182610abb24ac05987ff12a5155e4a989130aae155449d4557922602044b986d910ee17ac49d40818aae326443b808112da107c2ae897a8103254c49d897b04ba02d4134914d0caa1a9c389804712be020428b8a272156057486a455d92a6244c034893b04ba187407e924b208201e42fe8547033a0e5447d90af1255155e06f89528aab07f410681ff00f22de449040ff81fe10348d745518ada150a29ac011026e1f12292c52526ed14be27f86250e0914966098b5e8a33069c8f1450591c205ea281cfc518fa290227bcb551481014e029803c85df08c402782ee8223013c08844eb81ca0602269c3f30b2a20d21cdc0df00790d760ea8f7e804b323c0129264844703f4034835c827f0fcc3db822281bf037c404813f10f6103c1cd8872827f037c20d841112e2037c404813f073721ac4c181a710ed04fe06f8809083624fc4c181a712f5037e09f80df0736243c275824b127203f42d587ad080e0e4403c8cef0c4609dc35b875d09a618b45148fcb022a15142b1858889d704fc06f8939080e243c2d585e109a7069c4b9439b81be21d409fc4072085037e203843b175e105c1b7813f00f204142d580df0736179443884d30aca15143ed40df8b56037c269cfcb10ee03a60d3886a81bf16ac20080df01d202b40fe813f00f204142a2898b072e21c209fc5ab027d133620d875704ba263a264c94319aa1d146a4443f87ba3d54827843e897b1e640b844a792c223a40ff820d14ed04be00d812f0fa5042e1a5810a84ab118c12a433d8b6a217218bc3170679128e2408fba8123043404843918ab60e4213cc4a304f10a7e14f91f8855711dc155431d84320c72247c113094d114e1a58c20880b0afc51a43a387e620120f8c84303e20da212ac4710a6e2e1a127d1251efe101203ec7fb0696114c6b04079966e21e4127897d12aa23f4286825500f201f43d9801a84ab42ac7c883a31259093e1278975084a093c48f8974849f21e412a892d0166093c4be82570c36123a12ac2c30f6605944bc825520e1093e59b8879127a18a4127893d0c5221e42d682610bc20764211825912de2554258c0b50ffd093e496824f0166123e3ff8954882b1054817448d8c363762242c48509023da21aec4f106b9120e7268e6523d63d2214ac523052911b648d837908bf117c23642038406266c43f81d88407264c4c08203136111b652a8a1104062b5a22fc94910c1116e0a3890088b305ec27d853088af3ea41fc445383823532087c10f1e190cde19b8170806b00d40b8444f84d2056c2508142889315cc26081a8888f180c52782d503ed10e64138dca804b0d2c647401d804a4584670801d1aa510be03f801b085e19fa18cc319152510c6250821501d602ba217c05d01f510b67bf8bf314b110ae2aa87bd031d047e1f9811f0035107630b92bd0b8d102e27886190a8e107483085210bde102a20ec5470bea17c43ad8bee88171d242e2440990fa41ea10ac4890689053e6488ede800f053c2c281d7042a1a7c352868d0c96001c46c4045890a07342c2916700890ffe3cd8c0287d30a7c3fe43e3893e0d121d5c09f03710e8657f81a715490e4e528906a82e305c468842259e2a3dd20b8c03d02e23afc7718fd11af507ae1d0904482e31b349bd40e181c21b4a0a3c0032129038615f916915d900d601e8d75148e2ff419b88971252054c1a34005800a07ac2508a5101d2038404f848f01e212243d78537006a044c0a3818b140605c41d5834482e30ffc1f1414783d6128452880e901c2027c05b848e800b07ac2508a5101d2038404f848f072612845288145014200d40f5800507c645a41a2848b066e18ea002c1eb0942294407480e1013e123c002803501e2044c3d58f91028e289c3ef85110c0a1e9c02a804f028a05c401e8c63044a0b841d980c30892228c76e4225857e0ab411288a107d105c64ed935b13e9001601a81eb01c203a42508113152a0514050809f091e00140b8916908120eec8508393068a122c19b86570f4e015442682ad007910260b881eb152a03a4070809f091e013c07884a109120eac2664171952a130c00281eb01d2) (ReplayFast.packedGroup 6 0x5dc77685d317b1049e02080091a3e02940c1849f0d1e0594090847b08c6122478f8e09003e054c1ec866b0cee04cc26a858102c212ac15c8e410052049c0ea81b706163a1a0b0c0090082347c24f80a5024238240a9813301023c7424490fd006a0c3c5d4413380820294347816707e629d463c412189a208c41a2400980123aec0ac80a50082127c87e81211a3e02140b78d8c8243347c0048ebb00b240041048e08801302940048a2702ce01040fe8b4702b5002602080a51a3e07f40ad8e09063e0f643358f8b095641a415f84c3010a177c6c68009021e48ec02080a51a3e382418f83d90cd63e2c0c1849f07e61ebc23c818909b2058472d40a5808202940fe806b1c120fcc0ad8c0502660c8c0e681c9037e3c7c7768e870912455414f82370b2e14ec09087d48647010405281fd00d6013c4c6406b94b201aa052cebb00b2029402783230432087c43e898d03722eaa191ce091d76016480080a51a3e08260ac8e41057e20b2052cebb1e32010452c8e411c12347c02c9001105a0afc3cf849f04d211d489485b907c201e425c81dd04120292087c18302ce01540878e5a808338247818f1d0902347c00f8153005a0f64339864b05120102190cbab16790c7e2408f1c861b30448869010829f053c1d9830d06460c84773430d9afe0c7c6be414f829e0ecc76e42ff89420d141ab856085f314648ef42d58a460cec1c342d3918a069c45842958d9a3d6a149c6cd1db90a360b28af284ff0e1c4e641a9903a12843cb807b035107b63668f8e8337378c0e08e30832b0fb414a83f30a6605ec27487c109c905d61a38d4e802f11a400b82f907f904de16982cb1d9104be7258f5f1e72334c33e41298a1e1e02090c605091210aa076c04f00b2240400187ee80ff154c11681a880bb0fcc3db4059876a12242cc805911920fcc2a2805d07320d14204887d25ee08e424f8c99074601fc1c68bb280ff215c076405d8912166402c88c907e602a405583b7024201fc2c781290036014402e853082430edc09740ed824209a426d83310432041478987da80b301641f484ea80b3013c2cc8221013e0fcc2448b5b00b2139483d8b610b222dd41db82e3212610b202cc4eb0912013c2cc8221013e2d6c25783f30bb21f0c05583b7145210d407681ed00b2006c509812f81e6116202cc059092a04a402e83fa824309fc62f8b3906b223542c68b190ec90456244903a81b33ad469e40a389420d1403dc4610032056406c84eb00320564245846308c2044c01a87f1097608840f6807b07ae410c0ac81130fe2088409b80a302f6059c00d405389f6014a051c1772466289c17f80538712014a03dc18b01e605ea01ac0a3006a00640ac84eb00f6289c0f6862d0a1a19041eb90430709028e00c803503da13ac245817703160f5c0ba801902b201ee10e84d4806b13ac00c8159091608847bf84650b2a00d40c583d70b4d00d600c815918763ec200cc4eb0916118400c807b009e130c051812d006a05dc01e8a271fd20e7416a828c806b05ec24580190069028e051807b88c201ec06cd095002201b4457407b8336118c27581bb00f60afc00c848b08c211ec25080d90cae04541dc8423007a0eec01082930d9219d41ec82ad068e3f846a741158efe0ea49048f9102ee0f5206cc07b09762cf203dc07b0a12000c057407b80f60e34097894680f70064002906a8033066c00c812f00f6036425c84bf128d036603d84630376065425d8799216a17ec92f8b3d166e0094106820f12760de449c407b89861304090401980f6006409680a38986045200cc07b014605ec0cd848b08c600640dd90b52096108c22b8c2a8033006403dc4a100f61e6466d84b9097e0fac056407b8982130c43780a302f6066c24880b700f5028e0cd830d01460364096811580f602ba06cc19b09d60c34051817701b20524469811481b3135406c81948147118c23084a102261fc446b84bb0146285c52881bb16d607dc30588b4861b118c2308113061a1fc446b8798861b0c3402780d909721bb2186c4eb02ee12847e78387144e050a16ac5d70ba23f3c1c38a2708cd09be07981808337066c1a1811308c2118c46b909504c23f3c0c0419b868602bc137819b057e0e34097411588c618ac2609035188206ec2d682610bb901ee15f850900f6056426a821d206901ee03d82bf025e1424317838c80f70c3409786cd0a12112403d8c0515fa208a03dc2bf0a120c3422484d5025e1b3403d808d022a16b416a90b480f70afc28484d503d215f403d4449898216742b99034861b0afc08984a1025e1b3428484d116860d1431584b504c22d242b88449061a01ee848807a825f0afc91b82bf094a0a2428a84ab069e145c347805f022604ba28ac289057e42442528159180a14541308fd48a2b05648488c051f5a00e425a818102f20e643df9184894b0afc28484d50c560a248488f7f0072129421985ad13ba1352284c509009e036415f90e514b2145482a848b051114467f386631775142606c804f057e145441d85390c16142c284822f042a122c480828909fa066c288453981b24a8a28ac0d90c5a149c06c82bf246e0afc25c822f0a160a242c89358831f18b4244818f0b9e089a0c7c3f30f8e063a288cfb912890446919806c81b30364079890101b2000c08840d9857e05541cc804f01b2)))) (q (q (q (ReplayFast.packedGroup 6 0xddc9b68b010d6e1acc07386990d4e0b4c8a7933106e6049c955815d0d1e39c2041c947015e020c05b860b024e086c1024083928e02bc041812d03e9020e05789db018202640618a5d035a020c05988c48183092c12682411511020e4a3821f13b629740ff8e6d118a026406189db14ba07fc0818947015e098c095812f15e24cc4324869b01060302097c62b040215c2095c693015d049e04c81b4824304b410c83b081330b4c04c810f928e02bc1f9821f056502660d38a1b26a20e8405781650d1e251c0d3820d261a1adc35a86990ea202645208a5d021e2c04089c7930b5a09842fe83631c061772087c20d0a8e067c57b828d0356259c87d8af081334d441d0820d261a1adc3ae8947034e02bc1a18b010432026452e40018d320002073c04f05a607f40578343043e0e8406180e71546187c44a8a49016606b40868a9b09fe159c4e78a9f08422a8c30f82d306222a82086d0fd144e048c0ae9325078d039e02782d3015e0d0c06180fd03fa087c1d08895034e4db452e86b70d6606b434c86a7078e0dcc091815d0505030e53c81a7151102965028a4906ee2a92048c3550449011607d823503f501060e58916805f001c275400b805e00240038041076e002c0fc8efa80833be41db800a805f0ecc004402ba46e0022005c5c105f9001e0048039000e002c00f83b7005605c47b183b3075a3d7c7ac852b005e3d842a587550cea3d8c7b0847d1c4a073408d402b85920e04006401f801200e400382bf00160b747128d391e6e00b422a8f608017002c2c080410476007c7e783b7001600ac01e401f8016160402083b7008a0f1425082970766490c1d68113003e0294061804f012204b489283ff007a2f3c5f692090b0a058c7b340c38942051c26740a5801601042c0823a808b0eb42c083c523710106005802f8b020032015c14f0b0a2372006c48b09420d12005c2e9001a002c0ac807880170ecc92183b7075a087c0158263043a450481a81630d260104005402b822642cc1df9236803f16cc42f400b9ece002c713400d875a0ecc1db81132032490c006807916920b6c3d890b3091612845d9840104c6007c2b784790a8606cc7d881b1007a0bec7e78b1c803f0cf40b6899116d640aa00bd179005a3ce2006d0190766490c1d683b70226122c2508c67001a132c44c8263056602ba006c1d9005e3d9c852829280173a840e3854e800f002401c82db075a002c1d983b7000e406450b924307e600ec0068e491eb23d8c7af8f37050214ac00b81b5190208cc89c8162802f126408683f30916075447c85cb0256136400b86470cce141c2a4802e801b002c00f8a1707e600ec1d691b90766490c027848b001a23e42e581730385003600583b7075a0ecc00381b90a5200346878d3f19e234dc694858505d220ca006c02b014a0114165800c808b3cf40228e14801b003472780451b9502967ae80451c4500ae71e8ed9026e3b24006c3bd09320a3c1784007a48607cc05282db000e343c09b802a800f001c6788e4f1c6e390c723858505960f02003c00d1a6e3cd47ae8e9d05960704003400d801a16140618cff1d260b2c1f392710665003669f800d107e3cf2061c1d70b0a070431c880c814b39240b88f591ec63d7c74f81c103ae06bc4f8840d111d00ae71e81711db239cc4138ec8803f002c1d983b7246e0afc01e80df1c963b7469d8e27190a3d9a005c00b003e392469c80591c4a12141ec866b0cee087c1e2921d1e6e05dc2e68e62803f002c1f9804f075a007c01580a9015646e404882830f12125400d4091838601261d992428057132c91b401f843e0f12005c059075a043c2c0838105da020417a80490016007c01585cb0371007e7118d371c8e3cd4242801f0b160242015c02b121a0ef470a854f1e7900ae473858b005638ac7278f3d090a007c048c49910b100ae473802b1bbe38541638438805712140e383d91c6e3a4c33586cb0665002e7128e491e6e3d8c69c8f611eb21214015800b0932007c295866b0ce20e9c04887470306061426e84ef0a9a398c7a2884b1091012608783ad07020bb417a80810b36160424580a500b211dc07380c30a860efc2d780491c4a21242a78f6280930eb41d9900f0362392c69d829500923ce2061c3ef0766030c01e80df1eca3d7c66984f112d1043e1d683c504420754087883b057e0ecc01e80df025d043e245810f045e149c488811d98b20eac0558096821f4be41108bf304d1029624e859510b6133a01cc00909d600e457d4049907e3a82020c18d043a4cd201ccbbf091600e411d916c80732efc1d6848b0b3616042508059028a02ac10e90351efe0c141188121167a0afc47381531c4a388c70a83c11bbd00a65c98ede8013049c05280090006016406240098082049c15f80091a3e127c0148c9f1c12400401c882d1c8100e60208009093e00a464f8d1f1c12054c800801f023a19ac7c580a500721ed45a3810f0f2d00a60528029009243f2014c041024e02941f98029105201245c687cf24761fc2024c5811c1200240208d1f02a602040248ebb00b23fec19040498082002468f8153024e3c74240801f023a19c435186730c960afc46c81a71c820d7410b40298052049c78e82bf1a3e04cc78f80591d76012470441338082002468f80391c8205340528283024e09cc2a280851b1a) (ReplayFast.packedGroup 6 0xc649f819d11fd009e492819d11dd009695183550d9d007e0138269006a007c0fe802700760e3c10e80ab01521a4c07d83af0752492c2cd8595056e009423780531efe01fc645804100c62dac2d3835500622ea41c284bf01c608b41cf806d01022b740a7934d15c622ea036c1a501d24d343f54053a1fa014c141403b806a01642ca803b21fa289c0b3806d00fd00ee01a80ab006a01642cd821d015249b401d8f7f00ee13f463487cf0c0a01d40608551093e08f4280403b806a02a42ca80590d2603ec012803b01e601fe0d486ae80ef3dfc24f87cf21fa064c539933301da2ae200fc027003d00d650b803501fe064a01ac035091212842c9807f00ee05341314035829201dc250816902ee03640608b5d006a1aba06cc07702ee062c0b484a108c603643574077804e2cf403b8ac502f203ac53f81bd224615b429a883882932d2411f40278462058c0a4852302aa009c2698b44804f058c26280270ae613320b1c017098a00041b5803c82c313c429040df81be24c20aec50b0026013c22d850b002602a40558134829f06945cb40418512010203fc3f300fd03fe1f980fe829b0fcc159414787e6095201dc3f3007504de1f98502826b0fcc217413387e62cba098c3f3145104be1f98bb282570fcc46b412787e620ba07bc3f301ed04861f983f082370fcc4db411387e6274a087c3f3079904361f9843481df0fcc50140ed87e610a2073c3f3170d038e1f9830681b30fcc1a440c187e61fc2057c3f30bd902961f9879c812f275c4d740918102242448b88670446240a041c231095a013c480845108b640d42b9841280b7188418840518a12000201cc4f3002d00a6105820d00f1009e0a4819517e90096028805b02f500863c58385002f005c0c080e5002f009400b828b007a0364010800105a20c62010c025004200f40138017064a30d415f8b40804f013c7b280df02a634f200bc025009e00e400b839b1c4d005e02780090072009401e80df246e3d9469d82bf05ba120400b4025800e009c01281770042121c014815307b219ac3378f8b1f6a0a2c5b59383090e0a2c027851b0792024415f8f3b0fd2120a014cd39004f00940bb80210a3600a469e8cf5000e2dac26f828b004e1444698829101de0afc1438cf107522752014c02102a621340034025804200a40034021809e001c1458021012e020c0bd81e122fa08cc42a802524f20292010c0071c5205dc5b58dd10516137c027851b19ca386c4b1802108e60a440c187f514b20b02052c0c5000102467df84a31cc100a60058029010634fc04882d11ec502467b48d3f02a6211a014c04f051600a4262809080530a2c0058029014a0ca43f240a5a39e151401482bf1076073c05282d118b22122052c8e71a2e2a5c0dd40298052025c05283c9132e071c57d903503ca054c67f40a58516002c7ee83290fcd00a6145800b014a02bc1948a4700520b32057cbbf0791029604b828b120229642a2800b25223cec95f8329239d025e04b80a505ba44941458039001600f40bd84fb010a499c0348191062e34f2052c083012e03140014097807a48dc0278a4d0a3a05ec282832719260f444554091897218c47cf817b03c200040f58288810712241f9817b0302020c29b829f086e1f02041c85b01d9002e6ac8ccf1b62054c005404185c60002005c00b05a22d046ac400b9b1a0edc6db800b1b1a00e40038db508fa360c6ac81cf023619c43a38887075a36ba017c46b0269007e91b83b7005e02ac1d982dd05c2492c265848b07e612cc44c80e316920d44145863d003e002c01c8040805f0244017821f01060ecc14583f300b2122c25982e11132029404b801f001600e40e28916814b122c1f9802f00b2024416e82e1075a020c6258bb2812f492c31e4091805e087c1d9924b05160fcc24d82ed071a2ecc048402fa46e00bc5b580830766492c1f98a170f4e017c16e82e109160a2c1f983ad02fa0edc00f8c4d0c7900be91b83b324960a2c1f982e105ba0d3431e802e81230244015408387660edc1d6848b0b86020c1db8b490766492c14583f305c20b7405687a71766027c5e5863d003e39f40da4083843a02a404b902b0369006e44e817b02d606d2000c4eb015e000411880830a1a013c1f98221223202940c780a3171a006a052c001015e143408886ae810702bc0018001810602944658aa10002048443789db01820e8452480af02e24cf42c880e714f206dc0d68e7307160b4c44a80b30219039e04180010742029455080c1024221bc0b8933d0142232c057816502261a3c3fb89c8814b000409089db01820e8404180af05a6029451683f3136e3df493040a590de292453c8895014a06b40598aa7021a09fa060c0c100020e8430f8083024229244a380af13b6039c5538adf06ee29e40b28a2d02f60b4c2f980630a7a2a7c14686810fb211c40dc4001928e087c4a384c1024e020c0878a7905a602cc07e81230242292413380af13b606b40008169086204c4131912280031a3c513846515362a74038856b013600040f14127815e020c87e80c113b609cc53c82d3115202cc0938aa10c4a0c42093c2eb128d04864a38121015d030e0598253062103060418aa2813306ac14640838132069c0414099815e251c09081a70206276c1d0820d128e0514057818314ba0264061824d035a)) (q (ReplayFast.packedGroup 6 0x2bc21980410296024201fc109015a027413a8025070e1da401f82990766099408d8c992082118c2fc85fd037215dc02b873502fd00fe64c8109015a027413a8769000245a407080cd08be13c425340258ed204240569243013a0ecc2028000804303840004017893e0cfa009c09f06fa2b1c2fe8013021204d2001c021080e224c07e8017065e000c50884ff06ce281c06c841f0846283c50a862508821cc43a581608043224c00b832f000628441b38a0701b201a40108421142a106c0d084f1044626047b28dc313f22cf4146908b22820594079868103d2295c61c40219126281c00b832f000603645088367141e0e240d084171eca260418684f105ca2cf40108a1505562814138812a802f000c508801706e2281a00bca09002e009401f837d1e2900fe001898d1126000c50880950006284450a8a070446038a012c893140a014450a80031422029c50340179412005c0128a0903b2000c4c681fd0006284430f803f141e224c5038069145a4c7405989f8807f289c1be8109069e017c06740259412005c01f8a09002e0764507802521fa048c062872f0d3202845059133018201aa050c2a901420502062c8930006284430f82b1156e282c50682a917a101ae0018b3c807f000c1be9243083e03a200bca050006005c010402580063bd450840178006263451689f9140e042444980031422088c07488111429000e012800325ae224c50280fd0e3e28240388361140e01a40278905007e023c32889830e262f82001c893141e009450a861b000628144538017140e01a4064818104964d32012c509140a4b5c50780030c4203140ec4003912604140358a07141201c40c3802500060316263801e804b031421d801701921abc0634003818a005c0278025004e282c00182df179100960ec804f120a009c0ab850d004903a664c80d9140e284450a8893014f068411180a681c728b44fc40d9940e28445068a0918aa1bac38a875101b2038c50a83f50b9227e412582a702f9038e5068a11140e282462a86eb0e2a0b9c07140d9941a28445038a0918aa1bac38a86e505ce0dc403180d9142a038e449841111be0d0c4c640d989e2103c19640c981920346063898c8193065c08840c7809e009a062c36506f228240358a1081832e7c4f640a793f228b44c04095941e1894046824b04c20c4c4fc40219422283c04a88a7119a0afc59e898d014e110c010872f0e5602143ae86e901820a6c347920d02ca28244fc8b9f21fa27b444980c7142a01440ec85670b0e151405140c19126283c59e898d0182282c23281d90f12233450880c5054e28b450484ff024e44e492440c59422283c59e898d014e00843c48095114e2334221872b0dd2021415f89f9018e28545be8a090716304490682e5058a00240628a0d0b56043c1d28112818b315450340c1941e263450882bf06be2df450440a7857e0f8440f81d9014211945c7868f02d202ba010c98d141e025445388cd057e0084504838d224a0a6c5ab4021941e025445388cd08861cc4329872f0dae0afc1978071011e018c0108a11071614bc17281e105160b62010c2bf065e008204ac6210c36076450a805180a202542ad862b0f62176c1d9855b0c5614243d885db0ae20afc212838d12ba002420282d11f9e034204ac55b0c5616742b985090f62176c5a48571057e16ec1d9842510860e344ae8cff1a1e002469f8d3d080a14b40e08fcf04f6002a046c55b096a007a00cc489003101b62fc806c806703c4019407b891201ea03fc01f166d01e60468026802b087c00a407784ae0e52037c36d082901b63028446806700cc04a405b86f60eea029c2bb03b5014610f801e808300ec44d8000807705c4085819a80573dd41c5802b0516010201cc659007900d600f84d480634064122402789d6215413480270496007c0d181990062098444082c3133e02cc02d85b90e3e269c01e835b002e0e0c0284031804e06640d18881004e06640d1801f1362009c1078199034609a413e85470c2e00e498085b90e3e4b5c01889a7000220dc01f8361053a0b5c01a4039803e009c13481a304fa00ec1108547041e00e441b8031221216e4995800100b20b74062403b8076231c0a5403b841e20dc0b8803987be0f7400092d70b7100d69008f550b720f7c96b80008063028400f871f0c6a4b5c084930f0a4e0f0c48f803d008607b41cc80dd07ca0bec1fb83d2804f009c432819d10d5009e0138269049600d42dc801f00f200e4000803b0a8e1424018403981fa16e40358039003e01e402983dd027a08a43cc862106aa125c20b85eb125e1104064872c80a7007c0b8802900a624cc035c37f02b9014e00f80790c424c2c24b872d082e24bc064403b803e01e41f0803b027a007c03c856516d900ee11484bc806b009c134801f00f218d464c80310a8e4b5c3b49041000204f41d983b507be01ac4f14027803e01e401380310a8e098c134822103fa092c01a871f0c6a4b5c4c19041000200f4203836b007604f42b283df24d610743b185f10b421c2c378866512b500ee31a930f1f4a0f2c4004035803e01e430b8547044207f42dc80fd08324cac21f8001027a08ac2be90c9006a13cc07c4035926e24cc1b28708804f007c134822103fa01e41308027193216e407e80a7027a0f7403780250262101c211929b126d) (ReplayFast.packedGroup 6 0x123439687370ea21aec02480ed09e2106403a40498142000c02680cc807f0514013403786f242da00ec01d022a05240018047006e049c13a81b8806f00cc02d82cf000100761aa804705c6127c00e84c3006e044c00e84c3142e009c87e8517003223b201bc39320d609d4561803721fa058a00ec355008e0b8c24f8a17003a3264835925f04ea098c56185fd145a1e045b58355029600fa00ec355142e044c00e817716d6289c03c867e803b0d54023813d003a04ac573817b02d2017c0738147036600f48be83f8803b0d5450b8113008e04a417b801c808f48dc1708057009213ac145800709960b74089812f008e01e202fc4f7026d015e00f8057091603ac50b817480af13ac02b923705c20a2c003405781e648dc17082dd00b2000c1d6817b243a022c0448ccb055e335c66889672056147c1de83010272015a029c4cb003d011e366912480730ca41e4899d03a100764c4826c8027007c009401980f603aa009c047003a004c01c80c1018a031c001820f00322b2c0294019818e004c06280f1018200641258261062602ba00cc01903010076009845d02820302009c013003900ee12f8002802700f400f805f193200e4009803b008f069401c403b807622dc06380530196029c062806901fa185c0388047016a0b9c38b87190e3a1d7432986e70dde197c047832d066a45340ab85f50b7e1622009c05f004e0df4009824e80eb144c001403b86e200ea02fc05f0212326401c841f020e490c0bf835506fa01dc84584fb238a092c03a800280ef00e41aa8003027601d6107840b0249017e0848c99018e014c07e80690836107c8208107248618540bf837d00ea02bc02f807680eb422c27d8af3017a3f7c1d5811d015900e6040886b007224e464c893f1262088c49284f1125e037c0848075083e422c6e180f300aa033a03ac081007224e464c893f10d624c4278892f01fa01fc30f893704b613e202fc547000500e602f82a10071017e01c824b00ea05e201cc03902f2017c03ac08102ca23c201cc08100fe017c130886b000624fc2a3803880df01bc01e405f924a0204312831310d5012e03a82bc8067195c22984a8802b002c0798ede8007000c0d3805f034e04440688015012a222c0b08c990066187408180e104ba09dc35c865d0d6e1a640ec80dd0ace0f8c3fc80d3016a03640ef8099009503ee5638154812b06140918003026218a40ae809501c2061c07d831301b1061e130818682bb038408880d1031204c407c90b703fa058406c815d1481062600f801501a1061e0ae8178830b069c001417f818a40e40c3818515b603140bf8ad506f222f4071803d044601a4541800b0b6e02f488e828d0082065c0f890fc830f061456d80c502fe2b541bc88bd00c64ad4001418582fe2b54062803d117a06844d88185017a47d20c2c0c50c4a2a0c5f5849282ff05fc54180c5156622f4111842115b505fe05e85b700fe03b4146841f08063204096832682eb007c7ec802680fb0a2c0ba8b6b055900ee1ad80ca801b00042508215001a05240ac807d18b23eb4848803a80fb05240dc8159094208540bf807c8077226c01d417f800200340ac803d06d602147ee801700e500ce0d38094805700cc015417d80662cfa08ac0330229025e019809682e700cc17f416f80660be20b4c03308d90206019808082cf00cc0e941638066113a0b0c03308bd0056019801482bb00cc153415580660baa011c0330045053e0198524829700cc57e4149806621f20a0c033269504f60198302827300cc59641358066261a098c0331439049e019895c824700cc27a4113806618f203fc03300fd04460198b3c821f00cc0e1410b8066136a07dc03326c903c60198b1881db00cc19840eb80664132074c03309a9039601984d081c700cc31b40e18066227a06ec03313e5036601989fe819b00cc4d740cb80662af2064c03313b1031e01988ba818b00cc56b40c180662b4a057c0331501029e0198acc814300cc4f3409d8066268204ac0331485024e01989e0812300cc444408380662662039c033071901ae01989c680bf00cc512405780662c42029c03315b1013e01989e8809700cc51b40438066277a00cc0f301ca05dc019801f004e0a9400c8282808300cc1c44035806600d201fca47007900ce019804f05de009a019c04f009500860198d0f00421b346844033807a344c1aa83090af22dac68640219a2600845b585a51a190086145860f0079007600b803d0002008401f80f3246e01cc5cd82d101260c5400e8033054609e2019cc2f00b203742228109075200cc10984e1038e01041cb804f02b2064c4c64041888a04241d480330426138402c8c2f01ba127c03982b50e3e01042c0830a80832c8442b403f8042000401e925f248617f41d98289149a010c09c4021800204240108f1524860ecc144849f0732482c0294021802e02a45b58001007a48dc01f81090082008422588e509920ce416882cb01963c1c1958d8880830b540ee40218732008201fc1090bf2139c92f80212081009628784ec8043482c22682f301f5005e01080170212020c78a4021802e18d43b48109208202b413a87dd076602749168021009e1e6200bc03d193204243b4803f0c66005c13a882124960ecc056809d203200941c383b504da44f45a487b10ada0f3c02b824905ee))) (q (q (ReplayFast.packedGroup 6 0x14c001801d000a002c26184b72032092c64c827520d6098c03584a702c2029400b80ef00ea01a40d3861900aa02ec01e800700c6229427880fd0036008c27c8585159d001602382bf004200cc01d8037000a138c23f874105be1b2401f80090c9a05142fb8012801f09bc029800f098612dc0ac814500b202a4055802701e605ec24a804704da163c00c80470d120afc131807f104a214c0168011003600a411c804b0071009e0078159008e015c038805d04c605dc00ccc9902ce00f2007c027003202ac054822100de003c090860b008201da00cc027003203cc03a402580b600f2007c025001d017e02f800e800b001403e40278306009a03fc18302f901ee0c1816e80f304fc0074077823e003a03ac6af001d01c6139800e80df2e34007406d8306053a035c183029501a608b800e80cf060c09a40659532003a02ec283001d016e0028c2e80af43f400740518306043a027c183021501360c180ec8093001493c4045800a4972021c7af001d010688c800e807f00146f6403b800a37aa01bc0051be100d60028e0c806700146fc4031800a339a017c0051ba900b60028d60805700146ae4029800a33aa011c0051c5d006e0028e34802f059400740159f22003a008c0051c21002e0148012801300140108ded01b637aa003d02104c5001600380050012285c023802b0912002c0ba40098022001e0028003000e011c01a82bf01e62d040044007800600f4003815300b203cc45682af008e0ca458d400b89420052004c2bf000e01643448b1b002e45e4043802d00120b7c90d400589d60514001801b02b6011c015800502ee1224250800716d63f3c80c80f7179e03bc0a1805d04c500160238007000a06fc017800b171200f2005d1b30ce6192c0239161000e00c41688c45000202140458d6900a6008c0054031800e02146b5402f800e00bc67d40058912011c003800502e60cdc029815f068100be0428d668057000c003834b00b600cc4268170803703cc02c8003000e006c63b80851159006e0a28003008e0164003801b163603d4157401b828a000c0238059000e00f400d8329109a302200dc085002f31ec003c04709d6006c00b8007266a1a4c0c6401b800e06d411980170372118c00d8283029a03aa00dc01702b6051400381b50466289c0dc846308e214fc3408e03000602dc0bd82610bfa03fc3ec83b9044e109c15f906b168200140e68161094e0c3c7964017802e001c079801a802f009c00381b908d6056c0a18fcf0035001e00b8007004b07940f3854100b22fcc1418693015617f405f878f0089001e0038003002e09d45f9801301fe145c014802102e2044c0208bbf15f2307a00bc027000f08640ad812d0056056c0f7806d03d2488413a826d02b600bc0a2801d00620afc2618b41053e001c012826100f2005a012c9d104c605dc02a848f004a0102018c2150146038c03c8368805709ac260805302b607bc03681e92442098c4e88839091e09d455d850f245200aa00bcfb904c60f5c1dc4015891203ac02980e48023054c0a88020801f010c00780111361003e013800f009a005c0074011801e220407e80cd193226cc30c80111356025c01e8069007613e2008c0430022268c0078881083e04044d483df0086003c64c89b3012e00f420d8f6a80231604021800f110203f40668c9913661864013888b1326080c0018097007a151c1bb825f06e201a420d8071002a035c289928d06fa26ac3b9914d134e107c84586f101aa431a007c043009e003c12580cd0c4a004402b826111020c4c03840118086009c00889b3099601444d14011809e010c06683791102000c95a8ad10079003e007804f0022010c066837900c6000c95a8880801f013c00880490b7600dc013821f026600c40078573244240643df8246801f013c00880490086264c01f8027043e16ec01b8133006206ac44080cd06f2435c3968ff10e5e1a643838419020a1eec001825f01621a0493689a9013615ac0f1800f07b6132c4d1400f8136361485c835300ca019c0074011808600440278003019a189403880c31101004602189b30086013c04680ed019a0de408280270022264c101856724a6268c0358c36802305e40b6801104320c7404f810d087a07dc910883880d716b42c8824302da04aa027c0431359005e013821f002d013631980fa8087069c037804f1932024c314804d011a0e44048824b008612c4035404d80de013c64c80930c520134125826100e2024405987ff00d5013604880a100de013c64c8093009a01bc0278c990126000c314820d261a1ae439982590206110455b8915080e010c1ee90db0fda0322037c5bb004e01bc041821900ea015c13a809280eb01bc0418683012601d400083750006024495a806900d501d6265802680df009c03784cb0142081c04887570d6e1d742b38bef000501be2dd8103000201bc02b80a10126081c2b380910eae1ad43a880030a8e15640cf83df00860404064406f800216ec013821f00de01d403881d50006098c0da84d680eb18cc013821f03aa04cc08d8821017101be048809306ea03e40ff8002806f04d403880370122013485b4037820a01c40378037110101be2d1825100dd01c604e81a7133d0046008816b0635015e02489b3034e013a026c36f00d501260248c130121012601e810506de) (ReplayFast.packedGroup 3 0x2e002800102b6011c0248007093e0d148da80f30049001e00f80050002087c023800520320114024800700e500260238044800f04243b48210800b13ac001824b001e014c02382bf003a001400584c3000e002402f804d00da013c078801100c605dc9a6806704c23f5403d8051016600c40118035005e4c741424011801e014c001801d000a002c261800900be001c0bd806100a200c4042802a8013001c007805300060074002800b0986285c125806b02c2218c02181a7114a00240318177269a0054253860b0bfa181413081b500f2176c1d485428013000c0078053003a0014035800b02b601940bd4007801e)) (q (ReplayFast.packedGroup 1 0x3a40028001008e000c64c800500e60122001c4eb0006001400480008007002c0028001000e000c023800d02b201240bb926302322d3c0f8827501c5) (ReplayFast.packedGroup 0 0x7000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27229 : (runProg 6 (evenMask 217) (s27229,get4 s27229 0) p27229).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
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
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  intro h8 h24 h68 h72 h74 h76 h82 h86 h88 h90 h96 h102 h106 h108 h116 h118
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u76 (R u74 Z489 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z498 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z500 74) 76) 106)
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
  have good : Claims4 f s27229 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4520 u96 96) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1396,(R Z5530 u90 90),Z1396,Z1396⟩,⟨Z2344,Z6278,Z2344,Z2344⟩,⟨(R u127 Z3252 127),(R Z7244 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5091 u78 78) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5660 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2548 49),(R Z6612 u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3517,Z7584,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z762 15),(R Z5222 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1922 u102 102),Z5787,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2815 63),(R (R Z6813 u68 68) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3704,Z7733,Z3704,Z3704⟩⟩,⟨⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R Z5420 u90 90) u96 96),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2064,(R Z5995 u68 68),Z2064,Z2064⟩,⟨Z3071,Z6981,Z3071,Z3071⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4584,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5554 u90 90) u102 102),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2377,Z6423,Z2377,Z2377⟩,⟨(R u63 Z3270 63),(R (R Z7270 u82 82) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5113 u78 78) u90 90),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1787,(R Z5713 u96 96),Z1787,Z1787⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6654 u108 108),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3582,Z7614,Z3582,Z3582⟩⟩,⟨⟨(R Z889 u22 22),Z5244,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1939,(R Z5813 u102 102),Z1939,Z1939⟩,⟨(R Z2880 u52 52),(R (R Z6843 u68 68) u108 108),(R Z2880 u52 52),(R Z2880 u52 52)⟩,⟨Z3745,(R Z7757 u118 118),Z3745,Z3745⟩⟩,⟨⟨(R u24 (R u8 Z1192 8) 24),Z5451,(R u24 (R u8 Z1192 8) 24),(R u24 (R u8 Z1192 8) 24)⟩,⟨Z2121,(R Z6034 u82 82),Z2121,Z2121⟩,⟨(R u63 Z3127 63),Z7008,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4200 u90 90)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4640,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1494,(R Z5584 u90 90),Z1494,Z1494⟩,⟨Z2478,Z6519,Z2478,Z2478⟩,⟨Z3322,Z7355,Z3322,Z3322⟩⟩,⟨⟨(R Z692 u10 10),(R Z5151 u78 78),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1819,(R Z5731 u96 96),Z1819,Z1819⟩,⟨(R u116 Z2688 116),(R Z6710 u118 118),(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3633,Z7648,Z3633,Z3633⟩⟩,⟨⟨Z967,(R Z5268 u102 102),Z967,Z967⟩,⟨Z2010,Z5856,Z2010,Z2010⟩,⟨(R u113 Z2958 113),(R (R Z6869 u68 68) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3813,(R (R Z7789 u108 108) u118 118),Z3813,Z3813⟩⟩,⟨⟨Z1292,Z5472,Z1292,Z1292⟩,⟨Z2193,(R Z6094 u118 118),Z2193,Z2193⟩,⟨Z3196,(R Z7030 u108 108),Z3196,Z3196⟩,(R Z4336 u102 102)⟩⟩,⟨⟨⟨Z244,Z4728,Z244,Z244⟩,⟨(R u86 Z1535 86),(R Z5619 u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2526 113),Z6567,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3460,Z7461,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z743 79),(R Z5186 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u116 Z1856 116),(R Z5756 u102 102),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u49 Z2719 49),(R (R Z6754 u68 68) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3668,Z7672,Z3668,Z3668⟩⟩,⟨⟨(R Z1046 u22 22),Z5290,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u8 Z2037 8),(R Z5954 u68 68),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R Z3013 u90 90),(R Z6916 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3862,(R (R Z7825 u108 108) u118 118),Z3862,Z3862⟩⟩,⟨⟨Z1366,Z5503,Z1366,Z1366⟩,⟨Z2259,(R (R Z6216 u82 82) u108 108),Z2259,Z2259⟩,⟨(R Z3227 u118 118),(R Z7221 u82 82),(R Z3227 u118 118),(R Z3227 u118 118)⟩,(R Z4428 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4540 u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1403,(R (R Z5534 u90 90) u96 96),Z1403,Z1403⟩,⟨Z2350,Z6310,Z2350,Z2350⟩,⟨(R u127 Z3256 127),(R Z7250 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R Z5099 u78 78),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5669,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6623 u118 118),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3536,Z7591,Z3536,Z3536⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5226 u90 90) u102 102),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1927,(R Z5792 u102 102),Z1927,Z1927⟩,⟨(R u127 Z2837 127),(R Z6819 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3721,(R Z7739 u118 118),Z3721,Z3721⟩⟩,⟨⟨Z1167,(R Z5425 u90 90),Z1167,Z1167⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z6004 u68 68),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R Z3093 u52 52),Z6992,(R Z3093 u52 52),(R Z3093 u52 52)⟩,(R Z4140 u78 78)⟩⟩,⟨⟨⟨Z88,(R Z4600 u102 102),Z88,Z88⟩,⟨Z1465,(R Z5562 u90 90),Z1465,Z1465⟩,⟨Z2401,(R Z6442 u118 118),Z2401,Z2401⟩,⟨(R u63 Z3274 63),(R (R Z7276 u82 82) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R Z5128 u78 78),(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨Z1796,(R (R Z5717 u96 96) u102 102),Z1796,Z1796⟩,⟨(R u113 Z2635 113),Z6672,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3591,Z7629,Z3591,Z3591⟩⟩,⟨⟨Z940,Z5254,Z940,Z940⟩,⟨Z1943,Z5823,Z1943,Z1943⟩,⟨Z2912,(R Z6849 u68 68),Z2912,Z2912⟩,⟨Z3756,(R Z7762 u108 108),Z3756,Z3756⟩⟩,⟨⟨(R u24 (R Z1204 u22 22) 24),(R Z5458 u96 96),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨(R u106 (R u74 Z2169 74) 106),Z6058,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u127 Z3152 127),Z7012,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4220 u102 102)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4682,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1499,(R Z5598 u96 96),Z1499,Z1499⟩,⟨(R Z2501 u108 108),Z6540,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3352,(R Z7378 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R Z696 u10 10),(R (R Z5159 u78 78) u102 102),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1825,(R Z5741 u96 96),Z1825,Z1825⟩,⟨(R u116 Z2692 116),(R Z6721 u68 68),(R u116 Z2692 116),(R u116 Z2692 116)⟩,⟨Z3641,Z7653,Z3641,Z3641⟩⟩,⟨⟨Z973,Z5275,Z973,Z973⟩,⟨Z2019,Z5862,Z2019,Z2019⟩,⟨Z2980,(R (R Z6879 u68 68) u118 118),Z2980,Z2980⟩,⟨Z3827,(R Z7801 u118 118),Z3827,Z3827⟩⟩,⟨⟨Z1299,(R Z5479 u102 102),Z1299,Z1299⟩,⟨Z2212,(R Z6170 u82 82),Z2212,Z2212⟩,⟨Z3201,(R Z7179 u82 82),Z3201,Z3201⟩,Z4364⟩⟩,⟨⟨⟨(R u8 Z262 8),(R Z5061 u78 78),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5628,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),Z6576,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3467,Z7478,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z747 79),(R Z5190 u78 78),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1892,Z5763,Z1892,Z1892⟩,⟨(R u113 Z2744 113),(R (R (R Z6762 u68 68) u82 82) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3680,Z7684,Z3680,Z3680⟩⟩,⟨⟨(R u86 Z1053 86),Z5302,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2042,(R (R Z5964 u68 68) u82 82),Z2042,Z2042⟩,⟨(R u63 Z3035 63),Z6962,(R u63 Z3035 63),(R u63 Z3035 63)⟩,⟨Z3868,(R Z7832 u118 118),Z3868,Z3868⟩⟩,⟨⟨Z1371,Z5507,Z1371,Z1371⟩,⟨Z2295,(R Z6231 u82 82),Z2295,Z2295⟩,⟨(R u63 Z3233 63),(R Z7227 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4552 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1412,(R (R Z5539 u90 90) u96 96),Z1412,Z1412⟩,⟨Z2357,(R Z6330 u108 108),Z2357,Z2357⟩,⟨(R u127 Z3261 127),(R Z7256 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z5103 u78 78) u90 90),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1735,(R Z5679 u102 102),Z1735,Z1735⟩,⟨(R u49 Z2606 49),(R Z6635 u108 108),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3560,Z7597,Z3560,Z3560⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5231 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1931,(R Z5804 u102 102),Z1931,Z1931⟩,⟨(R u127 Z2847 127),(R (R Z6824 u68 68) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3729,(R Z7743 u108 108),Z3729,Z3729⟩⟩,⟨⟨(R Z1179 u88 88),(R Z5430 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2104 u42 42),(R (R Z6011 u68 68) u108 108),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z3097 u52 52),(R Z6996 u108 108),(R Z3097 u52 52),(R Z3097 u52 52)⟩,(R (R Z4156 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4608 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1471,(R Z5573 u90 90),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6476 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3295 127),(R (R Z7286 u82 82) u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z5138 u78 78) u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1800,(R (R Z5722 u96 96) u102 102),Z1800,Z1800⟩,⟨(R u116 Z2680 116),(R (R Z6683 u108 108) u118 118),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3613,(R Z7638 u108 108),Z3613,Z3613⟩⟩,⟨⟨Z950,(R (R Z5259 u96 96) u102 102),Z950,Z950⟩,⟨Z1978,Z5829,Z1978,Z1978⟩,⟨(R u113 Z2940 113),(R Z6856 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3761,(R Z7774 u118 118),Z3761,Z3761⟩⟩,⟨⟨Z1260,(R Z5462 u96 96),Z1260,Z1260⟩,⟨(R u106 Z2179 106),Z6070,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3163 127),(R Z7017 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4244⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4694,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1504,(R Z5603 u96 96),Z1504,Z1504⟩,⟨(R Z2505 u108 108),Z6548,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3392,(R Z7391 u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5163 u78 78) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1833,(R Z5746 u96 96),Z1833,Z1833⟩,⟨(R u116 Z2696 116),(R Z6725 u68 68),(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3647,Z7661,Z3647,Z3647⟩⟩,⟨⟨(R u24 Z981 24),(R Z5281 u102 102),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2028,Z5868,Z2028,Z2028⟩,⟨(R Z2990 u42 42),(R Z6906 u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3847,(R (R Z7810 u108 108) u118 118),Z3847,Z3847⟩⟩,⟨⟨(R Z1309 u10 10),Z5485,(R Z1309 u10 10),(R Z1309 u10 10)⟩,⟨(R Z2236 u108 108),(R Z6194 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3213,(R Z7195 u82 82),Z3213,Z3213⟩,(R Z4392 u90 90)⟩⟩,⟨⟨⟨(R u15 (R u8 Z309 8) 15),(R Z5067 u78 78),(R u15 (R u8 Z309 8) 15),(R u15 (R u8 Z309 8) 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5641,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2534 113),Z6587,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3493,Z7569,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z751 79),(R Z5211 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1897,Z5776,Z1897,Z1897⟩,⟨Z2767,(R Z6772 u68 68),Z2767,Z2767⟩,⟨Z3686,(R Z7700 u108 108),Z3686,Z3686⟩⟩,⟨⟨Z1063,Z5306,Z1063,Z1063⟩,⟨(R u8 Z2046 8),(R Z5978 u68 68),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u127 Z3050 127),Z6972,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3876⟩,⟨⟨Z1382,(R Z5517 u90 90),Z1382,Z1382⟩,⟨Z2317,Z6246,Z2317,Z2317⟩,⟨(R u63 Z3238 63),(R Z7231 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4472 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4572,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u76 Z1428 76),(R Z5547 u90 90),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2364,Z6410,Z2364,Z2364⟩,⟨(R u63 Z3266 63),(R Z7264 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z5109 u78 78) u90 90),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R (R Z1761 u66 66) u102 102),(R (R Z5708 u96 96) u102 102),(R (R Z1761 u66 66) u102 102),(R (R Z1761 u66 66) u102 102)⟩,⟨(R u49 Z2610 49),Z6640,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3575,Z7604,Z3575,Z3575⟩⟩,⟨⟨(R Z885 u22 22),(R Z5236 u96 96),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1935,(R Z5809 u102 102),Z1935,Z1935⟩,⟨Z2855,(R (R Z6834 u68 68) u108 108),Z2855,Z2855⟩,⟨Z3738,(R Z7749 u108 108),Z3738,Z3738⟩⟩,⟨⟨(R u24 (R u8 Z1188 8) 24),Z5440,(R u24 (R u8 Z1188 8) 24),(R u24 (R u8 Z1188 8) 24)⟩,⟨Z2109,(R (R Z6023 u68 68) u118 118),Z2109,Z2109⟩,⟨(R u116 Z3112 116),Z7001,(R u116 Z3112 116),(R u116 Z3112 116)⟩,(R Z4176 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4628,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1481,(R Z5579 u90 90),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6507,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,Z7331,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5144 u78 78) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1814,(R Z5727 u96 96),Z1814,Z1814⟩,⟨(R u116 Z2684 116),(R Z6688 u108 108),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3618,Z7644,Z3618,Z3618⟩⟩,⟨⟨Z961,(R Z5264 u96 96),Z961,Z961⟩,⟨Z2004,Z5835,Z2004,Z2004⟩,⟨(R u113 Z2952 113),(R (R Z6864 u68 68) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3765,Z7778,Z3765,Z3765⟩⟩,⟨⟨(R (R Z1285 u73 73) u90 90),Z5468,(R (R Z1285 u73 73) u90 90),(R (R Z1285 u73 73) u90 90)⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z6083 u108 108),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3175,(R Z7025 u118 118),Z3175,Z3175⟩,(R Z4316 u90 90)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4712,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1512,(R Z5607 u96 96),Z1512,Z1512⟩,⟨(R u49 Z2514 49),Z6556,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3454,(R Z7429 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z735 15),(R Z5178 u78 78),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1844 u52 52),(R Z5751 u96 96),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2700,(R Z6730 u68 68),Z2700,Z2700⟩,⟨Z3656,Z7667,Z3656,Z3656⟩⟩,⟨⟨(R u116 Z1005 116),Z5286,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2033,(R Z5886 u82 82),Z2033,Z2033⟩,⟨Z3002,(R Z6910 u82 82),Z3002,Z3002⟩,⟨Z3858,(R Z7818 u108 108),Z3858,Z3858⟩⟩,⟨⟨Z1344,Z5496,Z1344,Z1344⟩,⟨Z2241,(R Z6207 u82 82),Z2241,Z2241⟩,⟨Z3222,(R Z7216 u82 82),Z3222,Z3222⟩,(R Z4412 u90 90)⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z5071 u78 78),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1659,(R Z5653 u96 96),Z1659,Z1659⟩,⟨(R u113 Z2540 113),Z6603,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3500,Z7574,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z755 79),Z5218,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1917,Z5781,Z1917,Z1917⟩,⟨(R Z2778 u22 22),(R Z6806 u68 68),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3697,(R Z7716 u118 118),Z3697,Z3697⟩⟩,⟨⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z5310,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨(R u8 Z2050 8),(R Z5990 u68 68),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u127 Z3061 127),Z6976,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3881⟩,⟨⟨Z1392,(R (R Z5521 u90 90) u96 96),Z1392,Z1392⟩,⟨Z2330,Z6256,Z2330,Z2330⟩,⟨(R u127 Z3248 127),(R (R Z7236 u82 82) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4524 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1398,(R Z5531 u90 90),Z1398,Z1398⟩,⟨Z2345,(R Z6286 u118 118),Z2345,Z2345⟩,⟨(R u127 Z3253 127),(R Z7247 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R Z5092 u78 78),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5661 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2549 49),Z6614,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3519,Z7587,Z3519,Z3519⟩⟩,⟨⟨(R u15 (R u8 Z766 8) 15),(R Z5223 u90 90),(R u15 (R u8 Z766 8) 15),(R u15 (R u8 Z766 8) 15)⟩,⟨Z1923,Z5788,Z1923,Z1923⟩,⟨(R u63 Z2823 63),(R (R Z6816 u68 68) u118 118),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3706,Z7734,Z3706,Z3706⟩⟩,⟨⟨Z1129,(R Z5421 u90 90),Z1129,Z1129⟩,⟨Z2073,(R Z5996 u68 68),Z2073,Z2073⟩,⟨Z3083,Z6985,Z3083,Z3083⟩,(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4588,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1447,(R (R Z5555 u90 90) u102 102),Z1447,Z1447⟩,⟨(R u106 Z2380 106),Z6428,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3271 63),(R Z7272 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5114 u78 78) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1788,(R Z5714 u96 96),Z1788,Z1788⟩,⟨(R u113 Z2632 113),(R Z6655 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3585,Z7617,Z3585,Z3585⟩⟩,⟨⟨Z917,Z5245,Z917,Z917⟩,⟨Z1940,(R Z5814 u102 102),Z1940,Z1940⟩,⟨(R u116 Z2891 116),(R Z6844 u68 68),(R u116 Z2891 116),(R u116 Z2891 116)⟩,⟨Z3746,Z7758,Z3746,Z3746⟩⟩,⟨⟨(R u24 (R u8 Z1199 8) 24),(R Z5454 u96 96),(R u24 (R u8 Z1199 8) 24),(R u24 (R u8 Z1199 8) 24)⟩,⟨(R Z2135 u73 73),(R Z6035 u82 82),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u63 Z3128 63),Z7009,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4204⟩⟩,⟨⟨⟨Z194,Z4676,Z194,Z194⟩,⟨Z1495,(R Z5585 u90 90),Z1495,Z1495⟩,⟨Z2479,Z6535,Z2479,Z2479⟩,⟨Z3324,Z7363,Z3324,Z3324⟩⟩,⟨⟨(R Z693 u10 10),(R Z5153 u78 78),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1820,(R Z5738 u96 96),Z1820,Z1820⟩,⟨(R u116 Z2689 116),(R (R Z6714 u68 68) u82 82),(R u116 Z2689 116),(R u116 Z2689 116)⟩,⟨Z3635,(R Z7650 u118 118),Z3635,Z3635⟩⟩,⟨⟨Z969,Z5271,Z969,Z969⟩,⟨Z2013,Z5857,Z2013,Z2013⟩,⟨Z2961,(R (R Z6874 u68 68) u108 108),Z2961,Z2961⟩,⟨Z3814,(R Z7790 u108 108),Z3814,Z3814⟩⟩,⟨⟨Z1293,(R Z5473 u102 102),Z1293,Z1293⟩,⟨Z2199,(R Z6095 u118 118),Z2199,Z2199⟩,⟨Z3197,(R Z7032 u118 118),Z3197,Z3197⟩,Z4348⟩⟩,⟨⟨⟨Z247,Z4732,Z247,Z247⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z5622 u102 102),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u113 Z2527 113),Z6568,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3462,(R Z7469 u108 108),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z744 79),(R Z5187 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5757 u102 102),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2738 113),(R (R Z6755 u68 68) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3670,(R (R Z7680 u108 108) u118 118),Z3670,Z3670⟩⟩,⟨⟨(R Z1048 u22 22),Z5299,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2038,(R Z5955 u68 68),Z2038,Z2038⟩,⟨Z3018,Z6959,Z3018,Z3018⟩,⟨Z3863,(R Z7826 u108 108),Z3863,Z3863⟩⟩,⟨⟨Z1367,Z5504,Z1367,Z1367⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z6218 u82 82),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R Z3228 u118 118),(R (R Z7222 u82 82) u108 108),(R Z3228 u118 118),(R Z3228 u118 118)⟩,(R Z4436 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4542 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1405,(R (R Z5536 u90 90) u96 96),Z1405,Z1405⟩,⟨Z2351,Z6311,Z2351,Z2351⟩,⟨(R u127 Z3257 127),(R Z7251 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R Z5100 u78 78),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1712,(R Z5676 u102 102),Z1712,Z1712⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6624 u118 118),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3547,(R Z7592 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5227 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1928,(R Z5793 u102 102),Z1928,Z1928⟩,⟨(R u127 Z2840 127),(R Z6820 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3722,Z7740,Z3722,Z3722⟩⟩,⟨⟨Z1168,(R Z5427 u90 90),Z1168,Z1168⟩,⟨(R Z2081 u72 72),(R Z6007 u68 68),(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨Z3094,Z6993,Z3094,Z3094⟩,(R Z4144 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4602 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1467,(R Z5563 u90 90),Z1467,Z1467⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6448,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3291 127),(R Z7277 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),(R (R Z5129 u78 78) u102 102),(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨Z1797,(R (R Z5719 u96 96) u102 102),Z1797,Z1797⟩,⟨(R u113 Z2636 113),(R Z6674 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3593,(R Z7632 u118 118),Z3593,Z3593⟩⟩,⟨⟨Z941,Z5255,Z941,Z941⟩,⟨Z1944,Z5824,Z1944,Z1944⟩,⟨(R u49 Z2920 49),(R (R Z6851 u68 68) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3758,(R Z7764 u118 118),Z3758,Z3758⟩⟩,⟨⟨Z1235,(R Z5459 u96 96),Z1235,Z1235⟩,⟨(R u106 Z2170 106),Z6062,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3153 127),(R Z7014 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4232⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4684,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1500,(R (R Z5599 u96 96) u102 102),Z1500,Z1500⟩,⟨(R Z2502 u108 108),Z6543,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3357,Z7379,Z3357,Z3357⟩⟩,⟨⟨(R Z697 u10 10),(R (R Z5160 u78 78) u102 102),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1827,(R Z5742 u96 96),Z1827,Z1827⟩,⟨(R u116 Z2693 116),(R Z6722 u68 68),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3642,(R Z7655 u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u24 Z975 24),(R Z5277 u102 102),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2024,Z5863,Z2024,Z2024⟩,⟨(R Z2986 u42 42),(R (R Z6883 u68 68) u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3829,Z7802,Z3829,Z3829⟩⟩,⟨⟨Z1301,(R Z5480 u102 102),Z1301,Z1301⟩,⟨Z2214,(R Z6172 u82 82),Z2214,Z2214⟩,⟨Z3203,(R Z7181 u82 82),Z3203,Z3203⟩,(R Z4372 u90 90)⟩⟩,⟨⟨⟨(R Z272 u22 22),(R (R Z5062 u78 78) u96 96),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5638,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),Z6579,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3488,(R Z7482 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z748 79),(R Z5191 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1893,Z5764,Z1893,Z1893⟩,⟨(R u113 Z2745 113),(R (R Z6763 u68 68) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3682,(R Z7687 u118 118),Z3682,Z3682⟩⟩,⟨⟨(R u86 Z1057 86),Z5303,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u8 Z2043 8),(R Z5966 u68 68),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u63 Z3037 63),(R Z6966 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3873,(R (R Z7844 u108 108) u118 118),Z3873,Z3873⟩⟩,⟨⟨Z1375,Z5508,Z1375,Z1375⟩,⟨Z2300,(R Z6232 u82 82),Z2300,Z2300⟩,⟨(R u63 Z3234 63),(R Z7228 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩,Z4460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4556 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1416,(R (R Z5540 u90 90) u96 96),Z1416,Z1416⟩,⟨Z2358,(R Z6332 u108 108),Z2358,Z2358⟩,⟨(R u127 Z3263 127),(R Z7257 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z5104 u78 78) u90 90) u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1736 u42 42),Z5683,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2607 49),(R Z6636 u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3566,Z7598,Z3566,Z3566⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5232 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1932,(R Z5805 u102 102),Z1932,Z1932⟩,⟨(R u127 Z2849 127),(R (R Z6827 u68 68) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3733,Z7744,Z3733,Z3733⟩⟩,⟨⟨(R Z1180 u88 88),(R Z5432 u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2105 u42 42),(R (R Z6012 u68 68) u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u116 Z3099 116),Z6997,(R u116 Z3099 116),(R u116 Z3099 116)⟩,(R Z4160 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4612 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1478,(R Z5574 u90 90),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6495,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3296 127),(R Z7289 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5139 u78 78) u96 96) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1808,(R (R Z5723 u96 96) u102 102),Z1808,Z1808⟩,⟨(R u116 Z2681 116),(R (R Z6684 u108 108) u118 118),(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3614,(R Z7641 u118 118),Z3614,Z3614⟩⟩,⟨⟨Z951,(R Z5260 u96 96),Z951,Z951⟩,⟨Z1998,Z5832,Z1998,Z1998⟩,⟨(R u113 Z2943 113),(R (R Z6858 u68 68) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3762,Z7775,Z3762,Z3762⟩⟩,⟨⟨Z1274,(R Z5463 u96 96),Z1274,Z1274⟩,⟨(R u106 (R u74 Z2180 74) 106),Z6075,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u127 Z3164 127),Z7018,(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4246⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4696,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1506,(R Z5604 u96 96),Z1506,Z1506⟩,⟨(R u49 Z2509 49),(R Z6551 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3395,Z7422,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5164 u78 78) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1836,(R Z5747 u96 96),Z1836,Z1836⟩,⟨(R u116 Z2697 116),(R (R Z6726 u68 68) u108 108),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3649,(R Z7662 u108 108),Z3649,Z3649⟩⟩,⟨⟨(R u24 Z982 24),(R Z5282 u102 102),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2029,Z5869,Z2029,Z2029⟩,⟨Z2992,(R Z6907 u82 82),Z2992,Z2992⟩,⟨Z3848,(R Z7811 u108 108),Z3848,Z3848⟩⟩,⟨⟨(R Z1311 u10 10),Z5486,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R Z2237 u108 108),(R Z6195 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3215,(R Z7196 u82 82),Z3215,Z3215⟩,(R Z4400 u90 90)⟩⟩,⟨⟨⟨(R u15 Z315 15),(R Z5068 u78 78),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5648,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2535 113),Z6588,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3495,Z7571,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z752 79),Z5212,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1911,Z5778,Z1911,Z1911⟩,⟨(R Z2775 u22 22),(R (R Z6774 u68 68) u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3688,Z7711,Z3688,Z3688⟩⟩,⟨⟨Z1065,Z5307,Z1065,Z1065⟩,⟨Z2047,(R Z5979 u68 68),Z2047,Z2047⟩,⟨(R u127 Z3051 127),Z6973,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3878⟩,⟨⟨Z1388,(R Z5518 u90 90),Z1388,Z1388⟩,⟨Z2318,Z6250,Z2318,Z2318⟩,⟨(R u63 Z3239 63),(R Z7232 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩,Z4492⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4574,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1429,(R Z5548 u90 90),Z1429,Z1429⟩,⟨Z2368,Z6411,Z2368,Z2368⟩,⟨(R u63 Z3267 63),(R Z7265 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5110 u78 78) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1765,(R Z5709 u96 96),Z1765,Z1765⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6647 u118 118),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3578,Z7611,Z3578,Z3578⟩⟩,⟨⟨(R Z886 u22 22),Z5237,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1936,(R Z5810 u102 102),Z1936,Z1936⟩,⟨Z2859,(R Z6839 u68 68),Z2859,Z2859⟩,⟨Z3739,Z7750,Z3739,Z3739⟩⟩,⟨⟨(R u24 Z1189 24),Z5441,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u106 Z2110 106),(R Z6026 u68 68),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u116 Z3115 116),Z7003,(R u116 Z3115 116),(R u116 Z3115 116)⟩,(R Z4180 u78 78)⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4630,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1482,(R Z5581 u90 90),Z1482,Z1482⟩,⟨Z2454,Z6512,Z2454,Z2454⟩,⟨Z3318,Z7333,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5145 u78 78) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1815,(R Z5728 u96 96),Z1815,Z1815⟩,⟨(R u116 Z2685 116),(R Z6694 u118 118),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3619,Z7645,Z3619,Z3619⟩⟩,⟨⟨Z964,(R Z5265 u96 96),Z964,Z964⟩,⟨Z2006,Z5853,Z2006,Z2006⟩,⟨(R u113 Z2953 113),(R Z6865 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3774,(R Z7780 u118 118),Z3774,Z3774⟩⟩,⟨⟨(R (R Z1286 u73 73) u90 90),Z5469,(R (R Z1286 u73 73) u90 90),(R (R Z1286 u73 73) u90 90)⟩,⟨Z2189,(R Z6084 u108 108),Z2189,Z2189⟩,⟨Z3177,Z7026,Z3177,Z3177⟩,(R Z4327 u96 96)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4716,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1513,(R Z5608 u102 102),Z1513,Z1513⟩,⟨(R u49 Z2515 49),(R Z6562 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3455,Z7446,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z737 15),(R Z5179 u78 78),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1845,(R Z5752 u96 96),Z1845,Z1845⟩,⟨(R u49 Z2705 49),(R (R Z6748 u68 68) u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3661,(R Z7668 u108 108),Z3661,Z3661⟩⟩,⟨⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z5287,(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R u8 Z2034 8),Z5902,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u106 Z3003 106),(R Z6911 u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3859,Z7819,Z3859,Z3859⟩⟩,⟨⟨Z1355,Z5497,Z1355,Z1355⟩,⟨Z2247,(R Z6211 u82 82),Z2247,Z2247⟩,⟨(R Z3224 u118 118),(R Z7217 u82 82),(R Z3224 u118 118),(R Z3224 u118 118)⟩,(R Z4414 u90 90)⟩⟩,⟨⟨⟨(R u79 Z341 79),(R Z5072 u78 78),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5654 u96 96) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2541,Z6604,Z2541,Z2541⟩,⟨Z3501,(R Z7576 u118 118),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z757 79),Z5219,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1918 u102 102),Z5783,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2779 u22 22),(R Z6808 u68 68),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3699,Z7717,Z3699,Z3699⟩⟩,⟨⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),Z5311,(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2051,(R Z5991 u68 68),Z2051,Z2051⟩,⟨(R u127 Z3062 127),(R Z6977 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3882⟩,⟨⟨Z1393,(R Z5522 u90 90),Z1393,Z1393⟩,⟨Z2338,Z6260,Z2338,Z2338⟩,⟨(R u127 Z3249 127),(R Z7237 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩,Z4512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4532 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1399,(R (R Z5532 u90 90) u96 96),Z1399,Z1399⟩,⟨Z2347,Z6290,Z2347,Z2347⟩,⟨(R u127 Z3254 127),(R Z7248 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R Z5093 u78 78) u102 102),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5662 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2550 49),Z6616,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3524,Z7588,Z3524,Z3524⟩⟩,⟨⟨(R u15 (R u8 Z767 8) 15),(R (R Z5224 u90 90) u96 96),(R u15 (R u8 Z767 8) 15),(R u15 (R u8 Z767 8) 15)⟩,⟨Z1925,(R Z5790 u102 102),Z1925,Z1925⟩,⟨(R u63 Z2826 63),(R Z6817 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3716,(R Z7736 u108 108),Z3716,Z3716⟩⟩,⟨⟨(R u24 Z1130 24),(R (R Z5422 u90 90) u102 102),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z5999 u68 68),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨Z3087,(R Z6987 u108 108),Z3087,Z3087⟩,(R Z4132 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4592 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1452,(R (R Z5556 u90 90) u102 102),Z1452,Z1452⟩,⟨(R u106 Z2386 106),(R Z6430 u108 108),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3272 63),(R (R Z7273 u82 82) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5116 u78 78) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1789,(R Z5715 u96 96),Z1789,Z1789⟩,⟨(R u113 Z2633 113),Z6659,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3586,Z7622,Z3586,Z3586⟩⟩,⟨⟨Z922,(R Z5247 u96 96),Z922,Z922⟩,⟨Z1941,(R Z5815 u102 102),Z1941,Z1941⟩,⟨(R u116 Z2902 116),(R (R Z6846 u68 68) u118 118),(R u116 Z2902 116),(R u116 Z2902 116)⟩,⟨Z3747,(R Z7759 u108 108),Z3747,Z3747⟩⟩,⟨⟨(R u24 (R u8 Z1201 8) 24),(R (R Z5455 u96 96) u102 102),(R u24 (R u8 Z1201 8) 24),(R u24 (R u8 Z1201 8) 24)⟩,⟨(R u106 Z2167 106),Z6042,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3140 63),Z7010,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4212 u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4678,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1496,(R Z5586 u90 90),Z1496,Z1496⟩,⟨Z2494,Z6536,Z2494,Z2494⟩,⟨Z3326,(R Z7365 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R Z694 u10 10),(R Z5154 u78 78),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1822,(R Z5739 u96 96),Z1822,Z1822⟩,⟨(R u116 Z2690 116),(R Z6718 u68 68),(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3637,Z7651,Z3637,Z3637⟩⟩,⟨⟨Z970,Z5273,Z970,Z970⟩,⟨Z2015,Z5858,Z2015,Z2015⟩,⟨Z2965,(R (R (R Z6876 u68 68) u108 108) u118 118),Z2965,Z2965⟩,⟨Z3817,(R Z7798 u108 108),Z3817,Z3817⟩⟩,⟨⟨Z1295,(R Z5477 u102 102),Z1295,Z1295⟩,⟨Z2205,(R Z6096 u118 118),Z2205,Z2205⟩,⟨Z3199,(R Z7036 u118 118),Z3199,Z3199⟩,Z4356⟩⟩,⟨⟨⟨(R u8 Z249 8),(R Z5058 u78 78),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1553,(R Z5623 u102 102),Z1553,Z1553⟩,⟨(R u113 Z2528 113),Z6571,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3463,(R Z7472 u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z745 79),(R Z5188 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1871,(R Z5758 u102 102),Z1871,Z1871⟩,⟨(R u113 Z2739 113),(R (R Z6757 u68 68) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3672,(R Z7681 u108 108),Z3672,Z3672⟩⟩,⟨⟨(R u86 Z1051 86),Z5300,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u8 Z2039 8),(R (R Z5962 u68 68) u82 82),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u63 Z3024 63),Z6960,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3864,(R Z7828 u118 118),Z3864,Z3864⟩⟩,⟨⟨Z1369,Z5505,Z1369,Z1369⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z6220 u82 82),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨(R Z3229 u118 118),(R Z7223 u82 82),(R Z3229 u118 118),(R Z3229 u118 118)⟩,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4544 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1407,(R (R Z5537 u90 90) u96 96),Z1407,Z1407⟩,⟨Z2352,Z6318,Z2352,Z2352⟩,⟨(R u127 Z3259 127),(R (R Z7252 u82 82) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u24 (R u8 Z373 8) 24),(R Z5101 u78 78),(R u24 (R u8 Z373 8) 24),(R u24 (R u8 Z373 8) 24)⟩,⟨(R Z1733 u42 42),(R Z5677 u102 102),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2575 113),Z6631,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3553,(R Z7595 u118 118),Z3553,Z3553⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5229 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1929,(R Z5802 u102 102),Z1929,Z1929⟩,⟨(R u127 Z2841 127),(R Z6821 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3725,Z7741,Z3725,Z3725⟩⟩,⟨⟨(R Z1176 u88 88),(R Z5428 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2082 u72 72) u102 102),(R Z6008 u68 68),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R Z3095 u52 52),Z6994,(R Z3095 u52 52),(R Z3095 u52 52)⟩,(R (R Z4148 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4604 u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1468,(R Z5564 u90 90),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6455,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3292 127),(R Z7282 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R Z5135 u78 78),(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1798,(R (R Z5720 u96 96) u102 102),Z1798,Z1798⟩,⟨(R u116 Z2678 116),(R Z6675 u108 108),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3595,Z7633,Z3595,Z3595⟩⟩,⟨⟨Z948,Z5256,Z948,Z948⟩,⟨Z1948,Z5825,Z1948,Z1948⟩,⟨(R u49 Z2921 49),(R (R Z6854 u68 68) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3759,(R Z7768 u118 118),Z3759,Z3759⟩⟩,⟨⟨Z1236,(R Z5460 u96 96),Z1236,Z1236⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6063,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u127 Z3154 127),Z7015,(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4238⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4688,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1501,(R Z5600 u96 96),Z1501,Z1501⟩,⟨(R Z2503 u108 108),Z6544,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3359,(R Z7381 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5161 u78 78) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1829,(R Z5744 u96 96),Z1829,Z1829⟩,⟨(R u116 Z2694 116),(R Z6723 u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3644,(R Z7658 u118 118),Z3644,Z3644⟩⟩,⟨⟨(R u24 Z976 24),(R Z5279 u102 102),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2025,Z5864,Z2025,Z2025⟩,⟨Z2987,(R Z6904 u82 82),Z2987,Z2987⟩,⟨Z3830,(R Z7806 u118 118),Z3830,Z3830⟩⟩,⟨⟨Z1303,Z5483,Z1303,Z1303⟩,⟨Z2229,(R Z6184 u82 82),Z2229,Z2229⟩,⟨Z3209,(R (R Z7183 u82 82) u108 108),Z3209,Z3209⟩,(R Z4384 u90 90)⟩⟩,⟨⟨⟨(R (R (R (R Z295 u66 66) u72 72) u78 78) u102 102),(R Z5063 u78 78),(R (R (R (R Z295 u66 66) u72 72) u78 78) u102 102),(R (R (R (R Z295 u66 66) u72 72) u78 78) u102 102)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5639,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2532 113),(R Z6583 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3489,Z7567,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z749 79),(R Z5208 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1894,Z5774,Z1894,Z1894⟩,⟨(R Z2750 u118 118),(R Z6766 u68 68),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3683,Z7690,Z3683,Z3683⟩⟩,⟨⟨(R u86 Z1058 86),Z5304,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2044,(R Z5968 u68 68),Z2044,Z2044⟩,⟨(R u127 Z3045 127),(R Z6969 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3874⟩,⟨⟨Z1376,(R (R Z5510 u90 90) u96 96),Z1376,Z1376⟩,⟨Z2312,Z6242,Z2312,Z2312⟩,⟨(R u63 Z3235 63),(R Z7229 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4560,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1418 u12 12),(R (R Z5541 u90 90) u96 96),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2362,Z6334,Z2362,Z2362⟩,⟨Z3264,(R Z7258 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5105 u78 78) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1737 u42 42),Z5694,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2608 49),Z6638,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3572,Z7599,Z3572,Z3572⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5233 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1933,(R Z5807 u102 102),Z1933,Z1933⟩,⟨(R u127 Z2850 127),(R Z6828 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3735,(R Z7746 u118 118),Z3735,Z3735⟩⟩,⟨⟨Z1181,Z5433,Z1181,Z1181⟩,⟨(R Z2107 u42 42),(R Z6015 u68 68),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u116 Z3106 116),(R Z6999 u118 118),(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4616 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1479,(R Z5577 u90 90),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6496,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3298 127),(R (R Z7292 u82 82) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5142 u78 78) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1812,(R (R Z5724 u96 96) u102 102),Z1812,Z1812⟩,⟨(R u116 Z2682 116),(R Z6686 u108 108),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3615,Z7642,Z3615,Z3615⟩⟩,⟨⟨Z952,(R Z5262 u96 96),Z952,Z952⟩,⟨Z2001,Z5833,Z2001,Z2001⟩,⟨(R u113 Z2946 113),(R (R Z6861 u68 68) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3763,Z7776,Z3763,Z3763⟩⟩,⟨⟨(R (R Z1282 u73 73) u90 90),(R Z5464 u102 102),(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨(R u106 (R u74 Z2181 74) 106),Z6076,(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R u127 Z3165 127),(R Z7020 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4704,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1507,(R Z5605 u96 96),Z1507,Z1507⟩,⟨(R u49 Z2510 49),(R Z6552 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3451,Z7425,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z732 15),(R Z5168 u78 78),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1839 u52 52),(R Z5748 u96 96),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2698 116),(R Z6727 u68 68),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3651,Z7663,Z3651,Z3651⟩⟩,⟨⟨Z984,(R Z5283 u102 102),Z984,Z984⟩,⟨Z2030,Z5870,Z2030,Z2030⟩,⟨(R u106 Z2994 106),(R Z6908 u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3849,(R Z7813 u118 118),Z3849,Z3849⟩⟩,⟨⟨Z1341,Z5487,Z1341,Z1341⟩,⟨(R Z2238 u108 108),(R Z6196 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3216,(R (R Z7197 u82 82) u108 108),Z3216,Z3216⟩,(R Z4404 u90 90)⟩⟩,⟨⟨⟨(R u15 Z318 15),(R Z5069 u78 78),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 Z1624 24),Z5650,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2537 113),(R Z6595 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3496,Z7572,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z753 79),(R Z5213 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1912,Z5779,Z1912,Z1912⟩,⟨(R Z2776 u22 22),(R Z6786 u68 68),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3689,(R Z7713 u108 108),Z3689,Z3689⟩⟩,⟨⟨Z1075,Z5308,Z1075,Z1075⟩,⟨(R u8 Z2048 8),(R Z5980 u68 68),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u127 Z3056 127),Z6974,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3879⟩,⟨⟨Z1389,(R Z5519 u90 90),Z1389,Z1389⟩,⟨Z2319,Z6252,Z2319,Z2319⟩,⟨(R u63 Z3241 63),(R (R Z7233 u82 82) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4576,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u76 Z1430 76),(R Z5550 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2369 u42 42),Z6412,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3268 63),(R Z7266 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5111 u78 78) u90 90),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1770,(R Z5711 u96 96),Z1770,Z1770⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6648 u118 118),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3579,Z7612,Z3579,Z3579⟩⟩,⟨⟨(R Z887 u22 22),(R Z5238 u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1937,(R Z5811 u102 102),Z1937,Z1937⟩,⟨(R u24 Z2874 24),(R Z6840 u68 68),(R u24 Z2874 24),(R u24 Z2874 24)⟩,⟨Z3741,(R Z7752 u118 118),Z3741,Z3741⟩⟩,⟨⟨(R u24 (R u8 Z1190 8) 24),Z5442,(R u24 (R u8 Z1190 8) 24),(R u24 (R u8 Z1190 8) 24)⟩,⟨(R u106 Z2112 106),(R Z6027 u68 68),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z3120 u108 108),(R Z7004 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R u8 Z154 8),Z4634,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1490,(R Z5582 u90 90),Z1490,Z1490⟩,⟨Z2476,(R Z6514 u108 108),Z2476,Z2476⟩,⟨Z3319,Z7336,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5146 u78 78) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1817,(R Z5729 u96 96),Z1817,Z1817⟩,⟨(R u116 Z2686 116),(R Z6695 u118 118),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3620,Z7646,Z3620,Z3620⟩⟩,⟨⟨Z965,(R Z5266 u96 96),Z965,Z965⟩,⟨Z2007,Z5854,Z2007,Z2007⟩,⟨(R u113 Z2955 113),(R (R Z6867 u68 68) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3810,Z7781,Z3810,Z3810⟩⟩,⟨⟨Z1289,Z5470,Z1289,Z1289⟩,⟨Z2191,Z6086,Z2191,Z2191⟩,⟨Z3194,(R Z7027 u108 108),Z3194,Z3194⟩,(R Z4328 u96 96)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4720,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1516,Z5614,Z1516,Z1516⟩,⟨(R u49 Z2524 49),(R Z6563 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,(R Z7456 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z741 15),(R Z5183 u78 78),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u116 Z1847 116),(R Z5753 u102 102),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u49 Z2706 49),(R (R Z6751 u68 68) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3665,Z7669,Z3665,Z3665⟩⟩,⟨⟨Z1023,Z5288,Z1023,Z1023⟩,⟨Z2035,Z5911,Z2035,Z2035⟩,⟨(R u106 Z3005 106),(R (R Z6912 u82 82) u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩,⟨Z3860,Z7822,Z3860,Z3860⟩⟩,⟨⟨Z1363,Z5498,Z1363,Z1363⟩,⟨Z2248,(R Z6212 u82 82),Z2248,Z2248⟩,⟨(R Z3225 u118 118),(R Z7218 u82 82),(R Z3225 u118 118),(R Z3225 u118 118)⟩,(R Z4416 u90 90)⟩⟩,⟨⟨⟨(R u79 Z343 79),(R (R Z5088 u78 78) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5655 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2546 49),(R Z6610 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3505,Z7577,Z3505,Z3505⟩⟩,⟨⟨(R u15 (R u8 Z760 8) 15),Z5220,(R u15 (R u8 Z760 8) 15),(R u15 (R u8 Z760 8) 15)⟩,⟨(R Z1919 u102 102),Z5785,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2806,(R Z6809 u68 68),Z2806,Z2806⟩,⟨Z3701,(R Z7726 u108 108),Z3701,Z3701⟩⟩,⟨⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5312,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2061,(R Z5992 u68 68),Z2061,Z2061⟩,⟨(R u127 Z3063 127),Z6978,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3884⟩,⟨⟨Z1394,(R (R Z5523 u90 90) u102 102),Z1394,Z1394⟩,⟨Z2342,(R Z6274 u108 108),Z2342,Z2342⟩,⟨(R u127 Z3250 127),(R Z7241 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4516 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4536 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1401,(R (R (R Z5533 u90 90) u96 96) u102 102),Z1401,Z1401⟩,⟨Z2348,Z6292,Z2348,Z2348⟩,⟨(R u127 Z3255 127),(R Z7249 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u8 Z366 8),(R Z5098 u78 78),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5663 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2551 49),(R Z6622 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3525,Z7590,Z3525,Z3525⟩⟩,⟨⟨(R u15 Z768 15),(R Z5225 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1926,(R Z5791 u102 102),Z1926,Z1926⟩,⟨(R u127 Z2834 127),(R Z6818 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3719,Z7737,Z3719,Z3719⟩⟩,⟨⟨Z1155,(R Z5423 u90 90),Z1155,Z1155⟩,⟨(R (R Z2079 u72 72) u102 102),(R Z6003 u68 68),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R Z3092 u52 52),Z6991,(R Z3092 u52 52),(R Z3092 u52 52)⟩,(R (R Z4136 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4598 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1453,(R (R Z5557 u90 90) u102 102),Z1453,Z1453⟩,⟨(R (R Z2398 u78 78) u102 102),(R Z6432 u108 108),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u63 Z3273 63),(R Z7274 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5127 u78 78) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1791,(R Z5716 u96 96),Z1791,Z1791⟩,⟨(R u113 Z2634 113),(R Z6667 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3589,(R Z7626 u108 108),Z3589,Z3589⟩⟩,⟨⟨Z938,(R Z5249 u102 102),Z938,Z938⟩,⟨Z1942,(R Z5816 u102 102),Z1942,Z1942⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6847 u68 68),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3749,(R (R Z7761 u108 108) u118 118),Z3749,Z3749⟩⟩,⟨⟨(R u24 (R u8 Z1202 8) 24),(R Z5456 u96 96),(R u24 (R u8 Z1202 8) 24),(R u24 (R u8 Z1202 8) 24)⟩,⟨(R u106 Z2168 106),Z6050,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3151 127),(R Z7011 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4216⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4680,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1497,(R Z5587 u96 96),Z1497,Z1497⟩,⟨Z2495,Z6539,Z2495,Z2495⟩,⟨Z3328,Z7377,Z3328,Z3328⟩⟩,⟨⟨Z695,(R Z5156 u78 78),Z695,Z695⟩,⟨Z1823,(R Z5740 u96 96),Z1823,Z1823⟩,⟨(R u116 Z2691 116),(R Z6719 u68 68),(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3639,Z7652,Z3639,Z3639⟩⟩,⟨⟨(R u24 Z971 24),Z5274,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2016,Z5859,Z2016,Z2016⟩,⟨Z2978,(R (R Z6877 u68 68) u108 108),Z2978,Z2978⟩,⟨Z3823,Z7799,Z3823,Z3823⟩⟩,⟨⟨Z1297,(R Z5478 u102 102),Z1297,Z1297⟩,⟨Z2210,Z6098,Z2210,Z2210⟩,⟨Z3200,(R Z7176 u82 82),Z3200,Z3200⟩,Z4360⟩⟩,⟨⟨⟨(R u8 Z258 8),(R (R Z5059 u78 78) u90 90),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5624 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2529 113),Z6575,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3465,Z7473,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z746 79),(R Z5189 u78 78),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1873,(R Z5759 u102 102),Z1873,Z1873⟩,⟨(R u113 Z2743 113),(R (R (R Z6759 u68 68) u82 82) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3675,(R Z7683 u118 118),Z3675,Z3675⟩⟩,⟨⟨(R u86 Z1052 86),Z5301,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u8 Z2040 8),(R (R Z5963 u68 68) u82 82),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u63 Z3025 63),Z6961,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3866,Z7829,Z3866,Z3866⟩⟩,⟨⟨Z1370,Z5506,Z1370,Z1370⟩,⟨(R (R Z2266 u12 12) u42 42),(R (R Z6226 u82 82) u118 118),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u63 Z3232 63),(R Z7226 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4548 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1409,(R (R Z5538 u90 90) u96 96),Z1409,Z1409⟩,⟨Z2356,Z6323,Z2356,Z2356⟩,⟨(R u127 Z3260 127),(R (R Z7255 u82 82) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u8 Z375 8),(R (R Z5102 u78 78) u90 90),(R u8 Z375 8),(R u8 Z375 8)⟩,⟨(R Z1734 u42 42),(R Z5678 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2594,(R Z6634 u108 108),Z2594,Z2594⟩,⟨Z3555,Z7596,Z3555,Z3555⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5230 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1930,(R Z5803 u102 102),Z1930,Z1930⟩,⟨(R u127 Z2846 127),(R Z6822 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3726,Z7742,Z3726,Z3726⟩⟩,⟨⟨(R Z1177 u88 88),(R Z5429 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2083,(R (R Z6009 u68 68) u108 108),Z2083,Z2083⟩,⟨(R Z3096 u52 52),Z6995,(R Z3096 u52 52),(R Z3096 u52 52)⟩,(R Z4152 u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4606 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1470,(R Z5572 u90 90),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6474 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3293 127),(R (R (R Z7285 u82 82) u108 108) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z618,(R Z5137 u78 78),Z618,Z618⟩,⟨Z1799,(R (R Z5721 u96 96) u102 102),Z1799,Z1799⟩,⟨(R u116 Z2679 116),(R (R Z6682 u108 108) u118 118),(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3596,Z7636,Z3596,Z3596⟩⟩,⟨⟨Z949,(R Z5258 u96 96),Z949,Z949⟩,⟨Z1977,Z5828,Z1977,Z1977⟩,⟨(R u49 Z2932 49),(R Z6855 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3760,(R Z7771 u108 108),Z3760,Z3760⟩⟩,⟨⟨Z1259,(R Z5461 u96 96),Z1259,Z1259⟩,⟨(R u106 (R u74 Z2172 74) 106),Z6064,(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨(R u127 Z3162 127),Z7016,(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4240⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4692,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1503,(R Z5602 u96 96),Z1503,Z1503⟩,⟨Z2504,Z6547,Z2504,Z2504⟩,⟨Z3378,Z7382,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5162 u78 78) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1831,(R Z5745 u96 96),Z1831,Z1831⟩,⟨(R u116 Z2695 116),(R Z6724 u68 68),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3645,Z7660,Z3645,Z3645⟩⟩,⟨⟨Z978,(R Z5280 u102 102),Z978,Z978⟩,⟨Z2027,Z5865,Z2027,Z2027⟩,⟨(R Z2989 u42 42),(R Z6905 u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3842,Z7807,Z3842,Z3842⟩⟩,⟨⟨Z1306,Z5484,Z1306,Z1306⟩,⟨Z2235,(R Z6192 u82 82),Z2235,Z2235⟩,⟨Z3210,(R Z7193 u82 82),Z3210,Z3210⟩,(R (R Z4388 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u15 (R u8 Z308 8) 15),(R (R Z5064 u78 78) u102 102),(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5640,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2533 113),(R Z6584 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3491,Z7568,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z750 79),Z5210,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1896,Z5775,Z1896,Z1896⟩,⟨Z2755,(R Z6767 u68 68),Z2755,Z2755⟩,⟨Z3684,Z7696,Z3684,Z3684⟩⟩,⟨⟨(R u86 Z1059 86),Z5305,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u8 Z2045 8),(R Z5971 u68 68),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u127 Z3049 127),Z6970,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3875⟩,⟨⟨Z1381,(R Z5511 u90 90),Z1381,Z1381⟩,⟨Z2316,Z6244,Z2316,Z2316⟩,⟨(R u63 Z3237 63),(R Z7230 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4568,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1419 u12 12),(R Z5545 u90 90),(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨Z2363,(R Z6342 u118 118),Z2363,Z2363⟩,⟨(R u63 Z3265 63),(R (R Z7260 u82 82) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z512,(R (R (R Z5106 u78 78) u90 90) u102 102),Z512,Z512⟩,⟨(R u106 Z1752 106),Z5699,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2609 49),Z6639,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3574,(R Z7600 u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5234 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1934,(R Z5808 u102 102),Z1934,Z1934⟩,⟨(R u127 Z2852 127),(R Z6832 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3737,Z7747,Z3737,Z3737⟩⟩,⟨⟨(R u24 Z1187 24),Z5439,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R Z2108 u42 42),(R Z6016 u68 68),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u116 Z3108 116),Z7000,(R u116 Z3108 116),(R u116 Z3108 116)⟩,(R Z4172 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4620 u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1480,(R Z5578 u90 90),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6500,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3316 u96 96),Z7325,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5143 u78 78) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1813,(R Z5726 u96 96),Z1813,Z1813⟩,⟨(R u116 Z2683 116),(R Z6687 u108 108),(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3616,Z7643,Z3616,Z3616⟩⟩,⟨⟨Z960,(R Z5263 u96 96),Z960,Z960⟩,⟨Z2002,Z5834,Z2002,Z2002⟩,⟨(R u113 Z2947 113),(R Z6863 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3764,(R Z7777 u108 108),Z3764,Z3764⟩⟩,⟨⟨(R Z1283 u90 90),Z5467,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 (R u74 Z2182 74) 106),(R Z6082 u108 108),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u127 Z3166 127),Z7021,(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4252⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4708,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1510,(R Z5606 u96 96),Z1510,Z1510⟩,⟨(R u49 Z2511 49),Z6555,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3452,Z7428,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z734 15),(R Z5169 u78 78),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1843 u52 52),(R Z5750 u96 96),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2699 116),(R (R Z6729 u68 68) u118 118),(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3654,(R Z7665 u118 118),Z3654,Z3654⟩⟩,⟨⟨(R u24 Z987 24),(R Z5284 u102 102),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2032,Z5871,Z2032,Z2032⟩,⟨(R u106 Z2997 106),(R Z6909 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3854,(R Z7817 u118 118),Z3854,Z3854⟩⟩,⟨⟨Z1343,Z5495,Z1343,Z1343⟩,⟨(R Z2240 u108 108),(R Z6200 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3219,(R Z7215 u82 82),Z3219,Z3219⟩,(R Z4408 u90 90)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z5070 u78 78),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1629,Z5652,Z1629,Z1629⟩,⟨(R u113 Z2538 113),Z6600,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3498,(R Z7573 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z754 79),Z5216,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1913,Z5780,Z1913,Z1913⟩,⟨(R Z2777 u22 22),(R (R Z6788 u68 68) u108 108),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3690,Z7714,Z3690,Z3690⟩⟩,⟨⟨(R u86 Z1110 86),Z5309,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u8 Z2049 8),(R Z5988 u68 68),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u127 Z3057 127),Z6975,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3880⟩,⟨⟨Z1390,(R Z5520 u90 90),Z1390,Z1390⟩,⟨Z2326,Z6254,Z2326,Z2326⟩,⟨(R u63 Z3247 63),(R Z7234 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4504⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4580,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u76 Z1440 76),(R (R Z5553 u90 90) u102 102),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u106 Z2375 106),Z6416,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3269 63),(R (R Z7267 u82 82) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5112 u78 78) u90 90),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1786,(R Z5712 u96 96),Z1786,Z1786⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6651,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3581,(R Z7613 u108 108),Z3581,Z3581⟩⟩,⟨⟨Z888,Z5243,Z888,Z888⟩,⟨Z1938,(R Z5812 u102 102),Z1938,Z1938⟩,⟨(R u24 Z2875 24),(R Z6841 u68 68),(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3742,Z7753,Z3742,Z3742⟩⟩,⟨⟨(R u24 Z1191 24),(R Z5443 u96 96),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u106 Z2115 106),(R Z6028 u68 68),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3124,(R Z7007 u118 118),Z3124,Z3124⟩,(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4636,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1492,(R Z5583 u90 90),Z1492,Z1492⟩,⟨Z2477,(R Z6516 u108 108),Z2477,Z2477⟩,⟨Z3320,(R Z7338 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R (R Z669 u73 73) u78 78),(R (R Z5147 u78 78) u96 96),(R (R Z669 u73 73) u78 78),(R (R Z669 u73 73) u78 78)⟩,⟨Z1818,(R Z5730 u96 96),Z1818,Z1818⟩,⟨(R u116 Z2687 116),(R Z6696 u118 118),(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3632,(R Z7647 u108 108),Z3632,Z3632⟩⟩,⟨⟨Z966,(R Z5267 u96 96),Z966,Z966⟩,⟨Z2009,Z5855,Z2009,Z2009⟩,⟨(R u113 Z2956 113),(R Z6868 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3811,(R Z7782 u108 108),Z3811,Z3811⟩⟩,⟨⟨Z1290,Z5471,Z1290,Z1290⟩,⟨Z2192,Z6088,Z2192,Z2192⟩,⟨Z3195,(R (R Z7029 u108 108) u118 118),Z3195,Z3195⟩,Z4332⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4724,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1519,Z5615,Z1519,Z1519⟩,⟨(R u113 Z2525 113),(R Z6564 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3458,Z7460,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z742 79),(R Z5185 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u116 Z1850 116),(R Z5755 u102 102),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u49 Z2707 49),(R (R Z6752 u68 68) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3666,(R Z7671 u118 118),Z3666,Z3666⟩⟩,⟨⟨(R Z1045 u22 22),Z5289,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2036,Z5915,Z2036,Z2036⟩,⟨(R u106 Z3008 106),(R (R Z6915 u82 82) u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩,⟨Z3861,(R Z7823 u108 108),Z3861,Z3861⟩⟩,⟨⟨Z1364,Z5500,Z1364,Z1364⟩,⟨Z2250,(R (R Z6214 u82 82) u108 108),Z2250,Z2250⟩,⟨Z3226,(R Z7220 u82 82),Z3226,Z3226⟩,(R Z4420 u90 90)⟩⟩,⟨⟨⟨(R u79 Z344 79),(R Z5089 u78 78),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5657 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),(R Z6611 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3506,Z7581,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z761 15),Z5221,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1920 u102 102),Z5786,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2814 63),(R Z6811 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3703,Z7729,Z3703,Z3703⟩⟩,⟨⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R Z5418 u90 90),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2062,(R Z5994 u68 68),Z2062,Z2062⟩,⟨Z3068,(R Z6980 u118 118),Z3068,Z3068⟩,Z3885⟩,⟨⟨Z1395,(R Z5529 u90 90),Z1395,Z1395⟩,⟨Z2343,(R Z6276 u108 108),Z2343,Z2343⟩,⟨(R u127 Z3251 127),(R (R Z7243 u82 82) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R (R Z4518 u96 96) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27229 ok27229)

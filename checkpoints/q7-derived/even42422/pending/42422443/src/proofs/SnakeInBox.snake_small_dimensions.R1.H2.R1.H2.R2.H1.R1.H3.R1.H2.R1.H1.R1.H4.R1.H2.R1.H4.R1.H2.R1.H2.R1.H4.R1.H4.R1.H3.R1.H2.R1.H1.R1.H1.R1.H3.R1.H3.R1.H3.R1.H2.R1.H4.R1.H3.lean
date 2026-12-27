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
private def s22126 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008913530592428078) (lf 57349) (lf 57349)) (node (lf 1466419) (lf 1008926169741606964) (lf 1466419) (lf 1466419)) (node (lf 14832787653) (lf 936825693675814920) (lf 14832787653) (lf 14832787653)) (node (lf 16712130745) (lf 120953527566372) (lf 16712130745) (lf 16712130745))) (node (node (lf 1946263563) (lf 1080983770423492698) (lf 1946263563) (lf 1946263563)) (node (lf 16711622825) (lf 1135043453861691468) (lf 16711622825) (lf 16711622825)) (node (lf 68725718491165) (lf 1098979471933243400) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249018081) (lf 7231970454783723536440) (lf 17249018081) (lf 17249018081))) (node (node (lf 12282159239) (lf 9150566931048665137180) (lf 12282159239) (lf 12282159239)) (node (lf 56630151028807) (lf 122604942622732) (lf 56630151028807) (lf 56630151028807)) (node (lf 1876165) (lf 7674674273965792755724) (lf 1876165) (lf 1876165)) (node (lf 3522875) (lf 8117504252211544850506) (lf 3522875) (lf 3522875))) (node (node (lf 29139809902597) (lf 963865983540690990) (lf 29139809902597) (lf 29139809902597)) (node (lf 51132727140365) (lf 990895278490615868) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040911023) (lf 846758101054357524) (lf 16040911023) (lf 16040911023)) (lf 3482023))) (node (node (node (lf 1597575) (lf 131954482479156) (lf 1597575) (lf 1597575)) (node (lf 64325524299827) (lf 900822185156345914) (lf 64325524299827) (lf 64325524299827)) (node (lf 1761367) (lf 81371108376584) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 909818391442309158) (lf 16846250171) (lf 16846250171))) (node (node (lf 13892706443) (lf 783712100559470620) (lf 13892706443) (lf 13892706443)) (node (lf 1126003273486450858) (lf 8855446081551400173658) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 794719) (lf 909835981346619400) (lf 794719) (lf 794719)) (node (lf 3293449) (lf 936849884811231288) (lf 3293449) (lf 3293449))) (node (node (lf 14698111123) (lf 92364077432872) (lf 14698111123) (lf 14698111123)) (node (lf 8486466157489772093634) (lf 990873288258060308) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175128777) (lf 7674737324360576057356) (lf 16175128777) (lf 16175128777)) (lf 3244363)) (node (node (lf 100616656707719) (lf 9150485876150976970798) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405532717199) (lf 107759388057668) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662547) (lf 882796790993436708) (lf 16443662547) (lf 16443662547)) (lf 3506557))) (node (node (node (lf 4630814725) (lf 1116999922454822970) (lf 4630814725) (lf 4630814725)) (node (lf 93694038668630720082395158) (lf 1008916274136842312) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 66526963769417) (lf 828753594659684360) (lf 66526963769417) (lf 66526963769417)) (node (lf 141304224719037) (lf 7305739413381651562546) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5570256915) (lf 1008892084880834588) (lf 5570256915) (lf 5570256915)) (node (lf 16980091037) (lf 122608163454984) (lf 16980091037) (lf 16980091037)) (node (lf 1153045214564942032) (lf 7248478216) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3408159) (lf 7453376426261984362564) (lf 3408159) (lf 3408159))) (node (node (lf 121506572230797) (lf 8264979106917989695528) (lf 121506572230797) (lf 121506572230797)) (node (lf 114912455614661) (lf 122610311200804) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117024664285675688) (lf 76973062422540) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3277145)) (node (node (lf 3825541129) (lf 1008906378532012084) (lf 3825541129) (lf 3825541129)) (node (lf 5436448841) (lf 945866978798223434) (lf 5436448841) (lf 5436448841)) (node (lf 13724936103172250566708) (lf 1098976173398310948) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 900827138327379996))) (node (node (node (lf 891803995751956615) (lf 136352529055820) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 66524279136297) (lf 981897974504865868) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003407790235) (lf 882803388063301640) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056415) (lf 891810588660383794) (lf 2056415) (lf 2056415))) (node (node (lf 10182836931262867980292) (lf 981870486714155036) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1614019) (lf 134155384815624) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 936825693676011532) (lf 1990887) (lf 1990887)) (node (lf 3244337) (lf 945863681135755332) (lf 3244337) (lf 3244337))) (node (node (lf 1269903) (lf 8855401018067335692328) (lf 1269903) (lf 1269903)) (node (lf 1053955576127045770) (lf 1004410480989077554) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13429788191944845590604) (lf 7748398204264028389396) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3473761)) (node (node (lf 1392780) (lf 1080973869248479284) (lf 1392780) (lf 1392780)) (node (lf 131956429430990) (lf 990907373118521426) (lf 131956429430990) (lf 131956429430990)) (node (lf 16712130743) (lf 107759387836452) (lf 16712130743) (lf 16712130743)) (lf 900827139132686376)))) (node (node (node (node (lf 90119) (lf 1116999921649516590) (lf 90119) (lf 90119)) (node (lf 92487031319405306755432466) (lf 1117015860944044084) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14161584277) (lf 1098955282677071880) (lf 14161584277) (lf 14161584277)) (node (lf 1153058410315284664) (lf 7305712385186817523750) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5167620109) (lf 1117024662070427760) (lf 5167620109) (lf 5167620109)) (node (lf 67624059232307) (lf 8265123242996786741326) (lf 67624059232307) (lf 67624059232307)) (node (lf 15101305051) (lf 936852081955274760) (lf 15101305051) (lf 15101305051)) (node (lf 2105569) (lf 7748515317645549535288) (lf 2105569) (lf 2105569))) (node (node (lf 1228948) (lf 9298167905236374257692) (lf 1228948) (lf 1228948)) (node (lf 56630687883271) (lf 765693306889125908) (lf 56630687883271) (lf 56630687883271)) (node (lf 7986798663) (lf 828739304498331660) (lf 7986798663) (lf 7986798663)) (node (lf 3178821) (lf 111057922883658) (lf 3178821) (lf 3178821))) (node (node (lf 88255274414891845003001860) (lf 819750794793762862) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 59928551661581) (lf 909834883244310596) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211053) (lf 7748515297854340235284) (lf 7584211053) (lf 7584211053)) (lf 3342709))) (node (node (node (lf 1597587) (lf 878304194132918326) (lf 1597587) (lf 1597587)) (node (lf 33538930286629) (lf 963872580610654266) (lf 33538930286629) (lf 33538930286629)) (node (lf 65426915254295) (lf 97859890610184) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727732019261) (lf 936839989206581286) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 927837190347636870) (lf 7895990175650529263644) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1548349) (lf 122607492390962) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 1098987168514752520) (lf 1843423) (lf 1843423)) (node (lf 3457297) (lf 7305793462074738245692) (lf 3457297) (lf 3457297))) (node (node (lf 8043618171440365453450) (lf 1008898681950601256) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466157489704943750) (lf 93464864047140) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175112393) (lf 7748542315054057996300) (lf 16175112393) (lf 16175112393)) (lf 3539279)) (node (node (lf 8486285992611741450374) (lf 1116988373153185838) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8781650092566125265038) (lf 909835982755938374) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846315731) (lf 1098969576328445988) (lf 16846315731) (lf 16846315731)) (lf 3408255))) (node (node (node (lf 107762072780933) (lf 981894683016511560) (lf 107762072780933) (lf 107762072780933)) (node (lf 101717107957911) (lf 8265069196502723313736) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549304248486510664) (lf 936839987327189000) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 1153060609606779068) (lf 9002839868166017318962) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12013707411) (lf 837755297698627612) (lf 12013707411) (lf 12013707411)) (node (lf 516143) (lf 122608834625544) (lf 516143) (lf 516143)) (node (lf 942181) (lf 666609713080860684) (lf 942181) (lf 942181)) (node (lf 3195173) (lf 9002902928456405270596) (lf 3195173) (lf 3195173))) (node (node (lf 121508719730837) (lf 7600959370658021179432) (lf 121508719730837) (lf 121508719730837)) (node (lf 114362699792580) (lf 1004400584578973734) (lf 114362699792580) (lf 114362699792580)) (node (lf 7181262891) (lf 1098955282677858316) (lf 7181262891) (lf 7181262891)) (lf 3391835)) (node (node (lf 10994520702000933650442) (lf 927843783054671924) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 62128917192777) (lf 1004423676739420234) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712114405) (lf 945857082320945188) (lf 16712114405) (lf 16712114405)) (lf 981891931620196380))) (node (node (node (lf 5033271307) (lf 1008919579315667022) (lf 5033271307) (lf 5033271307)) (node (lf 11511308765289750364200) (lf 1008923970718318668) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 9224371956933029609626) (lf 945853783786012680) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105473) (lf 8117477217419641045042) (lf 2105473) (lf 2105473))) (node (node (lf 10537312389) (lf 1134992876326453276) (lf 10537312389) (lf 10537312389)) (node (lf 1613893) (lf 1004410478438940684) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 76973061996556) (lf 1925315) (lf 1925315)) (node (lf 3309875) (lf 1098986069003436100) (lf 3309875) (lf 3309875))) (node (node (lf 1826959) (lf 9150566937645734903848) (lf 1826959) (lf 1826959)) (node (lf 51132727140427) (lf 122607492595762) (lf 51132727140427) (lf 51132727140427)) (node (lf 7584211023) (lf 7453286327881157722132) (lf 7584211023) (lf 7584211023)) (lf 3162467)) (node (node (lf 96218744414351) (lf 123151745384500) (lf 96218744414351) (lf 96218744414351)) (node (lf 12470512453668972421186) (lf 7248535640) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577781943) (lf 108857557303332) (lf 16577781943) (lf 16577781943)) (lf 981891932425502760)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13086851124) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1089971177395601554) (lf 1135043453861691444) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16443482261) (lf 801722100888010760) (lf 16443482261) (lf 16443482261)) (node (lf 8255135803) (lf 7231970444888118886438) (lf 8255135803) (lf 8255135803))) (node (node (lf 85771370446980) (lf 756690502795198492) (lf 85771370446980) (lf 85771370446980)) (node (lf 103916399648939) (lf 9150593980134220103758) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832853149) (lf 103361341259784) (lf 14832853149) (lf 14832853149)) (node (lf 3260675) (lf 7674737348549831868472) (lf 3260675) (lf 3260675))) (node (node (lf 1507476) (lf 7379481348182792060968) (lf 1507476) (lf 1507476)) (node (lf 98531217821732469624815622) (lf 882786897200971796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892551) (lf 7453367388276404027404) (lf 1892551) (lf 1892551)) (node (lf 3293509) (lf 8117513262709334491216) (lf 3293509) (lf 3293509))) (node (node (lf 56627600613383) (lf 837765193303277614) (lf 56627600613383) (lf 56627600613383)) (node (lf 100949364644900102929465358) (lf 1004417079266902084) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17248952529) (lf 891794095985967124) (lf 17248952529) (lf 17248952529)) (lf 3449251))) (node (node (node (lf 1409359877) (lf 1080971125167358006) (lf 1409359877) (lf 1409359877)) (node (lf 64325255864357) (lf 1116994970222952506) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553951430) (lf 108856349065224) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68726792364093) (lf 7748461266753439596586) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 663565) (lf 9297942725255005323292) (lf 663565) (lf 663565)) (node (lf 68723570810909) (lf 122605478772744) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843297) (lf 1098989367538040840) (lf 1843297) (lf 1843297)) (node (lf 3293461) (lf 7674737350748855124028) (lf 3293461) (lf 3293461))) (node (node (lf 51129237020685) (lf 7379517376979811090472) (lf 51129237020685) (lf 51129237020685)) (node (lf 40136939708425) (lf 122608700391460) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712081609) (lf 9002920912068589207564) (lf 16712081609) (lf 16712081609)) (lf 3195219)) (node (node (lf 2751782949) (lf 8855446057362144362542) (lf 2751782949) (lf 2751782949)) (node (lf 62127843434573) (lf 108858027212870) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007157) (lf 846774590507466788) (lf 2007157) (lf 2007157)) (lf 3539327))) (node (node (node (lf 4764803079) (lf 1080973874818842696) (lf 4764803079) (lf 4764803079)) (node (lf 135801968418983) (lf 8855419050058031251528) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357961242) (lf 828755793682972680) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007711) (lf 7305793456577180106802) (lf 1007711) (lf 1007711))) (node (node (lf 12013756563) (lf 7600959364060951412764) (lf 12013756563) (lf 12013756563)) (node (lf 17181409464) (lf 115455096930312) (lf 17181409464) (lf 17181409464)) (node (lf 942115) (lf 7748299120674179547148) (lf 942115) (lf 942115)) (node (lf 3326245) (lf 8117477227315245695044) (lf 3326245) (lf 3326245))) (node (node (lf 990895282651873428) (lf 9298059825442386935848) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 99740291179273090748661770) (lf 1004411579695415334) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250155) (lf 882786895388770324) (lf 16846250155) (lf 16846250155)) (lf 3244381)) (node (node (lf 11745452171) (lf 1080966172666970164) (lf 11745452171) (lf 11745452171)) (node (lf 101553901350691461298487368) (lf 114355585351760) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 8121147479) (lf 103359999082532) (lf 8121147479) (lf 8121147479)) (lf 1116999920441557020))) (node (node (node (lf 11476770955) (lf 1135020368882270286) (lf 11476770955) (lf 11476770955)) (node (lf 1515703) (lf 1080983764853276748) (lf 1515703) (lf 1515703)) (node (lf 68725987057755) (lf 1098976173398310920) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034801) (lf 8117504239017405317170) (lf 8658034801) (lf 8658034801))) (node (node (lf 5838659591) (lf 8855364982673246896156) (lf 5838659591) (lf 5838659591)) (node (lf 11953940559313576148996) (lf 936825694683004940) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876069) (lf 7231925394598193938444) (lf 1876069) (lf 1876069)) (node (lf 3506487) (lf 7748569368537659473990) (lf 3506487) (lf 3506487))) (node (node (lf 794657) (lf 9298167911833444024360) (lf 794657) (lf 794657)) (node (lf 42336231399437) (lf 1099000916571226162) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449731119) (lf 9002812830075578630164) (lf 7449731119) (lf 7449731119)) (lf 3178861)) (node (node (lf 130853629149326) (lf 963883575726948404) (lf 130853629149326) (lf 130853629149326)) (node (lf 102158438020456222074355730) (lf 120953527591004) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 70926621122649) (lf 1098989367538040868) (lf 70926621122649) (lf 70926621122649)) (lf 1116999921246863400)))) (node (node (node (node (lf 1335429) (lf 117660831105076) (lf 1335429) (lf 1335429)) (node (lf 31339638579237) (lf 1080963973643862070) (lf 31339638579237) (lf 31339638579237)) (node (lf 134155184259220) (lf 891794094777597960) (lf 134155184259220) (lf 134155184259220)) (node (lf 16980598971) (lf 9002893904764476096550) (lf 16980598971) (lf 16980598971))) (node (node (lf 3154239495) (lf 8264898035527627112476) (lf 3154239495) (lf 3154239495)) (node (lf 138001394393259) (lf 9298140915524447191126) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103322218653) (lf 936856480001851400) (lf 139103322218653) (lf 139103322218653)) (node (lf 3350935) (lf 909828285704781880) (lf 3350935) (lf 3350935))) (node (node (lf 6107389979) (lf 9297942731852075089960) (lf 6107389979) (lf 6107389979)) (node (lf 113812943986823) (lf 945837291984273428) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577781959) (lf 8117450174931155845132) (lf 16577781959) (lf 16577781959)) (node (lf 3260743) (lf 1098992666073038928) (lf 3260743) (lf 3260743))) (node (node (lf 88859811120682653817520134) (lf 9297996778346138517550) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405666967751) (lf 107758515585092) (lf 131405666967751) (lf 131405666967751)) (node (lf 7852679219) (lf 9002947938064399990804) (lf 7852679219) (lf 7852679219)) (lf 3375485))) (node (node (node (lf 2483134469) (lf 927848738104918074) (lf 2483134469) (lf 2483134469)) (node (lf 64325524299797) (lf 9150566947541339553850) (lf 64325524299797) (lf 64325524299797)) (node (lf 9076798001593970114710) (lf 120952453365768) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792886373586534460) (lf 936842186887659562) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1204243) (lf 85767007666204) (lf 1204243) (lf 1204243)) (node (lf 16980091067) (lf 93464864047112) (lf 16980091067) (lf 16980091067)) (node (lf 106390194929471083827036192) (lf 114356457701384) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3473693) (lf 8117504244514963456060) (lf 3473693) (lf 3473693))) (node (node (lf 85837127663780156267462668) (lf 8855256902879259574312) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 48933703852101) (lf 115455096930340) (lf 48933703852101) (lf 48933703852101)) (node (lf 1117024664420122792) (lf 936825695555420172) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3342675)) (node (node (lf 31338833174537) (lf 9298239972726016966702) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436465225) (lf 108858899685446) (lf 5436465225) (lf 5436465225)) (node (lf 112434676557187077582389300) (lf 936846584397053988) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 783715955829489692))) (node (node (node (lf 13355835527) (lf 119859854393420) (lf 13355835527) (lf 13355835527)) (node (lf 1107986675685179542) (lf 9150666034429723279432) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 138003542139083) (lf 93465736462344) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105583) (lf 9002893911361545863218) (lf 2105583) (lf 2105583))) (node (node (lf 1220629) (lf 8855337961075482624028) (lf 1220629) (lf 1220629)) (node (lf 565315) (lf 120952655151112) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 846753699786424332) (lf 1990885) (lf 1990885)) (node (lf 3244331) (lf 936856480538820676) (lf 3244331) (lf 3244331))) (node (node (lf 221207) (lf 1080956277062467624) (lf 221207) (lf 221207)) (node (lf 120410416439435) (lf 882798991828877354) (lf 120410416439435) (lf 120410416439435)) (node (lf 68726792478797) (lf 945837291111481364) (lf 68726792478797) (lf 68726792478797)) (lf 3318163)) (node (node (lf 102816082649227) (lf 927851479636181044) (lf 102816082649227) (lf 102816082649227)) (node (lf 132506252353737) (lf 114356457824336) (lf 132506252353737) (lf 132506252353737)) (node (lf 7986667575) (lf 936856480001851428) (lf 7986667575) (lf 7986667575)) (lf 107213658423336))) (node (node (node (lf 11476885643) (lf 1080981571400237142) (lf 11476885643) (lf 11476885643)) (node (lf 16711622839) (lf 1117015860944044108) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605853) (lf 936849882931986440) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050865) (lf 990889780731117618) (lf 17249050865) (lf 17249050865))) (node (node (lf 1499287) (lf 8265105201110486532124) (lf 1499287) (lf 1499287)) (node (lf 15369543813) (lf 122604942458892) (lf 15369543813) (lf 15369543813)) (node (lf 7852564549) (lf 801717706734059532) (lf 7852564549) (lf 7852564549)) (node (lf 3309881) (lf 945864779305205830) (lf 3309881) (lf 3309881))) (node (node (lf 417827) (lf 837765192095268910) (lf 417827) (lf 417827)) (node (lf 51132727140421) (lf 1004411581171810364) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175194287) (lf 7305757411287486660628) (lf 16175194287) (lf 16175194287)) (lf 3309933)) (node (node (lf 7583686697) (lf 1135020364117164084) (lf 7583686697) (lf 7583686697)) (node (lf 16309248211) (lf 801717702841434120) (lf 16309248211) (lf 16309248211)) (node (lf 13872528070710259515448) (lf 114356457701412) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 819750800632234030))))) (node (node (node (node (node (lf 90117) (lf 1080959579020197934) (lf 90117) (lf 90117)) (node (lf 32439284441139) (lf 1080983764853276724) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443482323) (lf 945832893064773640) (lf 16443482323) (lf 16443482323)) (node (lf 17249018101) (lf 134148204101668) (lf 17249018101) (lf 17249018101))) (node (node (lf 5167489035) (lf 1135026965952036954) (lf 5167489035) (lf 5167489035)) (node (lf 1531963) (lf 8043744299713359953998) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861196) (lf 882808885621522440) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 2105593) (lf 9002857885863061717048) (lf 2105593) (lf 2105593))) (node (node (lf 14429642887) (lf 9298140883638609985564) (lf 14429642887) (lf 14429642887)) (node (lf 43435608825863) (lf 1098955282677751820) (lf 43435608825863) (lf 43435608825863)) (node (lf 16443547845) (lf 7748461250260765179916) (lf 16443547845) (lf 16443547845)) (node (lf 3178813) (lf 936859780415881290) (lf 3178813) (lf 3178813))) (node (node (lf 10773132748219717271556) (lf 1008901980485484590) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 59928820162573) (lf 1099000917242314812) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040714415) (lf 9002857866071852417044) (lf 16040714415) (lf 16040714415)) (lf 3178869))) (node (node (node (lf 1204363) (lf 136347495333923) (lf 1204363) (lf 1204363)) (node (lf 29140480991253) (lf 8265042167208377647162) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106587207) (lf 1098959680723648520) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846119099) (lf 7748569350945473429542) (lf 16846119099) (lf 16846119099))) (node (node (lf 11745222791) (lf 6862972507520915324956) (lf 11745222791) (lf 11745222791)) (node (lf 1126003273486450842) (lf 9150593986731289870426) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 778331) (lf 936857579513495560) (lf 778331) (lf 778331)) (node (lf 3326217) (lf 990893079266000952) (lf 3326217) (lf 3326217))) (node (node (lf 12550627467) (lf 927833887449972776) (lf 12550627467) (lf 12550627467)) (node (lf 7896134315035445444742) (lf 81371108990996) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16711999689) (lf 7748524300655548481548) (lf 16711999689) (lf 16711999689)) (lf 3260747)) (node (node (lf 100617059360903) (lf 9298059828740921819182) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092566125297862) (lf 122608700719172) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662515) (lf 936839987327189028) (lf 16443662515) (lf 16443662515)) (lf 3539325))) (node (node (node (lf 10000375941) (lf 1135014320964337722) (lf 10000375941) (lf 10000375941)) (node (lf 93696104730989123407855638) (lf 1080973869248512072) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691900407449987498056) (lf 846767993437601800) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 139104664395965) (lf 7453313365971596410930) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5570453523) (lf 1080949679992504348) (lf 5570453523) (lf 5570453523)) (node (lf 16980091037) (lf 107758515421192) (lf 16980091037) (lf 16980091037)) (node (lf 140752589668560) (lf 134148203937800) (lf 140752589668560) (lf 140752589668560)) (node (lf 3490079) (lf 7674737355146901635140) (lf 3490079) (lf 3490079))) (node (node (lf 121508719730843) (lf 8855274917277769089064) (lf 121508719730843) (lf 121508719730843)) (node (lf 13490512069) (lf 7248535588) (lf 13490512069) (lf 13490512069)) (node (lf 1925227) (lf 1098955282677694476) (lf 1925227) (lf 1925227)) (lf 3293529)) (node (node (lf 12416524455) (lf 1135007169977434164) (lf 12416524455) (lf 12416524455)) (node (lf 62128917192781) (lf 111057050468426) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712114419) (lf 846777889042399268) (lf 16712114419) (lf 16712114419)) (lf 107212853313564))) (node (node (node (lf 4899282953) (lf 138551552344140) (lf 4899282953) (lf 4899282953)) (node (lf 66524279119913) (lf 1008919572671742028) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956933029675210) (lf 891810587452260360) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023663) (lf 8117459203021131530290) (lf 2023663) (lf 2023663))) (node (node (lf 1243022086335799300) (lf 1008892084881031196) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 1630403) (lf 666609717040283660) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 945832893064970252) (lf 1892547) (lf 1892547)) (node (lf 3326257) (lf 9002956971651933814852) (lf 3326257) (lf 3326257))) (node (node (lf 1826971) (lf 9298122875837170237480) (lf 1826971) (lf 1826971)) (node (lf 1053962173196812426) (lf 1004411580500721714) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13429788193594314358860) (lf 6936777493816350752788) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3490145)) (node (node (lf 1540236) (lf 1117002666804314164) (lf 1540236) (lf 1540236)) (node (lf 131956429430984) (lf 115455969452114) (lf 131956429430984) (lf 131956429430984)) (node (lf 16577880279) (lf 1098986069003108388) (lf 16577880279) (lf 16577880279)) (lf 107213658619944)))) (node (node (node (node (lf 155655) (lf 1135002774548742190) (lf 155655) (lf 155655)) (node (lf 133603213631667) (lf 1135030259721961524) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443400341) (lf 81366276538376) (lf 16443400341) (lf 16443400341)) (node (lf 2056315) (lf 7674647266661679644710) (lf 2056315) (lf 2056315))) (node (node (lf 9887797112474035109892) (lf 1135039060579942512) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 94905178124558541550665770) (lf 8855419053356566134862) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103322218715) (lf 945859281344233480) (lf 139103322218715) (lf 139103322218715)) (node (lf 3162371) (lf 882806687940509752) (lf 3162371) (lf 3162371))) (node (node (lf 12349259924) (lf 783718697629237288) (lf 12349259924) (lf 12349259924)) (node (lf 98531217821735768226848834) (lf 801722103908155412) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6912794663) (lf 7674692288364302270476) (lf 6912794663) (lf 6912794663)) (node (lf 3195205) (lf 990902975944425546) (lf 3195205) (lf 3195205))) (node (node (lf 10773348927598900822020) (lf 8264961095818015064110) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59929625468941) (lf 1004413780731969604) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584194641) (lf 882786896731209748) (lf 7584194641) (lf 7584194641)) (lf 3252619))) (node (node (node (lf 7158066364012550996100) (lf 107214598144054) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538930286613) (lf 981886979388571706) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038939215052822) (lf 101158828146696) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329366109) (lf 9002947947960004640806) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 122889) (lf 8264925057125391384604) (lf 122889) (lf 122889)) (node (lf 33539064504349) (lf 76972189384712) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827035) (lf 936859778536783880) (lf 1827035) (lf 1827035)) (node (lf 3522833) (lf 7674728343549600366652) (lf 3522833) (lf 3522833))) (node (node (lf 1286173) (lf 1080956277062271016) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 122607492284452) (lf 1646665) (lf 1646665)) (node (lf 16175112361) (lf 909804096448970764) (lf 16175112361) (lf 16175112361)) (lf 3178833)) (node (node (lf 8486322021408760414342) (lf 1135002771931103278) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092016033906830) (lf 936857580520210502) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 891806189405683748) (lf 16846315699) (lf 16846315699)) (lf 3441023))) (node (node (node (lf 1105927) (lf 1008916278633300040) (lf 1105927) (lf 1105927)) (node (lf 135802102669491) (lf 8043744296414825070664) (lf 135802102669491) (lf 135802102669491)) (node (lf 1794139) (lf 91265370996744) (lf 1794139) (lf 1794139)) (node (lf 1139548161054572732) (lf 7231970451485188653106) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14161191059) (lf 9150422815860589019164) (lf 14161191059) (lf 14161191059)) (node (lf 17248526521) (lf 111057050353672) (lf 17248526521) (lf 17248526521)) (node (lf 876647) (lf 6936642381429482881036) (lf 876647) (lf 876647)) (node (lf 3227941) (lf 7674755369545411149892) (lf 3227941) (lf 3227941))) (node (node (lf 121508719730829) (lf 8265042157312772997160) (lf 121508719730829) (lf 121508719730829)) (node (lf 50033081294923) (lf 1004406082137194534) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943819) (lf 801722100888141844) (lf 16040943819) (lf 16040943819)) (lf 3490139)) (node (node (lf 10994736874783047434250) (lf 963872580610506804) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6510223433) (lf 111057922941002) (lf 6510223433) (lf 6510223433)) (node (lf 1135043461982863588) (lf 1098979471933243428) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 1008892084880695324))) (node (node (node (lf 5033517067) (lf 1080977171206242382) (lf 5033517067) (lf 5033517067)) (node (lf 1405189058262908968) (lf 1080981565829988428) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 9224371956382669815962) (lf 97862440861704) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067577) (lf 9002920932959310135346) (lf 8658067577) (lf 8658067577))) (node (node (lf 1286293) (lf 7896134290838605381660) (lf 1286293) (lf 1286293)) (node (lf 11953940561512800755778) (lf 891789698409218060) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1990851) (lf 1098955282677268492) (lf 1990851) (lf 1990851)) (node (lf 3326259) (lf 909835982286176326) (lf 3326259) (lf 3326259))) (node (node (lf 122056126677134) (lf 9298140890235679752232) (lf 122056126677134) (lf 122056126677134)) (node (lf 59928820162635) (lf 990889780932476978) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584210991) (lf 7674647256766074994708) (lf 7584210991) (lf 7584210991)) (lf 3228003)) (node (node (lf 131403384971431) (lf 131948912148532) (lf 131403384971431) (lf 131403384971431)) (node (lf 12470404365078690807826) (lf 14966161496) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577650871) (lf 1098987168514752548) (lf 16577650871) (lf 16577650871)) (lf 1008898686447255592)))) (node (node (node (node (lf 1106053) (lf 113262784528436) (lf 1106053) (lf 1106053)) (node (lf 1089973376418857106) (lf 837769591349788726) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16443285653) (lf 828743699054886920) (lf 16443285653) (lf 16443285653)) (node (lf 16980599027) (lf 9002857875967457067046) (lf 16980599027) (lf 16980599027))) (node (node (lf 1171471) (lf 7379454319987958022172) (lf 1171471) (lf 1171471)) (node (lf 103916399648923) (lf 9298167932724164952142) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053766813) (lf 1098981670956531720) (lf 139103053766813) (lf 139103053766813)) (node (lf 3285391) (lf 891813887195267128) (lf 3285391) (lf 3285391))) (node (node (lf 1269787) (lf 783718699239850024) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768159698950) (lf 891794096455729172) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892519) (lf 7674728317161321299980) (lf 1892519) (lf 1892519)) (node (lf 3342661) (lf 9002956978249003581520) (lf 3342661) (lf 3342661))) (node (node (lf 56628003266567) (lf 8264979110216524578862) (lf 56628003266567) (lf 56628003266567)) (node (lf 100949364644900102929432590) (lf 945863680263340100) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753663541456) (lf 9002902902068126203924) (lf 140753663541456) (lf 140753663541456)) (lf 3506553))) (node (node (node (lf 2483101701) (lf 1116999922186387510) (lf 2483101701) (lf 2483101701)) (node (lf 64325255864341) (lf 1135009369000869946) (lf 64325255864341) (lf 64325255864341)) (node (lf 999917328870719638) (lf 111055640756232) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 114852675792889672658419772) (lf 7674728333653995716650) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 270345) (lf 819740897712701468) (lf 270345) (lf 270345)) (node (lf 11658900734477227950108) (lf 6375637000) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 106390194929471084095537232) (lf 945870276460675080) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3326229) (lf 891816086218522684) (lf 3326229) (lf 3326229))) (node (node (lf 85837127537679366701088780) (lf 819747496258879528) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 48933703852103) (lf 122608834625572) (lf 48933703852103) (lf 48933703852103)) (node (lf 16174882985) (lf 7748569336651822268428) (lf 16174882985) (lf 16174882985)) (lf 3227987)) (node (node (lf 22542605918217) (lf 9150593962542034059310) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465229) (lf 122608834773062) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867061) (lf 882803388063301668) (lf 68727597867061) (lf 68727597867061)) (lf 13086851107))) (node (node (node (lf 4765048839) (lf 113262784528460) (lf 4765048839) (lf 4765048839)) (node (lf 828762948696850582) (lf 8855446071655795523656) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 104576584825608357357895706) (lf 891806189405683720) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457138689183988937637950) (lf 7674728338052042227762) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14161240211) (lf 7896107269240841109532) (lf 14161240211) (lf 14161240211)) (node (lf 2097340) (lf 122609640030216) (lf 2097340) (lf 2097340)) (node (lf 106994141370981130044981282) (lf 9002677717688710758412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 909834884116725828) (lf 3162407) (lf 3162407))) (node (node (lf 990895282651824268) (lf 927833887450169384) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 99740291233316286277107722) (lf 122606687289382) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15772246187) (lf 891794094777729044) (lf 15772246187) (lf 15772246187)) (lf 3277149)) (node (node (lf 15772016811) (lf 1116994970222805044) (lf 15772016811) (lf 15772016811)) (node (lf 123709085573321) (lf 122609505861712) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147447) (lf 1098981670956531748) (lf 8121147447) (lf 8121147447)) (lf 1135014318951071772))) (node (node (node (lf 13624254603) (lf 981902379597906006) (lf 13624254603) (lf 13624254603)) (node (lf 16711622839) (lf 1117012562409111628) (lf 16711622839) (lf 16711622839)) (node (lf 53332555816989) (lf 846777889042399240) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034785) (lf 9002947954557074407474) (lf 8658034785) (lf 8658034785))) (node (node (lf 5838921751) (lf 9150512887853136592924) (lf 5838921751) (lf 5838921751)) (node (lf 11953940561512599404548) (lf 1004417075508805644) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852630117) (lf 7305712370893166362636) (lf 7852630117) (lf 7852630117)) (node (lf 3178809) (lf 936857580050448454) (lf 3178809) (lf 3178809))) (node (node (lf 303139) (lf 9150666016837537234984) (lf 303139) (lf 303139)) (node (lf 59929625469003) (lf 882806688410271800) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194347) (lf 6936804515414115024916) (lf 16175194347) (lf 16175194347)) (lf 3195245)) (node (node (lf 130853629116558) (lf 1008919572671742004) (lf 130853629116558) (lf 130853629116558)) (node (lf 14698602707) (lf 122610311331932) (lf 14698602707) (lf 14698602707)) (node (lf 66528305946681) (lf 945870276460675108) (lf 66528305946681) (lf 66528305946681)) (lf 1134999476013858856)))) (node (node (node (node (lf 1597573) (lf 123158389325876) (lf 1597573) (lf 1597573)) (node (lf 64325255864371) (lf 8265069186607118663734) (lf 64325255864371) (lf 64325255864371)) (node (lf 134154513055892) (lf 909808493555515400) (lf 134154513055892) (lf 134154513055892)) (node (lf 16846315739) (lf 7674737338654227218470) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301723143) (lf 8855193845887406506012) (lf 5301723143) (lf 5301723143)) (node (lf 138001394393243) (lf 8855446079352376918102) (lf 138001394393243) (lf 138001394393243)) (node (lf 16980353181) (lf 107758045659144) (lf 16980353181) (lf 16980353181)) (node (lf 3408135) (lf 7748569360841078079544) (lf 3408135) (lf 3408135))) (node (node (lf 10537361547) (lf 819747494782468136) (lf 10537361547) (lf 10537361547)) (node (lf 127008023060679) (lf 1004418175557320724) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 882782500026875916) (lf 16577781927) (lf 16577781927)) (node (lf 3342663) (lf 990906274479308880) (lf 3342663) (lf 3342663))) (node (node (lf 100617059377319) (lf 7896107279136445759534) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912858267791) (lf 122608700555332) (lf 114912858267791) (lf 114912858267791)) (node (lf 7718199347) (lf 1098959680724205588) (lf 7718199347) (lf 7718199347)) (lf 3391869))) (node (node (node (lf 4630618117) (lf 963877535123947578) (lf 4630618117) (lf 4630618117)) (node (lf 64324987297813) (lf 927851479636213832) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287348809) (lf 7248052232) (lf 53332287348809) (lf 53332287348809)) (node (lf 139105067245789) (lf 9002956957358282653738) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3422724115) (lf 927827290380206108) (lf 3422724115) (lf 3422724115)) (node (lf 16980091067) (lf 97862910623752) (lf 16980091067) (lf 16980091067)) (node (lf 141302345474257) (lf 1098992666072973320) (lf 141302345474257) (lf 141302345474257)) (node (lf 3490077) (lf 936852083834486844) (lf 3490077) (lf 3490077))) (node (node (lf 85837127663781805736230924) (lf 7379535391378320605224) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 44535120437257) (lf 122609640030244) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080990369708572840) (lf 9002947933666353479692) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3424599)) (node (node (lf 3825541157) (lf 9298276001523035996206) (lf 3825541157) (lf 3825541157)) (node (lf 6510223439) (lf 1099000917913403462) (lf 6510223439) (lf 6510223439)) (node (lf 13724936103172250681396) (lf 945853783786012708) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 878297595318222876))) (node (node (node (lf 11208417415) (lf 123156241842252) (lf 11208417415) (lf 11208417415)) (node (lf 1107986125593821334) (lf 9298239987019668127816) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 121510733373595) (lf 1098971775351734280) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105567) (lf 7453376416366379712562) (lf 2105567) (lf 2105567))) (node (node (lf 1243008891726479364) (lf 9150485866255372320796) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 581699) (lf 122610311200776) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 882782497342259212) (lf 1876163) (lf 1876163)) (node (lf 3309867) (lf 8117504248913009967172) (lf 3309867) (lf 3309867))) (node (node (lf 778267) (lf 1116985074618302504) (lf 778267) (lf 778267)) (node (lf 129207314768011) (lf 936842187357421610) (lf 129207314768011) (lf 129207314768011)) (node (lf 68727060930637) (lf 81369766330388) (lf 68727060930637) (lf 68727060930637)) (lf 3375457)) (node (node (lf 8633913991695749628042) (lf 963880277192015924) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1080987069898670280) (lf 122609506025552) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16712130803) (lf 945863679390810148) (lf 16712130803) (lf 16712130803)) (lf 878301994170105896))) (node (node (node (lf 13624369291) (lf 1117010368419266646) (lf 13624369291) (lf 13624369291)) (node (lf 1515689) (lf 1135030259721961548) (lf 1515689) (lf 1515689)) (node (lf 68725987057741) (lf 101160975794184) (lf 68725987057741) (lf 68725987057741)) (node (lf 17249050849) (lf 1098976173398622258) (lf 17249050849) (lf 17249050849))) (node (node (lf 1761431) (lf 8855401011470265925660) (lf 1761431) (lf 1761431)) (node (lf 1026930679425286276) (lf 990868890211549196) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852564517) (lf 9002812825677532119052) (lf 7852564517) (lf 7852564517)) (node (lf 3359035) (lf 108858899628102) (lf 3359035) (lf 3359035))) (node (node (lf 1368227) (lf 900815587817979950) (lf 1368227) (lf 1368227)) (node (lf 59928820162629) (lf 936852082962071612) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943823) (lf 7453331363877431509012) (lf 16040943823) (lf 16040943823)) (lf 3342701)) (node (node (lf 925743) (lf 981902372551442484) (lf 925743) (lf 925743)) (node (lf 14698569875) (lf 828739301008310280) (lf 14698569875) (lf 14698569875)) (node (lf 113643749955258445950812216) (lf 1098992666072973348) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 837765199141748782))))) (node (node (node (node (node (lf 155653) (lf 1080971124630487086) (lf 155653) (lf 155653)) (node (lf 63225878470707) (lf 1135026961187029044) (lf 63225878470707) (lf 63225878470707)) (node (lf 14832787605) (lf 76971719622664) (lf 14832787605) (lf 14832787605)) (node (lf 16712114361) (lf 6789203551122010554406) (lf 16712114361) (lf 16712114361))) (node (node (lf 42333143932939) (lf 1080987068958376032) (lf 42333143932939) (lf 42333143932939)) (node (lf 33539064487979) (lf 8265105228598277226574) (lf 33539064487979) (lf 33539064487979)) (node (lf 12839366271999406604316) (lf 891816085010481160) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 17248952545) (lf 7305793459875714990136) (lf 17248952545) (lf 17248952545))) (node (node (lf 14429905047) (lf 8855446047466539712540) (lf 14429905047) (lf 14429905047)) (node (lf 56630687899719) (lf 81370236092436) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 828739303156154380) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 945866979670638666) (lf 3350935) (lf 3350935))) (node (node (lf 10773348927599102173218) (lf 1080959575597154350) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 59929625468997) (lf 891820484734795844) (lf 59929625468997) (lf 59929625468997)) (node (lf 8855513644349823500462) (lf 7305793440084505690132) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3277173))) (node (node (node (lf 1335435) (lf 136347495456820) (lf 1335435) (lf 1335435)) (node (lf 64324987412517) (lf 8855337977568157040698) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254355) (lf 91262015537160) (lf 65426915254355) (lf 65426915254355)) (node (lf 9298289549712696230074) (lf 936839987864404006) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13892706439) (lf 7379481341585722294300) (lf 13892706439) (lf 13892706439)) (node (lf 1126003273486385306) (lf 9298167939321234718810) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 778327) (lf 108857557303304) (lf 778327) (lf 778327)) (node (lf 3326221) (lf 101162318233656) (lf 3326221) (lf 3326221))) (node (node (lf 14698111115) (lf 963862685005807656) (lf 14698111115) (lf 14698111115)) (node (lf 8486430125394151096454) (lf 1099000914557960212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503794345) (lf 891789699281633292) (lf 15503794345) (lf 15503794345)) (lf 3408207)) (node (node (lf 6715398561535624495238) (lf 1008901980485681198) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8191291231262545068174) (lf 1098986069003329604) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880275) (lf 91265370996772) (lf 16577880275) (lf 16577880275)) (lf 3359103))) (node (node (node (lf 13221601413) (lf 109964249628744) (lf 13221601413) (lf 13221601413)) (node (lf 93696104730989123407757334) (lf 7896134315027861192776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1549291054346977352) (lf 882796790993436680) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1153060609606975708) (lf 7674674294856513683506) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10134659219) (lf 1116978477548339228) (lf 10134659219) (lf 10134659219)) (node (lf 516155) (lf 122608700391432) (lf 516155) (lf 516155)) (node (lf 843877) (lf 1098999263142838280) (lf 843877) (lf 843877)) (node (lf 3522847) (lf 891820484265033796) (lf 3522847) (lf 3522847))) (node (node (lf 103914386137229) (lf 9150422822457658785832) (lf 103914386137229) (lf 103914386137229)) (node (lf 14027399367) (lf 134148203995172) (lf 14027399367) (lf 14027399367)) (node (lf 7315742795) (lf 990868891083964428) (lf 7315742795) (lf 7315742795)) (lf 3342681)) (node (node (lf 12349415590) (lf 900822184887795764) (lf 12349415590) (lf 12349415590)) (node (lf 6510223437) (lf 122609103208522) (lf 6510223437) (lf 6510223437)) (node (lf 16980549875) (lf 882806686598234148) (lf 16980549875) (lf 16980549875)) (lf 927848736091652124))) (node (node (node (lf 9740205152082650513412) (lf 963883583041880142) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1405154423445291048) (lf 1080977167783411788) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 8191345281055680184474) (lf 909824986230177800) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1958111) (lf 9002902918560800620594) (lf 1958111) (lf 1958111))) (node (node (lf 10537312403) (lf 1080949679992700956) (lf 10537312403) (lf 10537312403)) (node (lf 1663171) (lf 76972189581324) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 76971719819276) (lf 1892515) (lf 1892515)) (node (lf 3162419) (lf 107759388000324) (lf 3162419) (lf 3162419))) (node (node (lf 1237135) (lf 8265123222106065813544) (lf 1237135) (lf 1237135)) (node (lf 8634058124478159274122) (lf 936846585403932722) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 7231925398996240449556) (lf 1957999) (lf 1957999)) (lf 3514795)) (node (node (lf 1433647) (lf 1135017065582231604) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1099000918718709842) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 909835981346619428) (lf 16577880247) (lf 16577880247)) (lf 927848736896958504)))) (node (node (node (node (lf 155659) (lf 107214597963828) (lf 155659) (lf 155659)) (node (lf 837769598262853778) (lf 1117024657037197364) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16443482309) (lf 747678904554258440) (lf 16443482309) (lf 16443482309)) (node (lf 8389615707) (lf 9002812839971183280166) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537246859) (lf 1135043458626453624) (lf 10537246859) (lf 10537246859)) (node (lf 94905178124558541550665754) (lf 9298140911126400680014) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890977949) (lf 103359999082504) (lf 123709890977949) (lf 123709890977949)) (node (lf 3187075) (lf 9002893914660080746552) (lf 3187075) (lf 3187075))) (node (node (lf 12349259924) (lf 6715398561528040243240) (lf 12349259924) (lf 12349259924)) (node (lf 98530627489893313900199942) (lf 1004400583371014164) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958119) (lf 9002857861673805905932) (lf 1958119) (lf 1958119)) (node (lf 3227973) (lf 1098989367538319434) (lf 3227973) (lf 3227973))) (node (node (lf 1368103) (lf 8855256906177794457646) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 936856480001851455) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242064) (lf 9002893894868871446548) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3375481))) (node (node (node (lf 1089541) (lf 963877534855512118) (lf 1089541) (lf 1089541)) (node (lf 64325524332597) (lf 1008908577555447866) (lf 64325524332597) (lf 64325524332597)) (node (lf 135804116164807) (lf 103358119837704) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366077) (lf 9002812842170206535722) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 106505) (lf 8855220867485170778140) (lf 106505) (lf 106505)) (node (lf 68723570860085) (lf 81368088477704) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827031) (lf 111056580591624) (lf 1827031) (lf 1827031)) (node (lf 3178773) (lf 882808886963765308) (lf 3178773) (lf 3178773))) (node (node (lf 18143888187405) (lf 1116985074618105896) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535120453701) (lf 122608163455012) (lf 44535120453701) (lf 44535120453701)) (node (lf 16711983305) (lf 8117477196528920117260) (lf 16711983305) (lf 16711983305)) (lf 3211601)) (node (node (lf 8486322024707295297670) (lf 8855401021365870575662) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1712209) (lf 1004417079401119814) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 945849385739436068) (lf 16309182643) (lf 16309182643)) (lf 3473791))) (node (node (node (lf 1543577607) (lf 1080973869248479267) (lf 1543577607) (lf 1543577607)) (node (lf 101717107859607) (lf 8265105225299742343240) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278219) (lf 990883183660941320) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609204125884) (lf 846774592386596914) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12013723795) (lf 9297996768450533867548) (lf 12013723795) (lf 12013723795)) (node (lf 1540280) (lf 114355585286152) (lf 1540280) (lf 1540280)) (node (lf 942183) (lf 7305577262904345001996) (lf 942183) (lf 942183)) (node (lf 3260709) (lf 7748542345840383574084) (lf 3260709) (lf 3260709))) (node (node (lf 846763051944411276) (lf 8855337967672552390696) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 99740291233317385855918146) (lf 882796792805621798) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943787) (lf 828743699055018004) (lf 16040943787) (lf 16040943787)) (lf 3539291)) (node (node (lf 10994736881380117200906) (lf 981886979388424244) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7583965257) (lf 122609103372362) (lf 7583965257) (lf 7583965257)) (node (lf 2023543) (lf 882808885621522468) (lf 2023543) (lf 2023543)) (lf 1008913529384468508))) (node (node (node (lf 9597722763) (lf 1080977173353726030) (lf 9597722763) (lf 9597722763)) (node (lf 1405189058262892584) (lf 1135024762163740748) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 1810525) (lf 990889780730806280) (lf 1810525) (lf 1810525)) (node (lf 8658067569) (lf 7748569357542543196210) (lf 8658067569) (lf 8658067569))) (node (node (lf 1220741) (lf 8043708243428550230044) (lf 1220741) (lf 1220741)) (node (lf 11953832472922519257092) (lf 909804096918732812) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1990819) (lf 6789203536828359393292) (lf 1990819) (lf 1990819)) (node (lf 3359031) (lf 909835983628353606) (lf 3359031) (lf 3359031))) (node (node (lf 270365) (lf 8855446054063609479208) (lf 270365) (lf 270365)) (node (lf 51132458688581) (lf 1098976173398417458) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449927759) (lf 7748434233061047418900) (lf 7449927759) (lf 7449927759)) (lf 3260771)) (node (node (lf 96218677297294) (lf 136347495530548) (lf 96218677297294) (lf 96218677297294)) (node (lf 12470512451469747699730) (lf 134148203995224) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9150697582724241866934) (lf 945866977925742628) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1008913530189774888)))) (node (node (node (node (lf 1138821) (lf 117653515960355) (lf 1138821) (lf 1138821)) (node (lf 8929061901273685835922) (lf 8265042165009354391606) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134155184259268) (lf 846758097832804360) (lf 134155184259268) (lf 134155184259268)) (node (lf 16980599019) (lf 7674728331454972461094) (lf 16980599019) (lf 16980599019))) (node (node (lf 385039) (lf 756690504405811228) (lf 385039) (lf 385039)) (node (lf 138001394393267) (lf 8265123247394833252438) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980386013) (lf 891820483057057800) (lf 16980386013) (lf 16980386013)) (node (lf 3293443) (lf 7674755362948341383224) (lf 3293443) (lf 3293443))) (node (node (lf 3959660571) (lf 8264925063722461151272) (lf 3959660571) (lf 3959660571)) (node (lf 118211393167559) (lf 909808494965243924) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911047) (lf 7748515293456293724172) (lf 16040911047) (lf 16040911047)) (node (lf 3162439) (lf 990906273405534288) (lf 3162439) (lf 3162439))) (node (node (lf 88858040197222780681601030) (lf 8855274920576303972398) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912858300615) (lf 1004418178778546244) (lf 114912858300615) (lf 114912858300615)) (node (lf 1990771) (lf 7748542319452104507412) (lf 1990771) (lf 1990771)) (lf 3187075))) (node (node (node (lf 4630585349) (lf 1135014320695902262) (lf 4630585349) (lf 4630585349)) (node (lf 33538661720085) (lf 8265069188806141919290) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108007568553951382) (lf 114354578292744) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852675792889672658288700) (lf 891806190613872682) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 663561) (lf 837755296490618908) (lf 663561) (lf 663561)) (node (lf 1548475) (lf 14965571592) (lf 1548475) (lf 1548475)) (node (lf 106390194929471084095537184) (lf 114355115524104) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3375389) (lf 9002920938456868274236) (lf 3375389) (lf 3375389))) (node (node (lf 85837127663781805736280084) (lf 7896026211044618059816) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 44535120453641) (lf 111057050353700) (lf 44535120453641) (lf 44535120453641)) (node (lf 16711753897) (lf 936825694213242892) (lf 16711753897) (lf 16711753897)) (lf 3277139)) (node (node (lf 3825541159) (lf 9298167915131978907694) (lf 3825541159) (lf 3825541159)) (node (lf 53331750412361) (lf 990900776048754758) (lf 53331750412361) (lf 53331750412361)) (node (lf 66528306044981) (lf 891810587452260388) (lf 66528306044981) (lf 66528306044981)) (lf 756694358065217564))) (node (node (node (lf 79187223900077411688054791) (lf 117653516156963) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1107986675685277862) (lf 9150593976835685220424) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 121510733439179) (lf 909820588183601160) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105595) (lf 7748515314347014651954) (lf 2105595) (lf 2105595))) (node (node (lf 14161436819) (lf 8043681221830785957916) (lf 14161436819) (lf 14161436819)) (node (lf 2097336) (lf 6376062984) (lf 2097336) (lf 2097336)) (node (lf 1892581) (lf 801717702841630732) (lf 1892581) (lf 1892581)) (node (lf 3326247) (lf 9002920942854914785348) (lf 3326247) (lf 3326247))) (node (node (lf 270363) (lf 981877083783921704) (lf 270363) (lf 270363)) (node (lf 99740291233317385788735498) (lf 91266713640998) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1126030764498567338) (lf 909808493555646484) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3293533)) (node (node (lf 12550758539) (lf 1135009369000722484) (lf 12550758539) (lf 12550758539)) (node (lf 132505178595529) (lf 990906273606893648) (lf 132505178595529) (lf 132505178595529)) (node (lf 7986798679) (lf 891820483057057828) (lf 7986798679) (lf 7986798679)) (lf 783718705078321192))) (node (node (node (lf 11476787339) (lf 1008923975214694486) (lf 11476787339) (lf 11476787339)) (node (lf 12416639145) (lf 1135026961187029068) (lf 12416639145) (lf 12416639145)) (node (lf 68725718605901) (lf 882806686598234120) (lf 68725718605901) (lf 68725718605901)) (node (lf 8657969249) (lf 8117513246216660074546) (lf 8657969249) (lf 8657969249))) (node (node (lf 1237139) (lf 9298086840443081441308) (lf 1237139) (lf 1237139)) (node (lf 15369576645) (lf 945832893937762316) (lf 15369576645) (lf 15369576645)) (node (lf 7315693637) (lf 7748434228663000907788) (lf 7315693637) (lf 7315693637)) (node (lf 3211577) (lf 8117504250012521594950) (lf 3211577) (lf 3211577))) (node (node (lf 319523) (lf 9298239969427482083368) (lf 319523) (lf 319523)) (node (lf 51132458688525) (lf 882808887433527356) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194343) (lf 9002839851673342902292) (lf 16175194343) (lf 16175194343)) (lf 3244397)) (node (node (lf 1071952929991475342) (lf 1080977167783411764) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309215443) (lf 666609712007053320) (lf 16309215443) (lf 16309215443)) (node (lf 70926620893241) (lf 114355115524132) (lf 70926620893241) (lf 70926620893241)) (lf 1135014319756378152)))) (node (node (node (node (lf 1138823) (lf 131948911951907) (lf 1138823) (lf 1138823)) (node (lf 33538661834789) (lf 8265105215404137693238) (lf 33538661834789) (lf 33538661834789)) (node (lf 1098999269451923604) (lf 936830091722391560) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16846315707) (lf 891803991590617126) (lf 16846315707) (lf 16846315707))) (node (node (lf 5301985295) (lf 9150341751067296202780) (lf 5301985295) (lf 5301985295)) (node (lf 138001260044443) (lf 9150593984532266614870) (lf 138001260044443) (lf 138001260044443)) (node (lf 1135030266232520860) (lf 107759387836424) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3457287) (lf 936849883469054008) (lf 3457287) (lf 3457287))) (node (node (lf 12550643867) (lf 837761893560385576) (lf 12550643867) (lf 12550643867)) (node (lf 118210990497927) (lf 81370236518420) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 9002893890470824935436) (lf 15503777959) (lf 15503777959)) (node (lf 3162443) (lf 9003002014245277368400) (lf 3162443) (lf 3162443))) (node (node (lf 96218610196615) (lf 8265042160611307880494) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405532717255) (lf 990899676537126980) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577896691) (lf 828753594659684388) (lf 16577896691) (lf 16577896691)) (lf 3416479))) (node (node (node (lf 2483200005) (lf 981891933633462330) (lf 2483200005) (lf 2483200005)) (node (lf 1499191) (lf 963880277192048712) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 134148203511816) (lf 66526963769431) (lf 66526963769431)) (node (lf 139105067245757) (lf 6936804531906789441586) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 5570207763) (lf 963856087936040988) (lf 5570207763) (lf 5570207763)) (node (lf 1548445) (lf 122607492284424) (lf 1548445) (lf 1548445)) (node (lf 123709958095056) (lf 115454627168264) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522845) (lf 9002947960054632546364) (lf 3522845) (lf 3522845))) (node (node (lf 86322065875085) (lf 837761894768394280) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933166948361) (lf 14965997604) (lf 48933166948361) (lf 48933166948361)) (node (lf 1117019166727536808) (lf 945832894810177548) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3178841)) (node (node (lf 2751766537) (lf 837769590141796404) (lf 2751766537) (lf 2751766537)) (node (lf 7583965263) (lf 936859779543466058) (lf 7583965263) (lf 7583965263)) (node (lf 13724918087124272316468) (lf 97862440861732) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 107212853116956))) (node (node (node (lf 13355901063) (lf 123158389325900) (lf 13355901063) (lf 13355901063)) (node (lf 1515577) (lf 9298276015816687157320) (lf 1515577) (lf 1515577)) (node (lf 138003407855819) (lf 828760191729549320) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056439) (lf 7674737345251296985138) (lf 2056439) (lf 2056439))) (node (node (lf 1243022086335799314) (lf 927827290380402716) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 614467) (lf 7248535560) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 891789696731217932) (lf 1876131) (lf 1876131)) (node (lf 3326251) (lf 936856481880997956) (lf 3326251) (lf 3326251))) (node (node (lf 86441664369572614215221262) (lf 1134999473396219944) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1053962173398212802) (lf 122606955724842) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13429734148749317144652) (lf 1098959680723779604) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3408225)) (node (node (lf 12684976269) (lf 981894675969933364) (lf 12684976269) (lf 12684976269)) (node (lf 123159329751240) (lf 1098992666073096272) (lf 123159329751240) (lf 123159329751240)) (node (lf 16712130791) (lf 107758045659172) (lf 16712130791) (lf 16712130791)) (lf 837761900606865448))) (node (node (node (lf 13624500363) (lf 1135024766928781398) (lf 13624500363) (lf 13624500363)) (node (lf 16711622825) (lf 1117024657037197388) (lf 16711622825) (lf 16711622825)) (node (lf 53332555702301) (lf 990893079265738760) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105597) (lf 9003001997752602951730) (lf 2105597) (lf 2105597))) (node (node (lf 12282159251) (lf 9298122869240100470812) (lf 12282159251) (lf 12282159251)) (node (lf 1630279) (lf 1004423672578670604) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 7231952416195958210572) (lf 6778560549) (lf 6778560549)) (node (lf 3391803) (lf 1098987168514900038) (lf 3391803) (lf 3391803))) (node (node (lf 1400995) (lf 95662612316206) (lf 1400995) (lf 1400995)) (node (lf 44535388872717) (lf 1004418178241675324) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943791) (lf 7674692292762348781588) (lf 16040943791) (lf 16040943791)) (lf 3285391)) (node (node (lf 925737) (lf 1008923970718318644) (lf 925737) (lf 925737)) (node (lf 133605092909203) (lf 882782497342062600) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872528070710259286072) (lf 1098993765584617508) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 900827139535339566))))) (node (node (node (node (node (lf 286725) (lf 1116988376039227438) (lf 286725) (lf 286725)) (node (lf 92487031301390908245950482) (lf 1080987063388209204) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443400389) (lf 76973061799944) (lf 16443400389) (lf 16443400389)) (node (lf 17249018041) (lf 6936777503711955402790) (lf 17249018041) (lf 17249018041))) (node (node (lf 1946263557) (lf 1117015865977405536) (lf 1946263557) (lf 1946263557)) (node (lf 33539064487963) (lf 8855401038958056620110) (lf 33539064487963) (lf 33539064487963)) (node (lf 12839492374438441861148) (lf 909830483788398600) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105585) (lf 7674728341350577111096) (lf 2105585) (lf 2105585))) (node (node (lf 12416376981) (lf 9150593952646429409308) (lf 12416376981) (lf 12416376981)) (node (lf 56630151012359) (lf 122605478903828) (lf 56630151012359) (lf 56630151012359)) (node (lf 7449927751) (lf 8117396131735627300876) (lf 7449927751) (lf 7449927751)) (node (lf 3547567) (lf 9002956974950468698186) (lf 3547567) (lf 3547567))) (node (node (lf 10773348921001831055364) (lf 1135002771930906670) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 51132458639373) (lf 1004411581708681284) (lf 51132458639373) (lf 51132458639373)) (node (lf 1974385) (lf 7674728321559367811092) (lf 1974385) (lf 1974385)) (lf 3309941))) (node (node (node (lf 1597579) (lf 138551552344116) (lf 1597579) (lf 1597579)) (node (lf 64324987412501) (lf 9150485882748046737466) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106587159) (lf 93461307228168) (lf 48934106587159) (lf 48934106587159)) (node (lf 2072701) (lf 8117504232420335550502) (lf 2072701) (lf 2072701))) (node (node (lf 13892968591) (lf 783712102170083356) (lf 13892968591) (lf 13892968591)) (node (lf 1126002723126591642) (lf 14965792804) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778319) (lf 108858899480584) (lf 778319) (lf 778319)) (node (lf 3408145) (lf 990893080339775544) (lf 3408145) (lf 3408145))) (node (node (lf 14698373275) (lf 981877083783725096) (lf 14698373275) (lf 14698373275)) (node (lf 8486466154191170060422) (lf 122606686879780) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712081637) (lf 9002902897670079692812) (lf 16712081637) (lf 16712081637)) (lf 3440975)) (node (node (lf 8486322024707362447522) (lf 1080959575597350958) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8781650092566125297806) (lf 1099000917779185732) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880243) (lf 990883183660941348) (lf 16577880243) (lf 16577880243)) (lf 3383707))) (node (node (node (lf 13221666949) (lf 927851487487967304) (lf 13221666949) (lf 13221666949)) (node (lf 101717107957927) (lf 8043708267617806041160) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248956297302) (lf 909818389160312840) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1153060609606975676) (lf 7748461271151486107698) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10403094675) (lf 1134992876326256668) (lf 10403094675) (lf 10403094675)) (node (lf 516151) (lf 108858027065352) (lf 516151) (lf 516151)) (node (lf 876645) (lf 134148204101640) (lf 876645) (lf 876645)) (node (lf 3178789) (lf 891820485607211076) (lf 3178789) (lf 3178789))) (node (node (lf 121506572181645) (lf 900812289551695912) (lf 121506572181645) (lf 121506572181645)) (node (lf 14027399365) (lf 134155384815652) (lf 14027399365) (lf 14027399365)) (node (lf 7315742763) (lf 9003001976861882023948) (lf 7315742763) (lf 7315742763)) (lf 3359067)) (node (node (lf 1400875) (lf 102259682132020) (lf 1400875) (lf 1400875)) (node (lf 7583965261) (lf 990902975072010314) (lf 7583965261) (lf 7583965261)) (node (lf 16980582645) (lf 936849882931986468) (lf 16980582645) (lf 16980582645)) (lf 963877533110681628))) (node (node (node (lf 2885787659) (lf 1008919577168183374) (lf 2885787659) (lf 2885787659)) (node (lf 11511308765289750364200) (lf 981902372551442508) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 9224371956933029675162) (lf 936846584397053960) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058960071049438) (lf 7748542335944778924082) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 1220755) (lf 1116978477548535836) (lf 1220755) (lf 1220755)) (node (lf 1728707) (lf 882782499154460684) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 990868890009763852) (lf 1990891) (lf 1990891)) (node (lf 3195187) (lf 990899677409542212) (lf 3195187) (lf 3195187))) (node (node (lf 1826967) (lf 8855419032465845207080) (lf 1826967) (lf 1826967)) (node (lf 44535388921925) (lf 1004418177570586674) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211047) (lf 7305712375291212873748) (lf 7584211047) (lf 7584211047)) (lf 3539297)) (node (node (lf 3154468903) (lf 119852807847988) (lf 3154468903) (lf 3154468903)) (node (lf 50033618214931) (lf 120952655151192) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781975) (lf 936857579513495588) (lf 16577781975) (lf 16577781975)) (lf 963877533915988008)))) (node (node (node (node (lf 286739) (lf 107214866432052) (lf 286739) (lf 286739)) (node (lf 1089973376620322978) (lf 1135039055815114804) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14832672917) (lf 765693303332175880) (lf 14832672917) (lf 14832672917)) (node (lf 8389615675) (lf 7674674288259443916838) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537246853) (lf 6420223628153316507676) (lf 10537246853) (lf 10537246853)) (node (lf 94905178124558541550600218) (lf 8855446074954330406990) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353243) (lf 990895278289027080) (lf 16980353243) (lf 16980353243)) (node (lf 3219847) (lf 7453376419664914595896) (lf 3219847) (lf 3219847))) (node (node (lf 1507478) (lf 6862972514117985091624) (lf 1507478) (lf 1507478)) (node (lf 98531217785703672605851654) (lf 1004406080929234964) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023655) (lf 7305793435686459179020) (lf 2023655) (lf 2023655)) (node (lf 3260741) (lf 945870276863344720) (lf 3260741) (lf 3260741))) (node (node (lf 30239724216359) (lf 7379535394676855488558) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535523139655) (lf 936856481008582724) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194321) (lf 7453376399873705295892) (lf 16175194321) (lf 16175194321)) (lf 3424633))) (node (node (node (lf 872488965) (lf 1008913531129298998) (lf 872488965) (lf 872488965)) (node (lf 31339638464533) (lf 1080966172667117626) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 107756703219720) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329235005) (lf 7305739408983605051434) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5435924489) (lf 9150368772665060474908) (lf 5435924489) (lf 5435924489)) (node (lf 68723570860061) (lf 81370235961352) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827023) (lf 111057922768904) (lf 1827023) (lf 1827023)) (node (lf 3277077) (lf 9002893916859104002108) (lf 3277077) (lf 3277077))) (node (node (lf 33537050976269) (lf 1134999473396023336) (lf 33537050976269) (lf 33537050976269)) (node (lf 48933166964805) (lf 107758515421220) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369576617) (lf 909804097791148044) (lf 15369576617) (lf 15369576617)) (lf 3162451)) (node (node (lf 1384489) (lf 8265123225404600696878) (lf 1384489) (lf 1384489)) (node (lf 53331750412365) (lf 945864779774967878) (lf 53331750412365) (lf 53331750412365)) (node (lf 9224480056519836713138) (lf 828760191729549348) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3506559))) (node (node (node (lf 2617319431) (lf 1080973869248479299) (lf 2617319431) (lf 2617319431)) (node (lf 135802102669479) (lf 8265123239698251857992) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626072694859) (lf 1098969576328445960) (lf 67626072694859) (lf 67626072694859)) (node (lf 1007735) (lf 9002857882564526833714) (lf 1007735) (lf 1007735))) (node (node (lf 14161207443) (lf 900805692481929244) (lf 14161207443) (lf 14161207443)) (node (lf 17181409464) (lf 122609505796104) (lf 17181409464) (lf 17181409464)) (node (lf 942187) (lf 7674512144379207122956) (lf 942187) (lf 942187)) (node (lf 3309861) (lf 909834882774548548) (lf 3309861) (lf 3309861))) (node (node (lf 990878240020267148) (lf 9150485872852442087464) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 99739700883462732043010058) (lf 1004410480183771174) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846250187) (lf 846758097832935444) (lf 16846250187) (lf 16846250187)) (lf 3178845)) (node (node (lf 12550791339) (lf 1008908577555300404) (lf 12550791339) (lf 12550791339)) (node (lf 7584096337) (lf 945870277333106768) (lf 7584096337) (lf 7584096337)) (node (lf 8121147495) (lf 936852081955274788) (lf 8121147495) (lf 8121147495)) (lf 1080971123422527516))) (node (node (node (lf 10403029131) (lf 1117005970372755534) (lf 10403029131) (lf 10403029131)) (node (lf 12416639145) (lf 1008926169741606988) (lf 12416639145) (lf 12416639145)) (node (lf 53332555817037) (lf 97863783038984) (lf 53332555817037) (lf 53332555817037)) (node (lf 8658067553) (lf 936846584934170674) (lf 8658067553) (lf 8658067553))) (node (node (lf 1237015) (lf 8265069172313467502620) (lf 1237015) (lf 1237015)) (node (lf 97926681079912863791333380) (lf 1004413776973873164) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 6936777489418304241676) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424567) (lf 9002920943954426413126) (lf 3424567) (lf 3424567))) (node (node (lf 6509830173) (lf 9150593959243499175976) (lf 6509830173) (lf 6509830173)) (node (lf 59928551710789) (lf 1098976173398679602) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449927727) (lf 801722103438393364) (lf 7449927727) (lf 7449927727)) (lf 3342691)) (node (node (lf 130853629149350) (lf 138546787221556) (lf 130853629149350) (lf 130853629149350)) (node (lf 12470512453668770955282) (lf 134155384815704) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2039929) (lf 111057922768932) (lf 2039929) (lf 2039929)) (lf 1080971124227833896)))) (node (node (node (node (lf 1204357) (lf 117653516083252) (lf 1204357) (lf 1204357)) (node (lf 33538930286643) (lf 8855337975369133785142) (lf 33538930286643) (lf 33538930286643)) (node (lf 120960373522580) (lf 882786895388639240) (lf 120960373522580) (lf 120960373522580)) (node (lf 16980599003) (lf 882796793678037030) (lf 16980599003) (lf 16980599003))) (node (node (lf 647183) (lf 7895963154052764991516) (lf 647183) (lf 647183)) (node (lf 103916399583387) (lf 8855419057754612645974) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101304989) (lf 909834881834975240) (lf 15101304989) (lf 15101304989)) (node (lf 3326211) (lf 7748542339243313807416) (lf 3326211) (lf 3326211))) (node (node (lf 6107144219) (lf 9150368779262130241576) (lf 6107144219) (lf 6107144219)) (node (lf 127007486189767) (lf 936830092729516052) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911015) (lf 882782498684698636) (lf 16040911015) (lf 16040911015)) (node (lf 3211591) (lf 114356457766992) (lf 3211591) (lf 3211591))) (node (node (lf 88859811084653856798556166) (lf 9150422825756193669166) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912858300559) (lf 107758045659199) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852679251) (lf 8117504222524730900500) (lf 7852679251) (lf 7852679251)) (lf 3219847))) (node (node (node (lf 1409392645) (lf 107214866579514) (lf 1409392645) (lf 1409392645)) (node (lf 64325524299813) (lf 8265105217603160948794) (lf 64325524299813) (lf 64325524299813)) (node (lf 1108007568553853078) (lf 5905874952) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792889672121417788) (lf 9002902914162754109482) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10035389081661311385608) (lf 900805692213329948) (lf 10035389081661311385608) (lf 10035389081661311385608)) (node (lf 12685107357) (lf 122606686879752) (lf 12685107357) (lf 12685107357)) (node (lf 106390194929471084095471648) (lf 990906273405468680) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3391773) (lf 936852082492309564) (lf 3391773) (lf 3391773))) (node (node (lf 85837127663781805736280076) (lf 8264961092519480180776) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 48933166964745) (lf 114355585286180) (lf 48933166964745) (lf 48933166964745)) (node (lf 1117024664420122824) (lf 8117504218126684389388) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3293523)) (node (node (lf 2751782921) (lf 9150666020136072118318) (lf 2751782921) (lf 2751782921)) (node (lf 62127843434569) (lf 1004423676470984774) (lf 62127843434569) (lf 62127843434569)) (node (lf 13724936103172250681444) (lf 909824986230177828) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 878294296783290396))) (node (node (node (lf 11208351879) (lf 117660831105100) (lf 11208351879) (lf 11208351879)) (node (lf 1107986675685277846) (lf 9298167929425630068808) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 138003542139091) (lf 93464394285064) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105591) (lf 882803389405626418) (lf 2105591) (lf 2105591))) (node (node (lf 7748434236364146507923) (lf 8265042150715703230492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1597507) (lf 14965997576) (lf 1597507) (lf 1597507)) (node (lf 1925349) (lf 828739301008506892) (lf 1925349) (lf 1925349)) (node (lf 3162411) (lf 7748569367438147846212) (lf 3162411) (lf 3162411))) (node (node (lf 778273) (lf 1008898681950797864) (lf 778273) (lf 778273)) (node (lf 129207314800843) (lf 1099000915765919782) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930667) (lf 936830091722522644) (lf 68727060930667) (lf 68727060930667)) (lf 3342685)) (node (node (lf 15771984011) (lf 109956263641140) (lf 15771984011) (lf 15771984011)) (node (lf 132506252353743) (lf 1004423677142073424) (lf 132506252353743) (lf 132506252353743)) (node (lf 7986798647) (lf 909834881834975268) (lf 7986798647) (lf 7986798647)) (lf 92369915904040))) (node (node (node (lf 13624270987) (lf 1008923977362178134) (lf 13624270987) (lf 13624270987)) (node (lf 136901614297257) (lf 1080987063388209228) (lf 136901614297257) (lf 136901614297257)) (node (lf 51133398229021) (lf 909828284765110280) (lf 51133398229021) (lf 51133398229021)) (node (lf 17249050873) (lf 9002956961756329164850) (lf 17249050873) (lf 17249050873))) (node (node (lf 1237127) (lf 8043744272225569259548) (lf 1237127) (lf 1237127)) (node (lf 13490495621) (lf 76972190007308) (lf 13490495621) (lf 13490495621)) (node (lf 7315693605) (lf 801717705391882252) (lf 7315693605) (lf 7315693605)) (node (lf 3277113) (lf 9002947965552190685254) (lf 3277113) (lf 3277113))) (node (node (lf 352291) (lf 9298275998224501112872) (lf 352291) (lf 352291)) (node (lf 59928551710733) (lf 1004410481660166204) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194319) (lf 7231970434992514236436) (lf 16175194319) (lf 16175194319)) (lf 3260781)) (node (node (lf 385065) (lf 1117005965339246644) (lf 385065) (lf 385065)) (node (lf 14430134419) (lf 76968229961736) (lf 14430134419) (lf 14430134419)) (node (lf 13872528070710259515480) (lf 990906273405468708) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 95668450787374)))) (node (node (node (node (lf 1204359) (lf 131948912074804) (lf 1204359) (lf 1204359)) (node (lf 33538661834773) (lf 8265123229802647207990) (lf 33538661834773) (lf 33538661834773)) (node (lf 134155184144532) (lf 81369766199304) (lf 134155184144532) (lf 134155184144532)) (node (lf 16846250203) (lf 7674755353052736733222) (lf 16846250203) (lf 16846250203))) (node (node (lf 11745222795) (lf 9297915703657241051164) (lf 11745222795) (lf 11745222795)) (node (lf 846779546229620890) (lf 9298167937122211463254) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1826911) (lf 1098986069003108360) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 8117504242315940200504) (lf 3211529) (lf 3211529))) (node (node (lf 14698127515) (lf 900812289283096616) (lf 14698127515) (lf 14698127515)) (node (lf 127008023109831) (lf 122605479329812) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712081639) (lf 7453376395475658784780) (lf 16712081639) (lf 16712081639)) (node (lf 3195211) (lf 1098992666073202768) (lf 3195211) (lf 3195211))) (node (node (lf 127005338443943) (lf 8855337970971087274030) (lf 127005338443943) (lf 127005338443943)) (node (lf 113813078204559) (lf 1004423676336767044) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846332147) (lf 846767993437601828) (lf 16846332147) (lf 16846332147)) (lf 3441021))) (node (node (node (lf 4630683653) (lf 1080971125435793466) (lf 4630683653) (lf 4630683653)) (node (lf 31339772796967) (lf 981894675969966152) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882121) (lf 801731996492808200) (lf 66526426882121) (lf 66526426882121)) (node (lf 141304224719069) (lf 7231952437086679138354) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5570224147) (lf 981870486713958428) (lf 5570224147) (lf 5570224147)) (node (lf 2072765) (lf 101161445556232) (lf 2072765) (lf 2072765)) (node (lf 140752589668572) (lf 1098993765584617480) (lf 140752589668572) (lf 140752589668572)) (node (lf 3359007) (lf 1098981670956761148) (lf 3359007) (lf 3359007))) (node (node (lf 103914386186381) (lf 7896044225443127574568) (lf 103914386186381) (lf 103914386186381)) (node (lf 48933703852041) (lf 120952655151140) (lf 48933703852041) (lf 48933703852041)) (node (lf 1117024664419893416) (lf 9002956940865608237068) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3211609)) (node (node (lf 31338833158153) (lf 963870381587218484) (lf 31338833158153) (lf 31338833158153)) (node (lf 62127843418185) (lf 1004417079669555274) (lf 62127843418185) (lf 62127843418185)) (node (lf 13724936101522781798452) (lf 990889780730806308) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 878301993364799516))) (node (node (node (lf 13356032135) (lf 131954482479180) (lf 13356032135) (lf 13356032135)) (node (lf 66524279136309) (lf 963883575726948428) (lf 66524279136309) (lf 66524279136309)) (node (lf 120410684874907) (lf 846774590507466760) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056431) (lf 7748524321546269409330) (lf 2056431) (lf 2056431))) (node (node (lf 1243022085866012676) (lf 963856087936237596) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 680003) (lf 134148203995144) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 909804095509135372) (lf 1925351) (lf 1925351)) (node (lf 3211569) (lf 9002947964452679057476) (lf 3211569) (lf 3211569))) (node (node (lf 1269911) (lf 8265069178910537269288) (lf 1269911) (lf 1269911)) (node (lf 981897982089117834) (lf 882803389875388466) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13429788193594314408012) (lf 7305676346494193844244) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3440993)) (node (node (lf 1540266) (lf 1008916274136809524) (lf 1540266) (lf 1540266)) (node (lf 131955422773448) (lf 115455096979538) (lf 131955422773448) (lf 131955422773448)) (node (lf 16712130775) (lf 990899676335603748) (lf 16712130775) (lf 16712130775)) (lf 878304193193394216))) (node (node (node (lf 1155085) (lf 1008926174237950042) (lf 1155085) (lf 1155085)) (node (lf 2039993) (lf 1135039055815114828) (lf 2039993) (lf 2039993)) (node (lf 68725987057693) (lf 101162317971464) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249018097) (lf 1098976173398786098) (lf 17249018097) (lf 17249018097))) (node (node (lf 14429642899) (lf 8265123215508996046876) (lf 14429642899) (lf 14429642899)) (node (lf 47834058006599) (lf 76973062479884) (lf 47834058006599) (lf 47834058006599)) (node (lf 2007269) (lf 7305739392490930634764) (lf 2007269) (lf 2007269)) (node (lf 3506491) (lf 936859779073704010) (lf 3506491) (lf 3506491))) (node (node (lf 1466531) (lf 927837185984856110) (lf 1466531) (lf 1466531)) (node (lf 59929625501773) (lf 122608163684412) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040911055) (lf 846758099712180244) (lf 16040911055) (lf 16040911055)) (lf 3457393)) (node (node (lf 167133283991592) (lf 1135024762163740724) (lf 167133283991592) (lf 167133283991592)) (node (lf 8929206034056095482002) (lf 891789696731021320) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130805) (lf 134148203937828) (lf 16712130805) (lf 16712130805)) (lf 107214061273134))))))
set_option maxRecDepth 524288 in
private def p22126 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb14147445189461142215c4a508550e4e2538392869f0b741a7435385ba0d4a1a6c2dd06990fbe16f83ee896b128425a44b3894212ca261c4a909853f262568fc89fb305f47ec4f958a3a3e527d7c1711f5d3f0e2a48fc29f230b947c84f9385ca3e4a7cdc5ad1f353e0e1728f829ebf13dc7af4f4d82fe3d327bec2c51ef93e2e1728f8a9eeb0b6c7ba4f7985c23de279ec2e11e793e062558f80875712bc1d542fb85c20bea231c4ab08c50d96172836486bf0b941af435d85ca0d72677c17f19dd0e9625783a4874712bc1d143a9895e0ea20d5c17b0355069e0bd81a6835b05ec0d6420d82fe0832108c17f04210ffe17383fe834b05ec0d2432785c60c9a21cc4ad087110de2568436886b12b421a4cd9813e336210ac17f0429083e0bf820e842705fc10941db82fa076a194c2e306510c96171832486430b8c190432385c60c8a1b0c2e506c10d8e1728362886312b42184433895a10ca25fc4a9097d11ae255846a88cf12ac233446589561192234c4ab08d112f625484bc898312a42604ff185c63fc27f6c2791fd93d1e2568f469eef05fc7bb5009808a1c5a126c17b049940162549004a00f13fc2e55005898607f45065003834a06ac28b81f0a003144c0d546c18d8205727ffc03f05e11ac63ac86b101bd3ff627f853909c2172a7fdc0fb02111bbe3c886ee9fef3fdc2de4ff98b7a0bc47fbc7110f0d3fd605d8fb89fe73eec3c34ff180be14741944fef8146027c01542f185b20bc27f6c5e11fd703e412b41d5892a12fa091c12303a93fa608a81349fcf05bc3b381350d7b1c1c35e4fe58c320a8225cc4a109713f8e289853c9fc315d42b984ee84a703e41294fdf8ebe1e3e3c8878e9fbb144c29c4d3186de0e246984fb985b200fc06f8fb905e13f6e17382e10835046e08d808d02993f66172855309dd3f5e2a3806709a6072c3b786dd8e0a1b727eac15f02a1081e0bc82069fa719f416846a18eb21a827e8c0f904b13f3e0bd8513034d3f3630c82a49a8b19ac2d986349a5f07bc2bec5810afa13ba696c4230891346e0bb80670399130e1ec86850985346634482d49a23344468d8d1906de351268dcd111a5a0db468d4d2d86e634466978d2d070a34427e5c0b1016a2fea7e4c0fb08693b9e1ba83711dcd3f1e01d8fc09f8b057c0844fc382ee01ac0e64fc189ea0bca388c7590e213efe0af810e9f7b02f401e823b0d263d227ddc7590d613ee638986b38e0a1aca7dbc4df09c218927dac4d709b21892793c51d1e4d192633e86489f671a2416942c185823ec633e82d29f5f128433a83cf096d1936046864d00ae00aa7d6c2d906f613d41774fab89e600cc7ae4fa989ee151c0bb80671ebe072c7d3cf330d8d1ab62cc80bb01be081c37286ac9f4b1a242b14fa38c02181c3334fa180d6072a372c7950dc93e7e7cf84fb09ee3ba27cfcde109e6378a6d0c1bd036e36827cecf9d1dba13e478f4f9d89e613d476f4f9b81aa0ffa121c2c704851a7e34f870a9f3300d41774f9785c6016405383289f2b091c7934f9380e60d7a7c8c11f02360d7a099c4a1096e04cc7c7c75d1f1b1e7435b461581f6043a309c6150c2613ba0d4c17b03513e2e03983609e4f05ec7934f898d0609cc16a4df9836637e2655cc9919720dbc6554f8789fe181429c4f85822e114a1d3c4af014e0e9a7c1c07306c53e0630d83f908cd1d8e3b287629eff03e4138810e9efb184408c828c9ef712a424b84be9ef3011c17d4f778b5a03541084f758a16014c1884f738d921a7e3cb869e9ee315e42c94f6f808602427b6c01d01213dae05e823b01bd3da60c384c71ecf1dd43654f658086051c0484f638c560e2c2b04f618d1a1c227afc1730072062a7aec1731eb708dc0c54f5985de15847abc70d0eeb1e2c3ba4f55846e3d4631685be8daf3d4436b4f538bd6041412b471d8e3a3d463ca87089e9f161c1ef4f4d8b56188c1094f4b817a03827a4c4fb0476062a7a3c5eb020a10d27a2c2df0b2e02f41f74f4381c21abe366877d0d5d1a4e36686930d5e037a7a0c15d0e921e743604f3f8bfe180c3334f3d808a0bea79dc5770b253ce62bc81f29e6b17f437687a70f19158e25484c28abf0b9479a424d8a26070c126805b0355131e2b184c70abd3cde083816a9e6b154c03e8360800f001c0028f34818b031c062816a874f160c1d34f21895e160c1d5464d827a02340b580c51e41192e32586550c993c860bd8091005604f479043b782fe0eda79ac599040d1b5625783a68d331a6436a47158f2a1c72346c68d0e293cce3ca86d69e6303ec0b547358d261cd238bc5011e591a3e34787169e5f1c843c587329e5b0b841a382fa8da71e5436946d98f161b62354c7810d513cae07f8103005503f608080fd00553ca607b80f500553c9e02f81aa9a1b1bec3d3879899df03241084cd98cb20f260e881f0876f03242d18210830f05cc0c3420b82f6138410581ac842f085c1e483b6948733bc66c82251a190f265218dd30432393a0eac65503aa0a9210bc3c9045a085c1148dc09487086c1188db0876f0edc1e4c3c9044208dc6d743c99b96087472443b79b8638f41128e828763290c1d883b7079e29021dbc3c9076e298a521cf2714ee0f2c5214f2787820f1452943b1877e0f0c1d88a489e4b196c791c0571e43016c0b5410d81f20432176c2d905d9) (q (ReplayFast.packedGroup 6 0x74c0cf84eea117195c21b50898ba210fc2fb508782be11aa7ebc4710c1a19bc0b7901305623f5a842c0651ee6062233bc1270c46119a2e3c6770b8e1822824c66f2091420e3408608a103125c34084be9f9b0454307828c85770aec7e6507f8cde11c425b507d88de0d2c1d78f00a0f70af41694f258cb23c940f942458bb203cc122507584fa41d283cc47f026d3fe62408ff8a0ef13f417850758d060b527fcc2af1ff13c2e79584369e13041421c4ed18ba217ea069cd110f363b441c48f0a819f034c067816a9a833c246a083711dc941ce23d847d08de240a838c3f3086141be32a8592a0db160c05383a8a0d70f3c52a5069a09a085a29fc53f09aa1502833c0a3034607ca832c0e701da00aa831c3f30869414e8298121041941861ef90458b064112829cf7720a6083a82fc689097d41760758150a0b70af47d950598c1a18da82bc2b50599415681d8134a0a716ac23350518cba3d3412b504f84063df2826c0c90419412e0828436a09312d47ebcfd70c6927de33789f6a08f0b9c1728464a08b029c0f94727821e04440768f28885710ac39350438d3a1ca2820c1610da940fe307860d147140f67e38136a0771aec37f4ff9822a183c7fc81368d6f11fc35b50398e0a1bfa81bc2311bed40d60b08468a0670fcc7a34f31856a3cc2806c0a720191a963528712a0630f9420d44278e0a045c306815d084e1142817cf29021d283650882f0925b1a142b146a78d4e408450682cd03fa24b2798cf3105a5126633d84988e77045439d502d81f610da39dc2af0e751c963a48724a057178c3335029869615c41c850278b4e199a496c27b1259022e01d808aa04b15440ed502387e6119c32e8434a0431a1c169501f82da404c2ebc2af0bad404e23f866f096d3cc60e786550cb20a940b090128e77183c14740e9895a3cc2072c0e901ca00aa215c73b08551a9e15e86a6a03b1a24805501b81d6044280cc3f31f913d7612e811094231b443894a098c220d2c22949ed81fa09624e9c09d07251a9e15f86a6918b1a1c80548258c4611aa411c3f308d51a9e4f688c514221a9c504847f0cde05bc154882510460ad44e98f5d0baf183c08a82c508fe19bc0b784a10eb61d7437d8f8d0f0a0a3c1468135026e18dc31a87b100ce151c2cc80bb011215743b88f330dca1b0c0e582070bae15bc3b449ed918a28443538a0913da11fc337816f05520f0c2ad84b70eba1e1431b860f20311a9e34486a6a027073c0f846a78d4e402e13d82d48e8f1d1c35a4ff98c6e3f1e35e87a28d4f0afc3534f5982ca0422353c2bd0d4e28245088f59118a05bc337847f201612da7acc6a71eb228224fbcff9096d1a9e15f86a693c7144c0d446a794223e944968fc7202627b41ec89e307ae27dc04b86a7057a2312353c063055212040b68089016e1a9c7c68137022a406615a89d29f8f27b47e383c113c5405e28e8326a02b198c21b5013941a07f44964499893212fa808c1371f1e12da355c6ab0e99403e2bc81f0a01b160c0f8500b8eba3e343ad86fb05520ad44e981150c1e0a3c09b81c700fe0782802c6a90d71400e39a870ea00303ac0844ff98c6e3f5e3c2875c9f8f40144964fc18dba1afa7dec69b0eb53e860ae876c9f3313e47fc4f85862a10da7b1c60d0eb116060f98f390b0214e27aec4b71eb30f144f64f558af207ba380c7010ecd3d2606a85ad04253b9e2bc81dd03dd1ec631a84f30c6d1936021864c8f5f05dc7eb47ad85b23d623d5c17b20051ab60bd900082f305e4356413382de04ca3d4c03101bd1e9e27d8f548f3b13cc7b141d5895207523cdc3771dcd1e5e1c48fc68f2b05cc7de479185b23f023c5c2d91f311e062a48fa08ecb1a1c2c9475989463e123a5c03d1e910d5627d8f5c830705cc0c141cd82ee07320e5c17703950b7616e8354896f128425b430b85b60c2a188c2db062109161638244833305d40cc419782ea065a0cac17503290d4616e835084830b1c120428b858a0a2a0c4c173031106160b98184839305dc0e4418b82e6062a104c17904110bbe16c82ee8e0f00fc17642eb85b20baa179c2d905e50fb616f83ec861b0b6c186430f85b60c3a189c2db06250fa616f83e887e30b7c1f843eb85be0faa229c4a308a50e4625383908d3b1c1c34e47018e0e1c02355c7070d5505763b2815c8d771d9435d47058eca1d2a008c70500211b8e38286e28da31c1436846a58e0a1a92351c7050d451bae38286ea8d2b1d6434a47558eb21d523a1c7590e851cde3ac87368d2f1e0434b477f8f021dfa39dc7910e751e163ce879a8e931e743a446fd8f3a1bf23b4c7a70ed11a6e3d3869a8e8f1e9c3a346fb8f4e1bea376c7a70dd91df63be87848ea71df43a947418efa1d0237bc77d0ded1d463c587508e431e2c39046e18f161b8239fc7970e7d1cb63cb872c8deb1e5c37a46df8f2e1b7a361c7950d851a2e3ca868a8e5f1e5439746538f5a194a3d2c7b10ca51dbe3d486528edb1ebc329476b8f56194a3b4c7a50ca5134e3b684d28d8b1dac26946c38ed2134a35fc76f09a50576361815c8d3b1b140ae469b8d7e057202ac69b00a91a5e34e805480231a5c00846958d2a0042348c69100211a2e34580108d6f05bc25084b70eba1e7435b8115026a1e6c30786350eb61e9c37d822705193d6e0b984f31eb50a36162828c851f) (ReplayFast.packedGroup 6 0x30342858c19064a0e341a88c20813708dc1098c1505060a4468d8c0e813313ec273818b04620844609824721d6303202ac12f0326139c2a1859705ee011c016801700260b7c02a8c0b183605cc27d806901321b1c0c58771046e08c41098211182a304c1418291048e303c6068d1b030e3f0436d81910d29026626f854305be1cbc361868b07da1084184911c80ab04bc26f8597005a0154113809921e2021204cc795025d01563ca80551875021617b801307da150461b40558326139c26f82f7005a005c00983e509e6443c02a808502e630cc6138c29185a0ddc1488215186e3d1c2a08854810b13cc2a1859705be026404286c28133015401684f3221e139c00b86c70e96309c61491131859021602a802d09e6443c0c984df0b2e0bdc00982df0e5e0fbc1f68421064e0264042868b061230c411d8692810b01a46198c65190e3154650823b1e860a441828085144102662518715058a3df430881190dfe1c1404c868b00d230cc229823b02623d0a04cc0f1061230c4650823b1e860d44096809b02b9015601684f3221e150c2cb82df02ee026402a86c28133019c0bb802d09e6139c2a1859705ee005c00986c70e960264614405580ce05dc7998d1b00aa072a0c9c4e70a86165c17b8047005a005c00985530ca60c0c6058c3b184e02f4279817700ce026636290b280ab0b7c397868b07de0fb4078809903260c247be86fd00a90c0e32982010026005c016804705f20bdc18185530a86165c16f817309f617540c580bd01821b1c3668aaf155a30846078f330d861df43d38fa91a3616fc2de856f0c1e19ac2e7876f0dfa0a32329c0470db2175406180bd1821175627d8013002e00b402382f905ee0c0c2cb855303161b343be85bd0b7e19ac0b9854305be1b1c361872f09be0fbc1f684a30842183419387370baa314c2118c568bab17540b980671f521a2c164856f01e202640c983090d2e194a39bcc59194e019c184868a8db3004c00b802d008e0be417b83030aa6137c2a1859705be302c61d8c27185202f4279817700ce1b140e581e5186e15041f687390e6a1bac00884d3040e064c11e81ad1849150621084230a811b1626f854305be1b6c36c87370d2a1b141f6842106121502181c3030ee31dc4112822718151dc6608823b18510c0e2a984e709be165c16f821304220a0c1818c0b1876309c05e823302ee019c8548c2b0db6091c39b8695184a0fb402984210a830c9c61843038aa6153c2a584df047613ec1188ab11842303c60990a91e661b1c0c381af195104be17b82f9008e00b400b8015184630f457080bd060632c466384f7025e324c62d86c71ebe061c111822f035e31c464085410ee2137c2a5854f19511dc60d78ae106c20d8c2bb8f4d1f463f8c3b84c5b805a011c61180bd187a331c27b812f19260c0c6588017002a3ccc3979127044631c462d836308960fbc2ca912298b7139c2a9821318b60a0c8545127805a011c61180bd187a1a4c66350b39a360a0c1094ca99f4614f2181c303198d1dc60d88c4e8607011c6118c3d05ee0be40168017002613dc661877106063d7a3b8c3770d8e1b2c85987150eea3d3c65d430380d20ddc27b80bd025e08bc640822318e2324c2a2817315c20b7c0c381af0a82161c2ae87710ef21c54345874306a20e34893853d064a17bc65483031a59449e2898511189e014c65445418a761504270850d04260a547d150b380d21514859512384260a0c1489122a24b14441925123a152316a7a1cf431ebd44861928c30a23f0a0c1488c29044e082288ec32718311ba639b86e8a23730642118c1e825f08d40978f43031544660b9874aa22f154c1b144cf899e0b727a7c54506ee0d447a7855ca22b047c23551138522084a1a8c0690a8a0d42888c21305060a448548c0ea21705cc885510f84723d4409787871f763d2a886c24703550d461bb8350a1e343c439c46938d263d7a885d0bd0e95442607d8432a20f0e241774f098bd63c22882c4d709aa0e541929103803a0d82880c041031543fe01c803317f943f627e8041030d43ee27d85990312081c87cc6e50d8d43de05d8692a1eb030c2cd83eea1e70dbc2a285608e071b9438150f18d66037a877c3450a6d43b63698196a1d706c40c350e9802e008c04850e785e63d5c2ae4f518b2e3d42872c5470f39438e0c28f679ece1572870c1fb0ab9437e0c48a1105dd3f062a48fc11f854376042868aa1b73ccc0e645598ab21b0a86cc041141a062286bc05100c9435600f81aca1a701c40ed50d18296077a867ca0d030d3dce0288f72a19b154c03e81daa1971c4c864c6a300c9431e01990c59ee6061a861c4df06c143061f690bf8e6a1c627b9cf7300c93d3e1c68f4ea17b1cdc36750bb878a0f041d98a48a173147402f81aca16f0d741af84df003a06b285ac501068e3de2859c6c70d961c543ba8351077a1572858c3950abd42be22a8f828b5b03542d68214a15b051c855c073012142a62a38d1aa14f0cf417850a580a20c4284fc03d213d428e2888326a143166c06183eca13f1a4c0c4509da132062a84dc5990b794266366877d0b79425e1eb892ca12b0b14307876885d7010417590939422061a848c17d02f607ba847c3fd0871409e2d590268c6f183c31b43c980563fbc1e44183807a060a846c08902da04da0cfc1f103e6))) (q (ReplayFast.packedGroup 6 0x4ea898c03d030d41e6250874b20f144be2d990131fbe17e267cc22519f144b6138820e8d6f19bc35b4f979fe23e5c0f6512b864a028c0f64d938352017c2c18d92984b016c0d541b5838206d461251299bd6354c1138db4a24f122482f51239e92096a6f7cde119d20dc46f741a980be06a26d2cc37036e369266dc38519b544863b88c3ca23f0a4c109511d8406090a88dc24d02d5444e67080ad186944460db8da8a21f0dbc3c5510d84f609fc29f5101a2024434617832f1861443619b833d1ba9440661b8ddd066237a287fc7090d1a0c4287dc031185d432e02790ca86a70d4c25c50f38ba617f266fccdf1bae0ddc66d4cdf87120dbc66f50e784ea33ba786cee91e1a0dc46a44ff5844e3fd2871c59901760822862c03b0135304e05d8c128c9b05ec32650b389ee438a7a1c0391e851a4e01c8692879342441e4419f8afa067a837c65f20dd1eb627a87aca02f178c80b45b789e616da7a8c2391ea142a611290fa81370dbc04d507982de41e235bc2ad0d6d05e61138178a12700e40c344d38076134a847c4f521e53c960518f24a05302748144a0982322822825c4fd2095068634382d4820304040d05085808243fa83fc5e3211d3f361578fcca02705bc80947978cf607523c0c2d90f2d05de0bb8780a0970104177445389fa114a4a9c9530776255a033c0670a8e072a821c4f9214d405e27684eb1e5600ac18e84369fe717ac8254fc18a1a143c3334fa98a023cf27cdc4911f35090e2e982429f4f01c403681f09f370fcc7bec11f08cd3d7e331865f0b5e3f82762c4e309b614da196c32d06760cd4762432d994a0cb464d4f4d82be053a6c9c5150649346e02c816a99630f041e583b914c532a61e583cd078229da0d0c1a104b1329e65380b501623012653ccb5015a34d2650cca1044608ec7394ca19b3208946b54c6598ca08941118d9298cb359c11d8e6498b73b241128e5098b3409c1094c558ea21cca629cd971bee08ec78e457b8af613ba619c65f0da9309e03d845b06c5114e02084529843196432f8644810b1a0c0424c1b82e20eec83f438f86d60e3c53242f9807a08ec17c4c138b32081a607c23b044e2caa606c42321412d5e2d083fe800300041784b49852207c2556c03121ad1c2e25684af0e151bae7d38fc28d5f12b425786ea81bf1abc06f4a79895a12bc53c40df807a037a53ccb631fe22d22510c4ad095e2b247f88ab69423013c86246c98d92061a42ac6a30e351dbe02790848ed7191c24e474b8d7a1e922dbc62b0b6d1cde1f08bbe8e172c9c7f88b328d4b1a9417746fd91ce11cc53c4391a0860e42375cb4f1fe22e1a36ec4a9095e0f7236cc4ad095e2d4c7f88bb28d8b12b42578b571fe22eea34bc5a30d2b0324109469189fa4402329c4ab095e3e4a2eac5f70f1e1daa2e7c0530a160c3a17cc59705f23d2a2b7c7350d210d4e7ef85fc860b04ac182400386de151439987350e421c3c1a980030f2111362a28373089a0d322a0c9e9117211cc4f344d386e20bca229c2f3142244021f7c5a304250f9e06c81c8860f12a425583058c4e1272181c4ad0956064a180c04121260bca17ccff30b7d0a960b3810e84931114105c73f0e1507260b38108832f103c084419385ce3e6a0c8c23b031104be3118127054904b626282f08137151427a90e6810b09fc16a405580be405a007c055186e01540238c0b025e003c0968233185608e46168771017a2ad42cb8017002a004c1f28419010a30cc1b083630896116c22c83ef0e721b7404d82830522309c03381c9201a079c61282470416084204dc20d04960924165816b0742199a042c047181604b41198c2b047230b43b880bd0b2e0bdc016801700260b7c03480850e721ccc39a86eb0e4230ec279854506a2026c0ba8177184a309c123911f0419026e1c680110136134a042c047181602f42cb8084825b011c60580bd0b2e00b461b90f1010b0fb404284230a2230c204dc505060e448202ac12f0f2a015204cc053032d015604d812f09f6165c17b8047005a004c02a877103161b1c39783ed0842307c21190a31831015609784fb0b2e011c0168055182608c40c586cd0efa02642de4055808e026c09784fb0b2e0bdc0168017002604b40c386c70d9a3ccc397877d07da108460f842318320c9c2708055184104b60d78191221a04b20c8c4e10422091c096c1b11819026e0978047005a004c06180bd1822026c36384fb031608c46098187035e06c460680f18a26443204dc015008e003c05e80c31822003409784fb02e6165c17b801700260b7c1f28f330e2a1cbc04d8237182a308488884e10b4e03c41b18c1b0a8a0ddc1a883530d860e341f38325183210c41808a3c81e3165c17b80470026112c1f48421064e446a04dc047017a13ec2cb802d03161b343be85bf013618b4610409b8b2e13ec0168047017a062c366877d0b7a026c04c8c128137005c02380bd018630447998c150da6002c04d91111841026e0238c150b2e13ec016818b0d9a1df42de82f705f2011400b801509c217bc29e81af038630340f0829103b608340f2823d032902662f98c1e80ab1e9c8888c14801f04bc2cb82f705f2011c016801700260b7c2a184df09ce064c02a800f018602f46088c0b183613ec04c86c70d9a3ccc38a86c30efa307c04d85bd0bde17cc609853d0386) (q (ReplayFast.packedGroup 6 0x1d6645c85b311cd16962d485a50ccd1b8e2f186670b5210e2364cd190af212a434391bb0c0a13fc0ea85ca813f027c0f84181898606043438f710d92380c66381e50b0e13f429546c99dd2402436480ad1a9106060c086871ee20f643718de320121b240568cea8dc71a1c0c08f7107b207942c384f70a561b2689a8c9f20120bec604800f197e100482f452b806614aa0c0c6871ee20f5c0c084be8bd74494288916700be3ce2295c1bd098f1b240ff4181a37a1a1c7b883d908da3ecc68c857903ca161c15f8f3120f614ac3cf81c70abe34c43bc818104f609fc2f541819a623ecc1548d19030209fc2368a8109121d620c0c46d055246fc263877b0dc607fc0d781808ef315e468c86871ee20f643cf855f1a623ecc15487810ef223223cfc1ef03e2015c0e185131fc609cc0d547819a3234c413f88e68ef309742bc85ef1fc63ce40f781650146157c8928d31119e23a445c860f0cd635143cf878f0bf242242e6843711bd14ae23682a90b0e149c29581e1038e157c698848903021de446488b911ce23843078d450232343414747798bd61d6608a860f0e7646fc37f8a730d761c140b68137218a1d620c0c9ef12ba131c3bc87110f221e040c08cea8bd724f42f58a30a37f19ac307873b1a1a18d28decfb31a3215e47d3814b03ba02440f78043049a04228ddc59f0b3a199a7f1c1c31fc545be43b887522dd284e33f8f708bbb17742ed84ee8bd728ac34284bf1a32097413889c71426174c2f5519185523eca515c1fd145d17ae2368f7b03aa12244648a33145619ac2d99190820b17ac0824f8584f23f4266ac3151f0a05941d446138a46184a25cc6750971184e2968612897305c41e784b8999333241138cd4a37310bc02e8326a36f177c21b45198a32199a8dad1b50a7d3ede7db8fc096af01540f9858322e507d60bd81f4882f107c5ab8416a36b07142898536a36713848b351b18a9e0d72325c49b0c9546be15f8fb0a24714842948612820b04147f98f470352448a8d6c5270a3e184a071c6810ac50376071800501b946ae0de9092a3530b8c8d450a78062429a17cc4fb05f13d462798f50a2c3178c8b0514b8bc6452a4e9c57113a5410e01a9042a12713dc849514d8bc6453212cc5eb04b106a628e81a8a0ff03fc83f44278946109a1c8c4a70721364e05e86b08a2f145c6c951a98a2a13ba25ac67309691bf637e8a72a1bf1434280853a928f152c1ae43c3929a252c1e189469c53197c331843902be119a6fcc7510e191dce27e804121bd1cb63968773098d32e628b81a6941b38a46fc8cb88d231a4427e804114193ee605e8fb8a34f32ac1b3837b195d38861b38e20a34b00d47cc45bf8b3216fa8d1c5970b7d16e62cb85b8a34300f460b519f89ee06228cec4f51f3d466e028804f1c35455e331851522ae45ca8ccc4fd05d5465e17182e10691465606a841aa327032c2d74701a0261c0439d5063a0c612721ccc6590cc60e628c8d1450562183431a512f88f612da808c6650a9a076c899807502d5090e121815905193b4e0f0829103c5344606c81108f3705c480840d39a22034c3cd838b070e3b4a808c08908fa40427e5cfcb1a0202b463c464f88fe0ac4809875d0f0a3514327866f225d06660298198a31f01c40ef518d87b21302547c3b3151d462e11a8d98a00b401405b43538ce6174421e8352a313122c322511f80a6447a8c3c2bf0c9146167b68324a3070f4c2b14399a05a0e642b1515b8cc6456c2bd4de9986e0cd46f45181819610528bfc019004a02428bec31900c145ee0568d04a2f331ec05a8e9c9edb004c7b645d98cbe198c2ec51778406457289bc665019a44da899c079226527de2ad89f6a2eb168c108415582aa3302899c54d03b50cb61969133196945ce28a83209e174554785517182fa07828b7d0650211266e220843d133528e608b8115147145b6240847914dd26fe2e889bea2d701bc036816aa2d30344149820ca2cf016419251498cb2198c81684bf0a2a45228a3c3b9012e451a8b2c57707b9458e22085fa876b11ec23889e6872731240de8da2813b02741da83929f8f06f4625458589c2139c2c247039f8e3512159c703056545861fa84348bf719ac0b785fa84ab05ec0bf82548bf70ac423f85b30bf612d28afc50d0a7145767e682af022a41528adc315229515ee2bf857a9b17362c6c88331183d45667528e8b071234128abc4350862040c192515585ce0b8c2185153847237fa8a8c2271b79453e10085aea29b0fd47e446ab86961d6435580b6a2970fd421851498cc60c847e484051ff540c606c9030a28f10fc1c944b38cde12ca8a1c5b30ce6450a8a2c79f0f1e17e2259c47b0965313e0d881bd189d450e25985fb8ebe1d743c787850bf6193c6a2502994121c9639290288bb311ac0af8438872703cc17f85d90725450633984b8a27f12c41e289529fcf3f9c25b513d8ce625ca890cca11bf6355c1138db8885704ec890439388560e4a89dc675097144a633a84b298cb3194894513980820bca89bc0d102d544d627f8501193d44ce77983311db1447e2858312a1db0dbc3c84259820a096282cd0ed0d8d3cd632c900a8133142c04c42459e6a091236fc0d1223d1b2636f86c88ee3045c81e905882ab055476383371dc90556198833d1df504ee3b88c23044631c209cc13902aa) (ReplayFast.packedGroup 6 0xc5c43a83f90af613bc1ab86d502ca02848b743fb93e6216c43f802d094a12841d682e10e0a279c18a831910ea0fec1fc82f7005615ec1ac80a10da9279e17084a509420fcc43a83fb07f20bdc200857b1ea20ea41ac89e68e0b216c1958705094e12941a18a1b15aa2f7c6b28bb094371294250885b0e0a0d0c19584a714361cc44ea8ad1138e2eba50dc4a50942216c195873f088927ce4f984a7094221a443384a5150a216c43f802d05ee0d0c5264121824200aa4f9c85b10fe00b438283ad0692144425084a710ce21a430f84a5150a055c81983f3082a106c7cd8a1b08da123c06c88ef15262a444128a3522ba080c4f94a91894e12842478a9310ce21a430f84a5150a3e6c47780d908da40cc50d83f302ae157c22d8fb706c2139c548801713e60844153917714692a4625384a110d2219c2528a851e5610d42ef89f30b662a427dbc4a1094e219c43484a5150a0d6c8a684ee949b0fcc8a59071086619742f3815f1e5613bc1ad846a90b7129c250885b14922934619cc3306660cfc5634c3397620cd456a4a4d8a221284253885b149200b4619832490b721fc42d83f314993eb62bd83a307520d5c0b2852b09dd216e42d8a4c9867004c17d833a94a3057c0b28c3308d5216e43f83ad16aa216c331865f073a421c21a485b81f60eb45aa831f05c621fc01684a1086a19742f1839f0daa0d5c277884b075a2d54016843510fe0d5c17184a110b628e21cfc161073e11aa43fc4a70946129425083ad10fe294454a8a8916aa1cb44d74b55886610c40b28663075129c625184a1094a2a543318fc894a32d541e0c4a5094629c425184a514a2292c1e08a6696ab21fc7e483ad0cae158a538c685152e0f1c5334a51894a128c2539183150521fe43f8a1f875a3e921e6c6850946287c1e683c7147d287e2518a51078229c24d7cfad149d21fe25084a310fe293c25084a31f5921fe25084a310fe129c54484a5152a0b9c01683ad0e5a3fcc8368a1f135e0fdc8ad83a30752059403b80a50a5600ac0d68a6f078e0bdc550853312ca063c5a6837b16a93eb61e08a6e9f57059421c4f6b878e29a27a8c3a3074a197c81a4f2388c6119432f9040904b049c4124ee99096216e1e0885a8bb317641d1461f8c36187c2774d6580a2275465fd0bf061928ce27c8a32949b12942508a690782293262aca6f077e2a82539c663073a10e251dc55b174128e628785e309dd282602290aa93cf029401546818d0213023c5d0bd13a90bbe01d88cb0e3a0bba3a7c4a7094601ac2a482dc8e5b129c25184a509422a5418a8a8887a30d343a78482805b140426b87050f161cb41e88ba107060dac5738b89215e2e4c4ea87390e5e1acc3c1802d165d1cae7d58b7487a31cb43c587050676129c2508ba1141228e4395858b07a100b626b8073215e2e4c4f3802d012128e626b87150e5e0d345c490af13aa2e4a504c78b01622b9a396c78b0e0a0cec5d08b9d06fe18ac25384a10b161cb41e8444386fe2e82105c2f10416110a465c4a70946232a3c5c70506761e2c3898a390da202d456e8ab306f601044e48ad1080a4464557478b89e228ec01a878b14663eb45044a3b95ba2acc0208fac94731c3c3a980b515ba2b641bd848294130de41be8367141128ce178900313a9282626b8bf115fe2f2c8578be293cf051c0a58b111ea22dd2016c02d00863dac58849d58b2e128c25283e8939b128c2528597090631541f4448389461284241433b86762e6419f8ac286770cec19c8ad49393128c252859713921e42241c62b0905272680183e8938f1114028873d0d1a0c32481c4a50942111446488f38e5e1cf2466c7410e310d3625384a30a8a0d32465c069069d121609884849193128c25280bd07d51e7e1a7874f8e2a1d3a3bdc68509811de628082fa8eb301441864747808642b2382c0b515bd081e2cd82068d9313f487546b9a17629041dd8a3a8d571784333407d80fa445a28ec05f0a391aa6293851f09dd184679181ac827304e411d82251ac9147628e83248a57179c21b428f8856060619b8c64827335441138db2818f137c26b853c81271a1c8058092816f409c10740938af2346426180b70d0e41ec798905f0952024c28082fb0912005400b81290ef6417c2078f58816f135c0e9879e81271a1c2bc84c30d92024c68c824d20f63cc47d982bf20be12a424480b703a207a40b58129018e033c20d40b78a2607c43cf80a31f6a06ac1278666812715e47d290970ef21a1c83d8fb31e620afc261905f08da0eb43648181055207942c38f3903de024c0e381dd197e13c42938489016e04e45198a0513aa27e4463811714121d1c8464139851e14ac45f88b51176183409c452b82da022468689c5123a27344e480630c1a1aaa147c75913ce271c39d88c90c1a045c29540b7851e16cc81f80b70eb228c4539873b14722324295c6ff01b21c1420d83e508a102de05b88f3120204e4465428f946602dc466890311ea184409cc119141240e414740b782da0224774823b02721ae4354852b016d3ba666f8ce8946723a453a8a3302da0454308828f0dfe1aec382813520621142686c1150e7640ec8464cbf9f661a1c79882bf1a32130c82f84a9091209fc7db853c98d713ec84e4c6398d6318c1978c60919305b43c0c11520aa1cea3bdd11b1e711de62af809f06c1)))) (q (q (ReplayFast.packedGroup 6 0x20473a403787160372007c0ad001d004605e82df006e014419b8010810302f416f803706560d0443f80510023108c43484d1099a0c4438d86b30022020406d487f9cc610347324869817a00dc21183ed10d21ce21e0c3950649003e1c18c6707160f0426b8c6d08021034634800f1e590f061c583c1015a31b42008c6881bb36fc11d91190d9e02247dd80dc87830e0c1bb838b017a0f047348e7106c60d84225838d072a31b47318e790d27014419b842310fd0f061c183c10d260d1c6334693881a1a4c1c18377135e27cc6dc46938782103405e80d907061a4c1a38ca08783103405e80d907060f046dc91210d250f06206850105f6003c4d7837713e61e5473583c11cc927ce6db83c11b6926be05e837700a227cc43a8db7135e36f24f9c0511cd639ec4d7c36306c2108c19b844b071a21fe65f83ea90eb02f416f803702e608ec88c8f4321ba1b1a434c6b30112036a425c225046e08ec6b147a18f42088c11a8e4e8f43360c10e8d708f3705943b8c0ed02111d962f08f848ddf09ec1664639856216cc31c4137822a0abc09b46ed88f21dc235dc68314690a3627084d90a790a2e256902a84830afc810415984061d7c3ad86ef0df60a341458159038e09040c681ee85270a4c10a46518d0e0b3a324c3bb2025186630c86488bb30f143cd45c9857e3f4a2cfc2ad0485081e06182068b3b04e472c82231b19158626f84d70a71139627184db0a71110e27284dd0a710fee26f84d70a6d07d60be81f484b33fcc0d48258879b140428883430a790f061ca8360871f151c2b042eb96820bac5cf83bf071e2eda1dfc4ad095e0d0c092438f877e0bac5cf8653179240245eb8bf3078212bc1c783bf05d62e7c8048bd70b162fca1e0c3bf05d62e7c1d0d0090cca196c2c942eb877e13f456d83a105d612ac2578f9317920dbc5f942eb837a0baa1dfcadb015a2bf21d0c32b095a12bc1988125176d0e7e0228090873b13f419e82ea86fb41640c3424384be080c2e9860f0cd616cc121878d0bf1054615e815084871bb437d824286cf06a4053851c86af11fc0b790488677177c21843198b92170c277415797f230241128bf6824b1444190402d82ae00b4206812482af0c640ab84a7094629841b38f93067504961d684bd02490c661d68319024b055c01684a7094a1284542835706fa0e7418e831b094e128c2508a8910d2219c30f84a5150a0fcc434886701f6049423384110211049609290651f890cee19d89f3174104860928120873b12840ab84a7196229221bec4a70942055c1be8c3314910df62508157094e0d5c4348867094a2a142518a8906fa0bdc526437d875a0d221acc2bd20410cee1c1837b15cd0c5e08f814e82b740f431a4157862e195c0ab901902b5055e25284a106760c5c66a8a9b0cf20c5c19d84a509420d5c0ab8cd5153619fc2e5802c86af13fc016433b86b2056e18b84a3094a12841d6815b152a0cec3828a4e8677056c18b84a309421a1c62a415b87820eb418b87050799055e18b86890942055c25183ad062e195c32c802d0b42129454a859f0675055e01685a1062e19540ab867708ce3df40af83ad097a00b42e285a30cae12942509161153e29a447c89fd146e12041588b6b1702080c50e82cb04ad055e18b802d08da18fc244840d0922170c8a6865102b6055c25284a1153e29a447c89fd153a0ac46a287a10d760df409b433b9f560ea218bc02d075a286c18b833b0b4216741ab839d14a210d21cec02d0b42127c53891ba86af00b419d85a1062e127c1d691bb073a2d5219dc02d09fe0eb418b83bf073e0e8450d802d093e12841ab83f3081a2d5418a833a873f0b9c17282e30bb10d5e2bd83fb1f5a187c27783570daa0e7c33343bf87420c5c50d802d094612841d684030b3e2d521d0c3171436128c25083ad0742110c18a83bf149d110e1d684a3143612841d08317005a2d54203844314dd167e18a89ae87430c5c1d683a107e63c8a1d0c3171436167c0b083a110fe19741f984668b3f0d5c18b8a1b005a12841d688750eca197c2cf83a9062a3ba4172802d09fe13ba3b2c3ad062e1d9418a83a907e638a23b2c49f005a0c5c42583ad10ea0d5c1728a7309de140c3b24a738032137417d876490971684233815f14e646ea3b2c317005a127c1f9846702be29cc8dd84ff062e0eb41d4831510ea0d5c1728a1b094213bc19dc33b10950c5e50d84a509421d9418b4cd5894212947b54a938c3e13bc1ab84688ecb0eb42bb87649523060c01e90f686fb0e0c1be8ba08547049c31182a2946b09fc1674a1b875a158a4f9c37d15fd0e7e32e842d073d21fe0b2849f075a199c43f82e3063e0c5401684a11dd213fc30f487f887211741d14443888621fa4f3c3c712d921fe5ce837b17e1110e1bc844290eb15fc18f83a890b716847e443bf94de0efc79d8aa086cf216c5e583671741216e1b5837b17111c1632c865719a90fee27084e5063e3eb2016c02d10fe0d661d68319891212f218bcf6b153500b61fd89f310b621fc01684a509420eb438289e705c60c5418c831710ea187c20a841b073e11b4247849101b22a7c47c8a1b06b21284252887520c9286e25284a110ea055c41286d5146e198c2bd914f22b9279e1d6885b07f60d22382c3fb10b60eb41a482e713e6216c43f802d094a12841d683150632) (q (ReplayFast.packedGroup 6 0x95c33a85fd04ba17dc22884e50a66095c17182e1232e0eb4195858d0ad2159c6608efb1dca014401a84f9061e15b67b082f08a67097412b867509420b8417282e706de16245cb87690c163efc23544e584ae19d42fb85b10bfa097425882e105ce17247ed8415093a05241664451804e006c1728cad015a34ac80d809084af10942998535232e095c80e888484af22241d682e305ca0b9c258817107c23cd41d5825702ca0b34219825d06a621e2214c65d0caa1822212c56d232e10942988bb70fe21f6c12f87d8884b0eb417182e70ada0f6429887ed0fe205c4339887506a61d7c3f3878f1e1243cc3ed4257857a0afc15a88370f9d06662858198848711bc8144159884a114209ac76d084a10a47a0845082330b8c172857707ae0e8a077c11901de04d4121825702b2208427281fd0fb113960ac882108da0b0483a88270d4e174c3368ca1102615a42538f3120b6203c40d90950eb63eba0acc46d05ca0b9c272905b1e620af480d82c120f6097432a86590d0644540ac86ef0fe905660ac859f0dde1f7a0acc889110e210481f8faf055a0562272c1af20f61a0c272464990961e8212bc24304ae15b604284e484af09ec12187cf19421f141de87bd08da095c2e487d284af34643e682e705aa41d416686570fa20aa412f9143087a3f243e34243847a090c1ac88c50f6d090e1ac802109c606bc0d58f39012632843e287bd0f9a0eec04987cd20420aa40d0825d02ca11b404287d10486450c8d787d284870b8c173843d08661f1a09ac0ef023211b409a824320360af427580291e620b4c10982570d06416c1ac86490ada09c4418464984e220ba2b6cfaf0eba1e141388835105220cc30782ad1a89095e102880c848713ac01487bf1e62084c10241358cfa0b045cf87be81df04648d78f31194203bc04b88711072021409a88130b3e21ba077cf3108da03bc09ac16d08da13ac0148085042604d41028833106a2034414866b0b66183c157815b011220aa102c27101f22d0412b413580520b941738113022e045441e882908d609c407c905081df328409a8f3105ca0b9c0778113022e045441e884308d60214305880f10820ac433585d31a8a097c2d99144826b0b8c17384a5094e442443240ef9e6205b465087e50ece021409a80ef01e608143f780850fd20abc2b682431026192440d456d910e1924437420585c60b9c219883a826b13ac26d85cb058e1a6c0ae86b50de21bfc1028843101e0ac409a80d91fb508161028827111a097c88e42058f460b1c65081e505ae183c15781370e763f34101820510261a9c33585d30c6e1ec43d2856d0f5d1f961638f3102da1a7407780f30fde02143f288191076167c43d47ef98d221f23f4c08501e603bc7d982a90fca206441d824310f51f9617182e708651ece095849c88731a0c83d41198f660b0408c9075111504661ac8c5519420b8c17382bd20f63cc47d986690cae1a0c43687e50fde1fd43f487df0fda1fc425380970ad2306c30682c5023205c43ad87630eda1a6c2e880ef08721f9a436cc5505ca0f840fe888110da221483e885e911713ac26d82e105ce172c20a483f86de3c023d9c027003602443d948379116208441f86b711091ece65082e105ca034c42987c30f66217c1de8f311a8e20dc4318cd520be21723d9c2e105ca034c3d982d70b0e024c3438f7110ba0eb479888371a8e218c2ebd0130d6e175a6a3c2bf03c5337e33e82b905a5335635b8810998b351c0568cc4997f022409b4ca9891a315231bc2af0c6d32862c182e305ca029c1d54c6d8bbe4552634c2e305ce4422342c6852319315608f90469867029c7904c11846e36f25f9c27902192f5e79390449793337c6f74bb78d0e2e7e13882d4878732a41e1421f843e08dc3d0421f843e35741108d4a843f087c11c8dc096d72dac4b64b8184e2094a2cec8930d6e24ea22ec93b0b3e254214cc5510532076a20ec45d083904e609c859c96d707ec48a4afd89fa2bf25aacd9b1ab608946b74b418cae0b522e3c5e10b8d26be1bd836b1bad03fe07f89ae95fb01048674adb878a281a54ec2b50d2d29ce1e786b694e3195c21a4a518162056a526d0450abd245e0fd8916949303fc21a4a3788aa127251ac49d143b115420d486989ce21a21fec3b312bd0c6e171831b01fe10d41fe84ee9437463c0f149f389fa43624d7c5df086921fe1eb8f3a90eb05c48a0459d8b3a378a434c1d31a5d215602781b900c91c5e2a7845906c5003e0078389015a31822acc07d201a0d7a2a9c077072e0d7a268c85521ad0c2627084d90a6d036e22c91b08103154c0f0403783563f3c02b81f0801f036c06e800f01b60c2401b8d4b1ade0cdc0de80808613304406ec5011ef1036e007838307160d1c06d408180723dcc8494037801e0e0c1bb838b006e03741a0808081bb0e0c1c5800f01b500de01b80810022036e738840f1ad502066b3840f1cc500de734840f1ad10046882839505f6004c00a90c30649003e1c1800f002a00443bc834706863972008c081006e10046dd8dbd002230a2040c081006e100416d800f002a0e0c0b9823b22321b1c366872f0efa037405e859710ea036c18483ec81bb1c5c73640db89e6165c2ac91a2810300dc200840d1cf639dc0088c70806f003c00a8383071639c401b8e7d0a06101c17d8c6d1cf2) (ReplayFast.packedGroup 6 0xa0e15f887c80a713ac014821105c20b8c17282e7050617cc7028e3f19da390c7208e471b5e014c285832f0a92108c87f428389d600a41088e490ad2097c41641cd839a0a0c275802109c609ec138827f01de1fc40d58cef106621ec40484e9031e06f461f429f892e1f22141c1cd1fb6190c27584db0c0a172a0e6c26709d600a417282e7059e0a7c1088213104a073443d85c70bc22fcc208908309390736275802904260a4414182e30b1a104429981cd0aba17dc30585cd19fe08bc666460b85c60b946c7822f1d1d17de717822f1abd157617082e31d0a08bc6c2454989fa134a0e6c2e105c60b946a98dd51bca36ac66e803f00d20dc42a481cd0db61c4488082ec8a670b8417282e7084614cc2fb8ddb1ab237b46718dad065e0dc42ae87068bef0b8417282e7045e33446c48d950b9a35822c6c4eb0052084c148828305c20b94173858d0bee108c7838d3f1bfa38ec2e68ee28bef0b8417182e51dde349c7648deb1c6e17360348371007213f42a4860b05e5163617082e305ca17dc2e684fb04623a3c67f8e2f0b1a3a12305d0db0e11173617082e305ca37546f28dab0b9a33722fbc2e105ca0b9c21185330462376c6f68ce31b5a173627c858d89a615763848f331f8514ce17082e505ce3a5c6e48d031c623a2403483710a92073419786d720950a7e13382e305ce157414f84e9082215a411885328ad30b8c1738e77084639922aec08510f50b3e13382a908da13ac26d8149092e124424d8fdb0b9616c4167829f10fa21dc439866f17e6183441686350f321bec82782b710750b3e2758029059d0a7e17182e7053e13a411785339c82108c72344e985c60b9c6dd84231b690a7e17182e71ada108c6b3426784ce0a7c6348818853f13ac014829f1efe084214fc2e7060213a414f84230d2236ea14fc2e305ca0a7c72d44e986020b8c17282e7087e0cbc72d8db51cbe33cc73284fd0b2e3fdc269430185c20b8c1738e5508463942133c4eb0052136c32184110b96099c167cbf30421099e27584db05c20b9417385cb18da206416784231caa33d41338e66859f0b8417182e51cb6394414fccf304cf0dc4408416382c6199a12bc6e70dea09a208ec11d053d05ce25284a307e1055627e830080d708dc11a8d9a804f0b84172806b1d9e095c01384e31dca151426d85370b0e099c0d781551936377401984f71ece061a013c2e100d6099c013827d1d15009e170806b04ba05cc75682cf1a2e3d740a2801b804e006c04842cf85c201ac0568c9a84cf0b840358c9b04ce06f46ee42678fc6055617082e500d63b3c1718267059e05541bb8d17004e006c1ac8090859f095c26d84e30a7641d4762426785c201ac64d82e51d9e095c013801b016a02b476c8d170122099c65087fd03f60d644284267908e0f741a58ca9109101ae12b806b01de1ff413381fb0fc22314428426783ee03bc3fe417385521a0c167406b80d60b8c17091010a66099c18781730662312c0cc86d30d8e1b220b9c267061e0b84171910109fa14cc1728eeb0aba05cc0e28e9309d21f622aec26705c638741728eeb05c2440427e853304ae136c27185370b0e05542a2836f1ece1b220b9c2e105c644041338bb305ce3be41878533065a095c275802909b6138c30286071dfa165c0b98225046e39847598211042609dc14a853b0b1e1aaa133c53305c20b8c12b84db09c60b9413381c30a76161c0aa855d0662026c775455d85ca026c65642d78a8a0dbc2ae426785c20b8c88084fd0a6601ac12b82e505ae0cc40de8eeb1d2613a42b481891d8a1b3437b826689d308bc11882190452364477e8e611d661a5c148828309d238d216bc2e105c6440427e853305ca32b463d81bb05ae08bc11882190452307c6618c63191a1a5c148828318ae13a6375818685af0b84171815506de2042133c5ef04cd01ae01084e3047a0b5c17182e109d608f40148211220213a463182e5195a13f4299825709b6138c2c6806b044a173466144e985ce0b8c1988ef909d608f401482111cc2166c1728eeb006a0b8412b84db09c606f4274858d02e6089477e85cd8c0a14dc2c3809b02a905ce27e82e305ca3bac12b856903123b1436685ef0c0a1df40b944e9847a008427182d781de06b20b9c5bd1df901ae1738cbd0186166c1728cad05c632940b984e905ae0c3c625818900a61b1c34586d30dca01ac03480990412315c60281e50506434a2c6c2e30b1a0cc47308e93047e38722c6c2e105c6318c63d823f189515a62c38efb0a8a0dbc8594533806a010461b445189ea443a187cda503623f1a12bc257061e07dc212c0ef0ffd0c3e12b802705c2006c17281fd03ee03bc402835901221eec6a080891a2e0dbc6954257884a095c18780ef03f64074400430f84ae109429a9197075a19d4187886108a214cc2b4875f0f1e17f412e85c88ad344ec0b782c10f8514ce12b830f084a14d44308675232e0eb4431853320261f0c2b3c27b203514ce43184510ebe1e3c2fb85b3102113962b5856909671ffc650885288a317342e8915510ad0c3e2128535061e095c07781fb10110c3e12b8425232e0eb418787930ec612cc894846d08de402c17282e70caa19f42318882861f0c3c2e985cd22aa17447bf882c861f095c33a82e1232e0eb417385f70b620c3c894846d08290c3e3b0877f0eb6))) (q (ReplayFast.packedGroup 6 0x1aa41ae836d06e60da41a38ba28d6b165c2cc8b9506062d82354c4590d360da4804869d179a0db45d1469d870a0dcc5c5436986d20dfc1b98bbe86d32f341b48bda8d371a6c580837517991a6e1c5837315dd116626b84ab095e3e4c1af8459002a0bec34d837f07160d1c579469b88b22c041c0834717b5116622c8ba307162ba222cc385070e2c0220ec45908391a2e34385a4814b02840528568876b0ed44f48475140119667388df70446365a326c16d090232fa310c3f30865090e31082428c6b1c940294621857a080a30fc4eb021114b602e8d1a8a4714b429184e4849f093c2f6461d9ba6089c6d84613814a00aa306c37b2331182e24484be8a3300c403245158a2a146200dc01b10d10c6600d83188bef006c54945e18036187a2eec01b1471048600d81208b9b006c8d645c7803617722d4c01b13d9163600d91228afb006c817457b803615ea2b5c01b1ebd0f2600d83c8833f006c0cf40e5803603922b4c01b20c9157600d857c8a93006c393453580363f82299c01b1a5d13be00d864c81fb006c07e44eb80363ca2274c01b1e5500ae00d802a89cb006c27744e387a61c148c1409f8abe15644a3809e89bb332467544db8b52115c1ff44b380363cfc2a8831883d707ac0f04495807a05662cc815880a711d4029421f8552087a177c37105dd110e02086c8887732c435c409d88760272149c0d105250d5601c8354884f1a1c7b8410d84e20432008c341002100b60168b16884b00b45c743df805a2b321d7c02d17a90e660168b64869700b45ad432d805a2cda180c02d15e10bfe0168bd885cf00b45de42e5805a2f3a171c02d17b90b860168baa859300b45e842c7803607940138fee856f05bc7f342a185d2469a14fc39922910a0e052917c84cf40347cb425f8cde41e20fac02d16f5009e013825f0506099c1dd81f48507097c141802702fe05ec0be909103da196432f8161054e0a7c3ee82d30fae41ec15f87b50d6e1fca14fc29f004d07d60fa817b02fa3d54435425f84be009c14187eb053f3cd48484283804e05ec0be8f55035e0214221426784be009c0fa83cf077a219a0fac0a70b0607d212fc0272122090c32c84bf22e205f48684243a2fe45c2101c17d03bd009e0bf817b004e2e043fc4027810a090c01387fb02fe201c13387f70406167c12f8e3d057e202a133c807004e1fec13d87f70b3e202c13382411005099e2c384428487009c3fd87f705560ab440582c10f71009e0bf817d004e0ad47f282a10caa0b4440582430f721fdc15884ed09ba05ec35d827b0b961f547098dd30366324a121c7f70b6609fc40341d58036184a0a4c0731edd04d61968149026a0ce41978ca2839b3dbc7fd415d8036187431086a882b308946354149826a32541998c98826b0cdc19f833d1d8504ce27c82f0813b15c404e411d9e1a34c476a83771a3904661d7824281e71cbc3c191a2804f0adc08e4021855e3fa200dc027003613ac26d82e105ce021420a91af0b95006e079801b004103ce010814b0d7613ac26d814709360572077cd2d0846030c2cd88f307d9038e19e8c84804304cc0718020812b078c0f082b503b50086010813310ba10f421d8861108a14c429a885f03fa1f8a010c13301c60b2424a81330042130c071886310be1394336848910b2183404a84a508da125c3e1816d022e109c09a4095812e025425940e385c20b8c17380e304ce05641bb82831a29038e17182e703aa07341b88d3d08463492010c1330042052424a8201108a10fc236849709121f0c430885910c63fb4071882b075a03cc163860d022e05b414f8853194204643ff885f0ad6025433680ee853f05b407982c7022e129404b82ff0d3a1ca44e984248507108c687415985c20b8c17282e702b1099e1c4836f0505075617082e305ce3b842118ec6829304cc0ea829f029210fc13380e306960464180434b892e1f12180c3df1942125c3e781fb0f750a7e0ea813305c20b8c0448283053e0d2c211830086970b8417182e71a460cbc68a429f908e328408c87fd03f621420eac4890266138c14f834b05060b8417182e502920bfc0ea8ec089c70b84171808905060d2c42482ff0603343c1b78d2485930b24212428385c60b941738d1f084634a2099cc690265099e24b87d08293125c3e0413389d6136c09982a9057e021443d826705061f1c0a4815c850721dc43e866b05ca0b9c3d988251076215c08a85d884cf21f433582a908da125c24487c710ae21cc306811702da02240ad85b3103104ce35d887b04ce21f424a81330ce621da133c6bb04ce1f1c010820110ae189c43d84eb09b60b8417288190b960ac42d98a431d5e0dc475a413384ce1f1c24a88770266215a133c49b0d7613ac26d80eb02b907561c481cd85c60b941738f0508463bb20aec5cb1fb504ce2478873022e11b417082e50bb202241e28133103208d45e440218042078a0accecd08463b02077c4a302ba1b043b6874902b1014e1a58f62804331a401040298bc21822010c4eb09b607342f780211fb6190c2e5402184ce00a420881cd09d6008427180ef1efe06b4108805304f60b2c0ea85691b8238340d887e683ab13ac13380290422008427180ef035a073417185b50b660a0c21e843f060213a402082f10e261a8c29981b10fea07543f64533987e3824167c1bd21ad) (q (ReplayFast.packedGroup 6 0x138426c853a8183142c36140bf818202fc56b80b517a502fe0b3812515ae2cf40b480bf17d606f4394877315f20dbc3298bc482d30d1c5cd41678dba12a4257843b17a5049619581250dba1b245d940c1831a2ad405f835d05d6072427d819704022b1402090770e1e1df40b4840515a6468c0b39001018105a62d8819704022b14558841b07ca064c0b44201956a13ec1ae82eb081e10045588ad3007a165c05e820107da108c1df8ac8840302fc1ae82eb095212ac39c872f0d661e0c7a583052345065e1ae82eb02ce08040cb8ac484030ba410041c986ba0bac5708411081a2ac456281c904030cbc36c41c9956a13f41ae82eb15c2100c56980bf1f710636100818d017e0d741758167021210442078b470d222e9a0c6c35d05d6059c084840f095a12a405f82a505fa0b3c353820102ce4004183818d0392070c494843d1249072605f836509f60724188436596622c9c01a90cb208506361bc82a9095a02fc16786a702ce40041ae82eb0212101406c85f1095e06347f88349075a0d940de872686cb02fc1ae84a9095a12ac4fd89fd117a045c15b431193e62d3a183c4a90b620d7417586610cb612ac3b5430389b214e2167c5ef040202fc302830300660c4416784fb060e1ad42de87890da206f40c442cf817e0b3c5d3431182ce1cec0844303840202fc5a3830307ce2c1c8d2873b16610bf605684a9095e0bf421d84a9095e0c447d486c086231b7457942fd854a080417e86050bde02fc01a8311168e0c0c7cc431184020c1e05f82ce85fb02fc25484ad13b6277c21e86a6859f06f44f94201895212bc1958337067e04941ee8bac839300cc0d9876e832713e47fa4169895a12ac55e819315a503061ae830705d502fe1b2836903920d7417581670212103c34e86e7017e03045a38b3b16622ad427c803505e21c24387868d0e5e1d0435484b68183059c084835d05d6103c3738201158a2e54028803302d2030438d4169884611e4152866502d21aa41888b4f0a0a091c0e181a716924132100c4fd0082059c084835d05d6103c37382f10e121a3423c82a50cca05a410086b9048e4134677829109c2070c0f881a6840313f402082f10e26030635182ce817f059c084835d05d6103c34e86e705fa0d941b481c90402127c5b88b2b15522d9c3758b610d36165c02890430e121c3c346872f0e820c4418683ed07d234b422285070a12025c05f80c102e20eec2f88391089e3e8234ec16702120d74175840f06ca0724100869d0db21b1435786eb16c21a7c53c46c5974e2b8434f86c48db30cac0928ac9067a2e1a357c4fb02ce04241ae82eb081e1b6456286af0dff00cc0d98a108db313ec15286d90e161a7c37f80f116a11c2e37f8ac88db3010417887130da21a8c02580410db206f403246d98886288234ec16702120d74175840f06ca072425684af168e2cc45998ab50e1600d47f89043067a013c38986a30d390d9659e8749163e2b5c1ae82eb081e2e6c1b286d917661a7c19581248d3f00cc34f907686cb0d74175840f17362b5c019820116d211e415284ab095e1b9c83b87090e263ccc35190d70e0e06bc5a9824701e241346778fcf003a0a4427381e516ba0d940bb8bc48e9307245f7823b16791a7e34f87068e530e248cc447982ce0424394835d05d611e45a38b83046a2c945f78ae10e921d7c2078ba68ebf0cf457e474988f206f45a3447988f22dfc23c8b2d04762c3c1ae82eb0e92103c5bb474988f22b0419e90430e261a8c5968033095a12bc3838b4b1fe20b3c5bc47078066013c0d9806481e3070c0784479846e1d243af8b3106d211e455a90430e1e1d0438986a30e121cbc346833d006a1c1c25bcaa70b2e0d7424f870b0e4e014469683ed061a11142f880bf0182025c1dd81711f7a12da3afc23704721cec583474986d22cec5f2823716f90da61ae82eb07ca100c202836883930d74175841103911cde19b86f0840307241ae82eb082208045a3873716791cee1ae840f05d51cde1ae82eb0e6e103c5984737956a0d74175840516760cf401a90430e121c4c39786a3181a1c2c383c18d009e1a7634e8064840308941ae82eb08220804375835d05d610445f781bd0e0d1ca61ae841105d51c9e59d84230e151c9635488cd1a591c1e1ae82eb081e2e9c57e832b065e04945dd4705847e081a37fc4ad095e1bd628883288de3108c35490bf21411b9e3738ad706622e6a364c6c915ae0cd45e946eb95c2089455e46e7866e0cbc56246d78a2614ea364c33706662b3a092c4ad095e049235ccad7156e2b4c354c4231ee91a761bc8ab503622ada1bcc1b7037a2c9a1b4c4ab095a0da40c98379163516fe27d82250b7d0c0e2cb859916760c0c595469b96ce108c5b1435d8cb60b4c83d82bf06b911e65bf8b3d046e2fba238c95d08e225521aec35d095212ac28c8a7b14de11e4471451987b623a423888e087b711cc23f8a7487430ed44f7437997ca08ec59d436986d22c94583822516190da66078b7104462d1a1aec4a9095e0e841ae86b906f20d741b486b906ba0e8425484af07b63ea434d8bbe86d30d1c1b444598d4214621aec4ab095e11641ae437997160de439b469b87022bba1d0c6b9095e12ac354835d0d360e8434e8bcc8d7312bc25586a906ba0dcc1b686b90d363ea45d146c187ba2e4235cc4af0956) (ReplayFast.packedGroup 6 0xef47c146af80da1b02284c7b317f50986130850887fb0ff44a9442f82c20182216c41b085e10b210ac2150b5a29222eec35d012110d635784e50bba10d23ddc5790f751fee6d9821b1bc51fe63fc8231043630a23fccc71043230f23fbce3f1b8a089474647f5925224bc448870112391fce490893d112a257435b8956848b091475641c18376070461a44379fe610da3f8c17106a50ff689f83fc8fdf0e2c68043699d2a3a841b98e9e851703ec14583690cc6216c8d445098a12252a3dfcef508463c421bcc295075505f60be83788ed71f543df46a3924a1a9c21e8928852b144435141b58ed60a540da47ed85d613923f5c5011fb910b620d841f085a418a01bc513006d1fa600b82fa8723064c1c885ec82530074094849e8ccb13fc29c45c18a9a15440e44437984a10da2ddc5c1099216ea28dcf471e4e10c4219851b184915ee3328dc281ff08447bb80fe874715ec1d147e7846e462a296c52d1b9d1f961e38a8e8fc733c41128d1c8fc3352467c8ce88fbf3b7c1128e52895f12bc11b821d1cb112be6f182211b65087e10f84ae829b057c0a647dd824211aa3edc5e108cd1976331865c8b0b084c2c2836488bb24c422e894e8fb327944e28701116d03466aa8df1044e36da066c0d1019a05aa3ebc3bd06c5187615a861c8a9f287420f454b856a43321dec54b0a9d0eee1de83cf077629923eac3c513cd1f4e06491948fa31f4449581fb12151f460fb81fd13091f3e1d283a320da059480847cd8dba106a3e4c9eb079e27a21b4d01506d11f0e5eb906c877b298c1de8a76854701f415190cc89c343e4227430389c20c0a26dc4db04011f063e187c08f8f07ec48647c583fa07dc4dc47c383fa07dc4db47c1922e25ca3dfc959079e255a3dec1f703fa269a3ddd0670791141633f85048f730cdc86b438f89ee0e3a1edc47d07b5006e26b801a8b5712043dc419f8486067a299c2430a65083e2d5820e8f03010483b46398cd618e2157c2af0f011ee61578d0c8f6f08d411b8d748e930eec1a946eb84861baa39dc41b083e12441ff46e99eda0782355c95b0d562572103d0f50dd2081a2d4ccb7037a37da234c46b080211a2150c73b0b521d240db82a08e7732ac50681b70e751ed663c81bd1b8d16a64d7836b037a06c4623425584aa16a221ac31108691ece63a838918fd1ec649b8971125225bc2cf89408f5f26d44c589b31306167c4c946798cf2295a3d2c5e10b5d1e8e27385510f431c9c0c9479989d210d2375c5350dd51e4e46d8a5d0d6e289a3c7c8e715021adc518477f87120dc4657477380f2076a26dc4db083d1dbe22b841a85170a2c0c945cd8b9a08023b6d13704191dae14a8c2b036e36723b4c57919710a560d881bd03763102107c295041d0d7e03d835e8dc71b8c62681b118711d9e14a83648ec31d9c3b0833f066a3aca3b3cc891d6e0cdc75846df89661b7c12941439f22050a3b1c0cf021114ae23d848111310466490891d124624a44858119124d0da61b4852b09c9033e02e80fb0651031606280cf08351b26364857c8e531ca46f38df5066e30d23b0cc85066632323a4ce211c2d0a861508c9c863b0c74015473b9c2a0dbc70f47299bd20cfc1998c30813b249448d890b1252027449144db89b6106a393c50f0bd91c6e1e58139067a10aa389c5131dcd1c2e0b2824d03e50c167bf8fbf06091c167bc81108dd7155427246e7860a0712371c1bd036e369a18dd017063641fa36ec3f909391b661758f868d93010c08846c589f213f48ce8e028d8713fc18385ca8d8301cc1d546b998ca04e4198842a860b144c18246b5860e0c4420d46af8a2214aa32ec65d0aaa0a5a33cca23142a19e44ef46ab8b662482351c3bf064d1a7e86a82108bcf015c0d545c79ef60f820a1c14301a5009e2bc81e5004e19fc2e3819285170a2c2f384e48d3b11fc45c43cb96aa0f2c8a88dfe8cf3167c52a45e982ca043a2f2c39106490a5e2f485e509c907660f2802703b20a5c34e454f8a9e064a323cf77221113762f68192859f02b426e42a783260a9c16785ec8b1b19e42c686468d3b13ac0b5469b828205aa345c1c31fb9199e117909e8ccb3a0c11d8d728a5b14b475e42338466374a330c0c90055196e203843281bf037c0c144638bc2118a329c6570cc6164a324c54521c118be0fd837c8c3b04a40b546118c6218bc78f419189f600f40c84319852243320c6c3190319063e2e9818e8c1337d478c82251cdd17c62b585928b4b021429f452d847635f228cc23b1d7d145616782108a130eec4a4429d853a076a283c2eb0a7914160ae819289df09fc3418608896f1a1c17543cb96aa08ec1118e7a84c30ee41e5895e848b32341988eb2831f063c1308244896703e40b544af8c9218746a744ad85223d22255c4fd227112a610d8704893f016c02b816a88f313e47ff444f844e304a1f6c07902d50d5e30782af06ad0f9e11d8690817f02fc34543bf817e14b21c8c0bf0a290de605f84b2816f02fc05b4369817e1b8a1b2c0bf18b10d7605f916a862302fc2d24307817e46ea182c0bf0c210bf605f86aa85d702fc7e042cf817e409a067c0bf019d0a9605f84ee840302fc7d141c9817e3cfa0cbc0bf1e6d031605f80c4832702fc333416b817e05aa0adc1150c1e056a0c6c5c70c1105a605f852d0649059e8398518824b))))) (q (q (q (ReplayFast.packedGroup 6 0x14fa27ec39d043e35c463884fd1b8206f4377891e89fb370463881bd03061b3c350871109fa39641a18aad1cc913f66e084fd214e39ea1cece7f1c9e370427b839d1cb240242078e7318e239f42c58033037a18c41bf8f68873b31c473d8dc1037a179c1ce45eb867a39ea2f3c00f070a0dbc67d8e7d0e8e39aa2dec45500f9127e24f86ac87ef212436a431d9e160fdc18e45a78c7e18ec18387ec85870b0c24d864b08263f548004461900e11822c6c5010dad150625284a314cd13a66fc82f289bb384c6cf82251c0d028e05186fc89b73ddc33b9052895f41142f5443b87263cec21d425984e60962240c4810cea44f2240c96d0ce225ba045c03b0d4a022a23ec4fb030a1b343be85bd2136165c73644779dba3b2c1b98eda88d70e1441f43c18a220d141e042278c0e164429f4161844e438a03bc16100ed115e20f841b0d6a127422b83f30f4111863ff8dcc8147028c42540c5883e1a6c27480c487eb2fe40078c6e872720b41c9429d8756058e03d83f502c501e603c81630aa20a7222dc6c51f3d10be8788f4487f305ec02f802a87eb11841b1435f814e2032168c27104a63f4432b85a70dbe0b42110c221043a08dc63840d786be120406b435f93de1a744f44329870a055215bccbb186a089463342af9432167c517412988b60d7a08ec60509b5044e6378c3b044a331a06bc8c708fa282a05fc541017d027604e891e817f2304500847713d1028e25888470df901de0b280d7014101664a181fb121d00de120858d006e1f4c8108687020e09c410891690a2a45842bb805910560d2202cc0370d0e1f4c138858f0a2900de810858d04861a1c01b85931e761484294856b0a6a032c1fa83f901d6041c1a48329003a016430e403784f60f541d6902109861a1c298858d0b0e0cac12180eb020e03b407382710bba1484294858f068a00dc20a80bf00ee0ffc0b3811d01a6044c3718fcf0d5a028c094411d8aa60d7c07441138d56331203bc3f30bc2137201bc0ed020e03ac15480d904ba090c2368405093a44242f081930e4e139c03b846b104a10bc0898fcf006e07940e3811d095e0abc3d282b6855f238c53d8a2d02da0aba15bc78f0ce6450c15b88e8895f1a9c4f788b913d219ac15b411d9792047484284fb098e06f42578691044a179a03bc45b06c201dc0cb442f88d610bc3ee458d8d0e163479d85210ec60d222c6c2430c8e0afc2c646478a620d64343824304e2163c294852107b2107c20d86b5146a1274272864707e6050a375cda1185e06c462246478a4214a43e6849d0ede1baa2f3c77f17f112be64e8c9706ee2ff21fbc02307ee1e6212dcff30c8d066e0cd904483df12bc12d41d999c234ec11d8cce8357403c2f381ee814706ac009801f0146076440448059d1a089471f47b79a8633dc1128ce487430e8440247b5894212942538a84838307043da47af8d4607dc35387af087a26023d2c78f087a28a446f86b714d914ae3028ffc876b32ec0568d3a87430e841da846f14090f6e29587a5113d059e1ed816711c6242423a88fe890311ec24088c08f4b11f44b847a383ee260a36ec49d0dba1e92330c6f506911956350800b00c915ee10c8e808abb41a411543db87b620ba2a6c6550ab9069602b81a48037090c00d417f82fe198218dc4d90635050e2a687a2827f04fc0a1455d8cbe1d9a12ac52509c908ce79887c0829b0534084422d858e15740f841a3a0ce068c3318254845715ec422822b0466353a115c22d045635722bdc57b0f6e372c11c8d4c9097241c23b8aa290930d141d541b59fba06d2423c47d08de2402422c22f045208c46c14519881e0442035c51900d6454c6ad482fa2da20ba421c09100de01b40cb45419086150228ccd7f0a323742421c46f08fa22fa0c0c42b03020f2a420c0b501622fdc5fa823b181120f644c889d087a225a309cf271866184a1d9c3c707662a1a0d2c1e9034920ee05283a8835b0f240d6483993c207ec4bd47ff9aee08ec75747df8fbe3762090c1210ffd20de0e88820906b318c72b83311cc120ce19190b89053174c4df47c583861b5a26ac7c5123207ec4ba43ff882a20a41ff4323a01a1352053cb570146029c1914533815a307226ac5330a3a1354895461f8486187a418cc9f044a3182417ca7b08ee2a92416c1b7036230d23e7d0cd0f9d20ae1df86f49053460420f406180c200aa413ca4d219916764a8859d1295208616381ec903707f440d47c793d607ec4be473b8f8e24e2062c0c50e75206e45681f7113520664c181fb140d204e0fe81f713612046047861e901f022444e480da01a01f461947e5806a00fc6054533a01a147429991b303d90eee1dd83c50fc9202e0f7853303da198c32f82c70192464a404c2c703e1146e19e83371ca1093e28d824e8c2706a40d28cb900ae0eaa050c0a10c250e5e6138396900f08d411b8d8c84b7373472582251d5d03f607e825a900b0ed45054221987a088461448038caa12fa400cda90b9e37aa3f3c7e71002088460848019cf608746ff47e79d7e39341128dd08f9320043e4452d8fce14b2400c3c715b51f9e3f38dfb0472355a3ffc5e108d51ff600f90a28a0b0efc0b58169014200aa030c4eb00c10a5e14b8fd087db01d41f640cd86420c8c26f91028153007c05480cc872f0e5c0b543658cfe090c28283648d83) (q (ReplayFast.packedGroup 6 0x18e5db800f010a1a9c414835920420ad48d781a104ba231434384c3012621fc06880b7019e24944e589f10772018a067c66b087e17f43c69095123a26f40c78978816f270c4ff914713f1025e4638a0b125e270c4ff816d0ce610f41a9818f075a3dc44c340798d4e097446286870b62401c361828d229a15942bc857709861ed44148079118e282c4fc89ff02da1d2203cc66b0bf21e3484a811880eb0d6481082b5235e02140078687176e01e41d6858f016e025c0f081c700ea033a04bc0b700f20eb41ac9021056a46bc042800f118a2edc04983d701a2046404b892f03ee261a08cc97903ee247204bc6a70cd60b1430780971246248448d88911216129c32685d30ae21d2a04bc06303ee25fa031c1f7114225f4031809702da0224802864c81a3247c0fb897a819f1f6433c40b780f206841a38036813b157c0f0407986b2408415a91af001e23143438bb70486164c7b886531e7641bc2ba85730ed201e426185290a6a02740f080952266152c011820d0dba035c23486e30231027603c86870b2615cc79d8f7120420ad40f080952022007407d866080f32edc46286870b261da479d8f7120420ad400781e1202203ec496843b0139003e8d780850d0e033c2c786c3118a003c1a385010a7a12dc03c83cd201240845db820f0856231404283cb051e0ad40d281bd059d01e606790b5001f06845db80cf001e041c04288c52042090c04d8079068a3c9c25780c7016e15a41f681e0816f007404a407983421a1c067858f010a1b0c01b9021001e06840838079176e1a1c067858f010a1b0c4628243018e02dc1ee905f0912101421980d1096e0ad431240d18a7a17b40c982b51f6902de05283ab02d60e5c03d841508be0d8a04dc043028a177203cc1a10d0e033c2c780850d86231401b828c801f021434380cf0b1e40845db800f016e083c8b4829105d63fec153400f819e163c0078345118a0214063828d176e3c9c25785110d0e40847fd829521460e442f680790536189408f86e8801f021434380cf0b1e1b0c35c80850d0e033c2c786c3075a23148108bb70342161c01b828d018e003c04d85b3129e07dc15a835913421e4c049867881371a1c4a8835903ee268c0498456801f04e422d800f06ce088c01f8e0305e2026c38480d10d1a058c7fd872682c7064c0b1841d093e46c41c68800819f1a1c2c9824303b614a42b9857520de3cec7b8824f05160984330801d0692033c08490011ede0252130c24f0d0e164c12181db0a5214d42d185a10ac62edc462876920de3cec209840d1f8a119c130907b02cd098637183fd0cb1093e0ed85290d0e2edc2c99021049e098415a876d209a3d62130c6870b26090c2b58409224202d4215424f83b600dc0d041db976e231434385930ed215d479d808520420a3429e90070a02076c09a917302d20a7c149824f04c21f7c15b833d0c11093e1c986eb06720c3a0edc8c5010a1a1c2c98bb70ed23cec810824f22e60a7c21d81da849f2edc46280852042076c5db88c50d0e164c3b486531ee20214496830f205a07dc4d0899b1339076e15a81a588ba247a03ac32b07ba2edc46280850342078406381a5104e41143b981db00ea03a41bc41a58656031c14683dd049a144c7e7849f034a184c79383ed0ab2117c127829c84ab14bc12a446f806600f460e4443933e07dc4a6439d9f0217da1b3cc2306ce02b466943679aba308c1b38d8d201202d46cc436798460d9c19e8d9a86cf308c0de8afc837f06fc863405b8432026202bcf6d00ae016c34d4121802a01cc09043358cba3faa194c04310850536121808d1021046e121811b10220532193c32712e211d44ab432788de11c216bcc81044a3172128c65704961452014c68304e600a20f8c251038906260e1858c819b13ec0198231037e062204ccc71001e02d4739400f83e238346e081b11cfe003c3638443212639648048cfa801f0b5c735800f1b8239fc27b81f11c1a06c479986d30e5e0264732801121620e5472c8e2d0082151c03381cb19f600240068f93068a0df422580cd099a10841f88e7708aa0ca473e42d79cfe0cd467d82d706de402472c42d7866a33ec0f88e0d1b8206c48048e59233217ac638400f9b8239fc27b81f11c1a06c416b8cfb001e424c3658775064e192473543279b8239fc0f88e0d03620b5c67d90930d8e1a340f38e2d2162157c732838d0b9e0c9c63842d798e207c470690091cb239fc02782d71cca0cc41b342d79b8207c470690091cb2110c365877503ce38b473f84f7216239ac0fd82d683e307c467d8335815a31c2193c3371cf507c6638833503e20c9c73243679b8206f40ff432780a237040de8e7f03ff13dc86341f1866a37040de81f1068a0d0c7398e590c1a39fa0f8c05f03fe144c19381f103860e7219ac1ff06560cd473284fd038607c60d483670a2e07740f844fd866a399402f851306560c9c0ff839d9ea6077441941ff8a2637045b78b6d1c9e0e746b8821f09fa0cac63881bd03061b3c36686cb0e221bdc3708775066a399402f83270bce070c7248f5304ca42e413685d303ca07fc05a86711ce640241e08e7f08b639647358589214e423c31485d48bcf13f463883351cca017c1ce821f0bce35c219ac331066a39648048e728bcf37040de81830d961b8419589e30d5a07940ff8f890b0e) (ReplayFast.packedGroup 6 0x2f9c0088bb5094e129456c8051066e0c3203ac02f05c61294315838b06921d5c3a986d10eee44648728b2900fa05ac03a837883172cd45e38b1506920db488c407f80720ddc01782e300fe2f044ea87390e661b443a88349178e103c58a9119166901fe01c802f094a128400882c300fe4424534818b216a10620c5c4a5094212440c5407f802201fc04ed0710cae182a03fc075005e01fc171809d07ae0e44252842f14da29ac315848903fa2f8459f878b212510be04488fd0ab623ea1c8c48d10063df2161c4a70946129425083910a822a5454183d7152e156c0448a99058623da1c8c0112211089e534818b811223e20b5c3f314d9022e1f987b480730b8c597808b005e0ddc5c4810d00722e4c1c58b9d00fe16f40f040398072128c4ea81cd0e721cc40c58b110da21cfc11282370462424c5af8b7516e606bc064854d02d62e641c885ef044e14fc2c7819287231294250844686ef00bc1bb810c86f3128c25284a114d20fcc537434f87122722116c4a7094a447a017c02f17d101a603484a709460dd43cf8390805f2b740178bb90267129c25284a1066e271a017c133174200445e58add00d204cc5d0808b05c6129c251802f069e1c8c39a875313aa2f8c2048379164500be280802f05c6128c1ba8f7917e22d0c5918401047608b45f14379872210045f8413381160b8c27c803b17d20de45e58133177210bc56e8be3067a28ca099c2e3094a12841978249026510be25384a30a220e5456e8321067a0fb61f98a468117022c1a38ba100760d145dc832b05c604cc384868d085d022e1a3808a86930e2c241408b8656129c252834501162e645618b8500a20c3438c874105df1294250844481170d1417184f30656128c250803b07da0e241a482ef0e1e1d4c0458ba9083a120c1e98bb508aa29ba045c32b00760d2438687750e121a3417184f305de0e241f684a7094a0c3418583390012132c565808b0f5a1e74095862715b210741e98a3688772cfc2008b38885f0ce456e441d894e128c2528a5f07e629821f6c32b05c600ec5198be306921c2434683ed068a2eba1f6c33915a10f365ac874f17110ee65cc83a9866e2b0a1cbc00106190e4625184a106ea12121bcc37111961c74269436d8da21d5a1afc8c9017a15ba1a9c36f02190d3639a88c885c70b8c5a2434989ea441a19cc4a7094a0144198830c85c70b8c5d28adf037a1d7c5f6431b86de0d32171c2e306364024581431b815a2b7a137c52b0c8209ba187c62b0b7d01e603c8fca85d731fc63c838317f501e6195834700f245641758cfd19ae1d7c5fd42eb815a1eca03cc079015a31d48cc8c2a85b73d641d4411b81d6046a167d0d103c1034e069810c858b0e2408642b98cda3fe2111c223152102a623f816f20263e3c09b40238b0a008c05442b38d2e0442157c2430d9109be36c863d0a55067600a826e821b043413d819c854f0bdc024426f804620da0cec19d038a04320cec10d04de0674088826f021a402c66c829d848615a2086c26f001e0a9c162901b1e621724086876b0fe50436153800f05aa195c13785c91e620a742f78a2b05720acc2cf82af1fd6043434a84d902310b1668c82a7854e003c14e826f04e23cc48d782af05660ae42cf8a2a857307f453f42b383fa27aa157c1fd14310a9e14e826f235e09c4798895d126624f42cf8920853f03b4088429d810a256c0fe800f14f90a4e1af83dc84df003c14987bd12b246bc53f87c704de29dc14e856711c909be83a8d191f6629f413782b5055d0a7614e808514f90a7623f866f056205b42d986ef056a28bc307811514a21ada149c1fb052646bc4d5429383f607f448987c70526159c45342938526264414dc2b50ddd0a4e53989a520ea34644d4826f0b3e2622147c38508a50a3600787d0848b06bc0fe8442831f063c781836d1e35038e12280e3066e0cbc64140e381c63aa2145c28b1aee0a348048d7d016a3052146cccb182a353c6c091ab051a02bc6be428d9a9e06f41458d77068e1b2c3ba86c70e2a36046a784f7051a35e40088f4f1af50a3636786a11a9e00e43dc8d7e851730546a781bd0ebe35fa142c5010a220d0c29d425f800a097a130d16507c5083e27d823b041d097e86090a4814302841d241618c5a0582128c3951f15093e21e84b482c30a140b040c580e61154857855309ce03120b0c2b302c108b605e842e81830b6c060403188de355c0188c34831713dc39c86d10315083e01e8191213e19543674091943602420edc033037a061a0e6d10b1e8906d6367803d0476364a067c4e7019d063e1bd846a80eb19ec03a416b8cc609420b1c2b90c3104660d781b4819f13b418d40c7848608b205bc1af103501e666b919919f901d630b918880c71ec421e893512c6167c49f400f86b206845db8085001e46bc81082b500f201d4031809781f60d740e64063976e408434388c50342021400791af056a0d6403c807503ba046403f82a904ba025c261828d018e1c9c05b84a500c615940c991270c4902de49281f71301025e3538587012e02dc2b28593075a033c4e588bd13fa205c40a901e819f1a9c3f887a30f6102de3538829019e129405b41198af21c4c0d540cf939622f44fe82c50c1e045412f40b78d4e19ac05b891d137a273c4bc843d031d02de353866b105242543c687af0bf9))) (q (ReplayFast.packedGroup 6 0x3400880bd01860354070812b01e604fc1ea81470296128c250849109362a942ad8aa08297128c250849114dd051e00880e1018604fc18a80d501e6003405e812b173a3d342198ba107160de209fc0f3001a02f406a80110186038409584a70942298c25084a709462a245d0838b09222e72079c00d017a035400880c301c204ac25384a309c60f6424c8ba101e62a2c530855b151904ae58884a7094604ac27183d9027e2374530813109122e7209fc4a70946022447688f117420e2c2ad8b9d091623d2095c4a7094612840958a8917320fcc4818b92825704341ea8003094202244828ba10716156c5ce89090c862dd459782351181038606180d5001a129425080e1044e129c25283d311d6022452f40e18186004406a84a709461294070812b07a61234541412b894612942508a950f6a124c1ea8a69153e28ec54d40e18186004406a80bd173a03840a984a7094a0f4c52f813f029d03ce2468316818702f40088b11001a03cc0958b9d0262030c467412b81e6003409581418946122446a8089147d04ae079800d0942235c0448a4081e7128c25080f320b6124452740f380222e7405e800d0946053c08f8a3f01870e2c5d0401181aa02f425184a10022030c236812b01e60c5c52740f388da3d34001834101e504ae0088f4d094e128c252814f023e04ac1a083d3097e422c541412b8006128c2528a4b080e29c47bd40f38cb6038623684a3094a128418b8a94818702f4001840d00062c8420380e0802300341a38010813b240c5d74039807204cc38c834d17bd004600185030946129420682fb080e005c00c809d01e62abc5908b19163a004458585a307de084433b8f471495004625384a3018643d4349873316261c840088b1506ea232a079c13101c32f9c4818be0813b000c2068503094e128c25284a111a2235c46988d5013a0c7c008846281ab02f421282c9005a000c062c903080e0b9205ec0570006104c5ce800d17420e2c086408f88262e12006c003001a2b8c047841315cd023e57b84a50942023c22287410e1e1e04572408f82d62bda02bc411000500be2cd80c302e500360068af70e1e1d0425284a100ae1112006caf7001a2bec0178ae7007e015c176838515fd015e017816b15cd00be00184a7081a101c57d8af511921ccc390802f15da113457f402f95ee02f4180400d9556003457384a509422bdc19e84450e821c3c85384f515fd00362068003805e015c57f800d00060b8c0478af508022bdc57d80c515da02f60088aeb02662aaa047c02f00ae023c57182e309460734572408f801a42d40014057800640240064039894e12943ac400d801a023c05e803505c600e4171805717cd023e0178ae705c62e840068b9d018a2e2431584a30942023c243812b02920352047c2e3174200345ce80c5171200bc57380bd0eae1b4406a8149028a023a06ac00d083d02f605e8ac2818b0dcc1e840bd801a02f456c405780ae2fa205ecadd05c6015c0208ab2811f1cac597405789f2015a03ac3850219015e1c284e9090500ae56c838515b900360c58b2f0056000c03a8f6d05c6062c5cc805716222e8425384a3094a128411d91190d8e1b3c38a8fbb0e862b0c3d48445001a0cdc5c283c11712151416e408d80e601c41e64057880a0b8c0c58ba11726165c4ea872f0f06015c5ba87a7165d015e03a818b00ae2c441718b9313aa1ccc39081dd16b21d3c3a38b8880af0b8c0c58b9313aa1ce435980bd00ae1ea4561405783160b8c11d8b2e8057062c1718ba109e601d4251814702962c445ba862d047200ac5c980f31e8900ae0c582e300ea052c5ba814716222e8411c812b01c22d640b08b5f011e023410181410006031406a8b8900561d3c02b83bf0e3e2d345c2868f0459038611c862d094e128c597803d1eb60be436386cf0d9a2e4c38a8fbb0efa16f407087a717120034267418b80ea000c17181f515aa00d41798b1d03160b0c519847917be1c2422a868d1f260ce41ca8bb085870cc41618bb085e72b5401a8be900fe1d1c5e142e7806a00fc55742e186560cf41978ac7072a1444094816885870e541e08129077d07d6171803915ba0d4c17184f903ea00e4563807500062b2c3a383950a9e3e4a0fac4a7094a128419784450e7a1d04346870f072d062e5f48b1d178600fc03f4075805e01d45734039894a128401c416b867a2aaa03fc31b0e3a43b203ac02f15ee00bc17184a509422aac01cd043067a0922001c03905c6000c212807500fe0b9203ac03900061004212400380720b8c17f802f06020cb400182e5080a00b41f3807507bd000e25189d5000607341738747005901d619e82c880730b8c17f83af007210941c284830ea61c3c255832c807300bc18085011e7a0cac25384a509420d0c16483df138e0b82017c02f05c60bfc03a83af065a00e417283490eae1d4c3aa86d10eee1e1c1aa90e5061e07d41a584ad073101d601782e305fe0b242798075084a00ec1c482f30e1e1d0425284a1088a0cf41ef40758072100417240398072109403a83af00ff103c0168795065901d61c589cc807300ec1a7402f805e0b1403f8039005e0b8c200840900ea2c14590862b06921d5c3a987550da21ddc3c3835521ca16fc1458b09095a2c2a03ac2e3005e0ddc01c807f080210240c583e500ea10ec88c86c70d1a) (q (ReplayFast.packedGroup 6 0x46dc21b846d0e16020402e80d1085600d409c405da20200f402e40818102036c4eb808b01a9036e1e5820b02710206880805d01021254627822281ab22ec45088bf205222d2062c41506220ffa006c345001a0684194800d0a3e04f414a8169073603a2006c3450a3e003484083d72309003628f824304c20f741cd85272012068430285cd0402107c20d85e123720032061c3bd04a1027604e8c0106662ffa04ec33f066e3482002c32522ce040c002408f90760b6a046c40f08261912045c97b13ca276431a89dc8107425c216408198c6146c41a405d9b16017419e83371b0901fe3a3811080eb03ac194407180664682034c18f08ed017660b832f1831015e1c4815480770d0c3bc402f9eae0e3a015c24b03e100663f48212800300047d0401180024252006c69b0939001634d8f6c800713fc18384e48003000c0008005001a0b240088be717d204341b78bc3078242c41678f6c80230434002838517d1000600280011761000e00280031732140c0028001001a2ec4164805717310016001802b0c0a00bc28884ff000a0064008803f094a12841968ab3068a0cf429e805d088a06bc02590c90e8900ae6888018800b0064002802b157e08bc017800307be129425081bb03061b3c3a184470bde068401d402b805e0014288800309fe0f7c1a28019002200fc302853d035e2b740aa8afd00fe00ac1708aca800b004419e800480bb00bc00c8011007e0cb45a183c100fe2cd2017c001158e000400c8011007e1294250833d088a1d0438782f109ea2ee2008c019000200340018011170a140c79e832b080e0272008c0110006109400c80d902221814016c00f0075004600c800d0006140c02b80110656031200cc001001a000c00c802f005a2c44589850300af0d0479e402f803200bc006824300ae017409e83bf01c9017600c800d1ede015e006800300da01cc03784b301d20edc2058057081a02345c980f316bd015e25184a50942119482f8a94805f000404780028033000c00c840b0032000c201802d005e015c59183d300322c841c2841c80af00bc591800116261cb400c808b00022c4c01684a509420e5418a8b1506de29a2017caaf067a00bc00c84a709460fb40008b13005a0e5458a8b2308a21c7418d402f80022c4c01684a7094a29141ca8b15147a0dbc5914019805e2c641738aaf067a006201dc4ff0a2243ba017c03b06560cf45688001001a000c5638057003a01cc03890a315962ae47a3874f076e1c8c0178aba80af00045638511048600342b48f6f00ba007c021813d0a0900ee01d8005894a12840024019894a128400c403b894a128459c8ab3006a0cf400cc4450946129439e87410e5e1c3c1f484c905e100161248780800300045f4813315b900060028001173204cc561400189ea01d400c8001000600ec17382f10e121a3419c8ad108062b6201dc0030822102c5f0403989ee00cc0d98186803300141dc8331065e2b52008c0030a063cf400640058006000420380688003003400183e5000a000428184131e7a2c74195803915a9000600280011731001600084a509420014398873f00220ea42224011801a402409983de800b000400184a70946129446483eb07d2002c26683130e321d041778337000a104c5614005801a2c44804802c8003129c25184a500220cbc00083eb07d2001406a4001894e129439887350d1e1c3c185830d098a0002008c0110e121a3401d40118946129406183eb07d2001426482f106622b52006c01100ae00640408083001a2c7446480c38e621a3c01dc33915a90036041801901020034008803b094e128c252832f01860fac1f480d5801613242b6830c8187004400c8081065e003401d84a7094a1cc439a868f0e1e04b418540838032020400180d5080601a65ef813315a10066034812b01aa006425d83950252036c1df83450bc902065d8801100ae2c4c04080690032003404183d31772240c1c4841d175d020e00c806901aa12ec0068f7b02810206095806901aa0b8400840198102030c00c800c8103043404080890019020600680110942030c4718389094e23bc3e584a511f2020402b806900760b64041813107c6038418a845516462f8c5dc835f00a22b72098c00d00220e241b880c30942129c477806907aa051c46b4081827e030c25080810262238a09fc00d058a0042098c057001a2c8c0988bf08187015c25184a10186020418b8a6e8187030c09f849100d2004400684a3094229bc52783710712051e5e5839517720cbc5f4413f89221cb425084a3094a2a540018403221104ae070810c8187129c25184a115121244061402f8e6a00ba079cf2f005d0386008800d06e20e245e5405780ae0356040810c8187020425384a114c50206008800d07120e1c5f84069801a004416282fe8033128c2508a6f011223fa008c0690102000c061850300d200441958407081a1de400a801901aa03841b1867703c20d842bb88270a263f64343830681ab180c2ff85c3077a1f5c27286770a260352070c0110656030c3bc80150006140c206840700d214dc1fd851306c619dc06ac82703c101a6061800d00d202b456540698006104c034840d01aa2c82034c003094e1034203806917c22324399872106a22fc206ac3750219030e00680ad158502f627f85910392141a008c0111742) (ReplayFast.packedGroup 6 0x32646ec810703b61b1c79981e50a22090c0cf84e503d2150c0e58e32826b04d412e8dd9029e050c6ec81350376053c08381850d9a1bdc12e8109038a42e411e8264829f08c4117822904323b7c6c38eab153a394a0a1c1a10fa104d6743827b026904fe0e18e1506561bfa09ace87021206a470a8dd91932005c7ce86ff0656047600785a480e707940e8807302a638ca084cdd91d863b7427b8c99006606f402881db0d9e1a840844119847a091c2278e52821304d4032410789ee3b7207ac0f50a32041c1c183811d4d041e684837f1a0d03d609f85191d3d01e628980e9023201e2069c0151e21029600a8e9e80f702440f1407780ba0a32037c0170221009626f802506b6118a034c33f066e3a4200bc605001e13fc00b827b22bd005e0b180170c0a003c121818304f6158200bc00f221a005c2e28162802f181400b82c1200d005e00b806f1f89005e27f86050b961e5c03b8017001e01ec0ef809100d101ee27f86050b9601dc00b800f048609bc0ee86410c7a09d412a807b031e04747c9407b9e6a155203bc01700de003c121860509fe01ec13a8255054e172c3cb81e103c6075c32084eb00d20d0c32d8142802f13fc302800f0d164114037824300ee005c15382f70f363fec7e2814f09661494286815122ea09bc0b481de80ef01bc0528109048613fc0af816501ea03ec275807307ee15fc0a78343068e01da052c06f09fe090c03d852502123fec7e280f5029e0d0c1a38f35011d01ee007826f03c501be27f8605001e1a2c1218107082605840528283032e15a4037807b01a5058e007860504f63ff20b0c41301d60ca40b0403d807a35420a3c4ff2369050663f810d0282005463a87b306de2fec63b8073055d050663c8c7f06fe0dec63e840d18e901a62af83e100d104f688981d9047614ca098c513038614041a387eb082610240988247027904c60bd86870be104be28083430261000e0018603028101a61dd8068824f0cdc26886a881cb13dc072919e82170804105810b12da058c0be81f50882253421e896101f6051c4ba81f104e224e4495859f0b66250c09389670ed63f5a093c1270c42188c0978823062a157a105c16302fa051c4ba820104e224e4495859f056a250a100c10b12da058c0be81f5087a18544b041f5828e25d4085896d03e2058c0be81f504ba24ac2d9835720ae250a0fac10b12da051c4ba81f102c605f42fd892a83e3046c44d416392b2051c4ba810b12da05c43b581770eba3e3421c889b0c9a250c15a86ba828f0afc35d82c11136042c240892b028e058c4b689590bb2045466f894282c70aac0b18942828f0b0444d810b090225b4247895912ce045c2ec82a91f61042e82d889b1f661a240b682a9057e0ad44ba892b128602140be859f127209c407c84bf021611b406c81468393176c2d7406980d204320dcca1b1ede078a031c17d00c61a8a0d9c23d1e4d05ae0b6808902d505467ac83f6823f11b482f81a708da00d408f80eb02a106ae08f905c834f46bc1ed846d20bd068e1388d18832710f47688fdf049d046e15e811a831f139c39383bc8317004c0d140c182ea030200ec0250039033e2f180ce80e30104038412180b6201200ec01d0241060e27f85a682fb060c4bb817d12de416c007889d12e61a9c158866d02fa25bc82d889d02da1a24305895b12d2156c40786ec830705f43cb896e82fb003c119894512b612c4007817d113a045424085d905561a9a0bec3590f821a9c1ac897302fa0b044bb8f31128a183c156817112b611ec4fb417d878a256a0bbc66f225d05ce27d84f71e3d05ae2ad82b882d3077415140bd8b1e02f20b0c1e10abe034a0aeca5b03f6268a0a9c1771d95053e1ce841682971bc46d140a1848602820a3c60f0e06008203bc3a3074a16842d18076828313fc074413f8fde3a8209ec427034d001e0dc85f3047e09a437986f90dca1a8400388548267017c07840cd89f608c42f990990199027e04f90b682631444074412da0d6296206dcc7b021a036c7458ea522f60dbc1c28e9900fe3a8a06dc0db1a0a40248bc40db9d4a005406d8e9c82570b5c615403f80821f9201ec03f007a43ea094c4df09ae03a208ec0fb204502560de9110802b047400783470252140480480e909be3f8c83082fb002a0252094c3470a020bec00a900903c6078409482010b1e09f486f4129853200343e29060823b0d1c2808704806b0c9c4aa803512d5040e3b3819281e708d411b836680b708c402d40e98a7a231429b4091808a0242049d06d0f9d01563158eb8804f01540e2400d8af2090c33f851f0a4e284c0068093031a009c17e855103c1024e28f88c50af2080404982730356154428f8527048615e410085e10e16284c298867f086a0a4a013c5270a3e23142bc81ab02fa10a40e9802681cb427c367800b08b1038619b86a881b70e0c08640d586f6043205ec8c5017903462ec810c818b3ea4769409b9f4a0eea045cf1b0c5a3c72040c43d0971017615a873b0f8213542cf8058806b11ec4b2400d918a003433f82430a3e149c804858f0a62068410086010c0a05742f086c1006a0f74357880d075640940b281df236e026c08e80c5059e43a201ad0090342181422d82430a3e149c2c782010bc205742e686010a6200342f783ad096242041eb90e9065204741b2841f0842)))) (q (q (ReplayFast.packedGroup 6 0xec805867d0cd21bbc154901d04f60214121901b056a011c01380328073090c2a44033810a057441c803300721adc0b7847f025a16cc058815a808f294c33c81fb0336267201dd00b0cfa407413d86ef0762406c15a802902ba20e401980390d6e294c0fd899c807323640fd88a4806728940fd898e805309ec121802799b21522012ce0119ce0e246ef401f9c0233a41c38de08037007c0008007004a104c00d80551d79009675d84130035007e207800080371844045400d80ea078a003c001000a001c00680250826006c06d8f19081e102478a8f0f0b2e009c78b85b70f121b4478c8f1709e637d411881848037062400f801a804b00040028007065600341a18df5196a3bcc02881ff1e2d00360bd8047001a17bc07580290826103c20484bd01ce0bd4289812f02623efc01287db006600d407c80390dcd00960758f6d08260034012810c806700cc0874039a0da027c08681ad06d230842f981671e3900d6289800f0a7100ce00680290bde04c2014c00d004f17bc00d402581ea17cc1da401b8a02144c074400d801a09fc0e1817c801b3efc20784bd01d61024209817b0a02144c3ed80850d4e028c78e90370149001e0008005008e00ec0238409001a03ac2078413000e3efc2f480e7097a090c030801b1c4a3c3c78c8f151de60b7c2cb8025041a136c14882bb02cd009628581750486140411e82970eca06642a180250d321afc05f85b50145006e00685e905a200342098047081203ac207800719de165400d8c79197631246598ca30be61c9419587788037009c0148033066e006a019cef7019a379a00dc01b1c5603346d140299e2603346f940279c1e3a6c0348e910037108c285825f024d001e25e8253004e00ec0038c7900d2006a003c007189238ac7058e1b1c4617cc19b80ee800f00a46598ef11e2639b419b821b000d00a601985f30052319c72e83371a5a233407040339976026439b8ef6805308fc2f9821b04ae12a2013ce2501b63c3c78c8f151cde086c11f8207138211cc459401b9c1e036c74d8e450de23a42006c27b0019004e20784bc801b005c204801b0bde007c142810b067600340098029004e1d9467740299be632cc7118ef102e600cc8cd8028804f009c49284231bce11f477b4027856e466c0138dfb1c563bdc0b980330053142c3174027856e009c6dc8de70e52052a013c173044a076c7058e5d0d8e1a3407040139bea38947798f19196a3c5c7878173009e00e428580330b2e1b1c366837d01821df40f281e70a8a155c2dc8e391dfe0c64304400d8036102400f82850676042c30385ef0a02003400b84ed024a009c2d781d50c36004c6fa860908fa3c62009c409081e1a0401a8e27196e034c0098ef4804f03242a6840f011a043408f8f1b1e2a1efc2ad8962803f011c2988778803714040068409008e04bc218800f0486003400b8303056a0afc15e8fa50d2a006c26a8b6b0fa2016430486b71079006e405819d038e03f43fa80630c11003628786010ca614e2002c001000a00341c940138e6e39c2006c1c10a0202140988fe2801703ac03d40098d021dec3f54005800a00041c981af084e02143f54005800a06f40d781c10726307400b8fcf197608f4123911909c2319a002c1af1aae07041c98031002e3f3c6fd823d048e05e46dc4001801e0424002832b0002326428880090cca37647ce800b0dfe3852005c1091db2000428880090cca3b7c64c8dd9037a05f42f98e871f3a00cc0c386c70dca3ccc09a805f1e4e3e5411e81191ca6361c85480ed01720f241fc807303d5002609a8009001a4112004c5ef0212001409a824300121bd400580ed001a067400d80cf0a4500362f78dd9000204240068e8704e63c9a006c109000232640de80051dba13dc01981870d9a1bdc36786a10656215470a81b304d5002e21080051db23b741958c991b0e37640de84f722621b3c3a184488013042464c805f026a004c00f8821015a344c0ee86ba800b04240008c99026a07942888323014e073c00284f109b213fc76f8dd9006606f40ed86c70da6003c29f85ef0bbe002428e83251c2a012c0ca823d042a05647294009800204242888135000a003c29f84ff00521f0a002c53b001a03a2001c0ed02fd00060008e87038604d40848511208a00248b381f30646073c0018e151932013c0f281af002e3e746ec81db0d8e1b4c0ca823d0d9a1df476f8edd22ae16b4729830f1db602b40028d12801332640008e87002e3e7409f8dd8800704d40008e870386385400b8f9d1bb2042464c81db0d9e1a84822851106420cac3834001821204d464c81af03ca090c5c6825d1bb2041c01981db0d8e1b3437286f7001240340e98003004e0cac12a8edd1db202b405980ab0b2a06fc689800b009a0774755822904ca09b426385d30be617d42c48edf0b46394c1048289050e0002001c135001240340e881d3074e160c0848c9904ba07146ec810703b61b1c39785110486108418a80031dbe050c1fc80b901be03240658e531dae16641f8844b0ab1037e12e81c5026a002480681d10212050c1fc80b91bb21444121858303a60c540018edf046206bc06f8d868287097414f4009821204d464c825d038a376408381db0d8e3ccc0d7851d1fe20cac29780ad037e344c004800b00e6050c06780ed0cce361a0a1c109026a) (q (ReplayFast.packedGroup 6 0x12240368053022e1d3435e91912119019e010879700ce24bc0fe808280cf4074010403b8042416c01081fd1f661e5c80e82b5007500e67d2802080530ad43778036804301a40fd8029004246bc4c34021805200dc08d86ef056a00a401c8069017207ec450897908fe0082014c02908da019c15e82c103560e82033c46d01ae02fc30b9186805300a403391af00d207f449740678052046c034806703fa2242033c0291e6200e403481e5017200840fe891c80433ebc3ae87851f1a1d6c37d81710cea04dc31b80210e023f3404380bb00ce1ac436d40298052402a034c09d007246bc041806900f601dc15a82bd0122175c04a4069807246bc04186ef00f601dc01b8f310122175c08d8094807300e413d808d03fa24a201cc111007224a404685e91efe043c07b81f9053a02ac4c14039807201a466c900a8173287c04e40118c1e00442c48632804b00941c58cda816f02142c080368147125c05184c0816700dc055c19d03a21eaa007c00f028d00ee007803a814f003c86f4079801e01e2052c00f0509028e00785c68143003c184409f801e0eca04ec00f0f91026e00783ba8133003c1814097801e158204ac00f1185024600789d0811f003c4fa408d801e281a045c00f1329020e0078a0e80ff003c4d8407d801e22b203dc00f103901de007881e80e7003c4f54071801e29aa036c00f140501a6007881880bf087404c4047844200ba01ec047042d006e01e8c790036005463a403d821a31fc1d6837f06d60bac63e807f18ed006e63f806900da31f4615801b005e00f4147401b985601b463e81dd18a2006c02f8c8080db01a4088874706a631da034c2e90a120432030c01d0221006e1c2801a80bf005c0a0405d9e6a00da02cc7f90255000e50d8002808f08ac2ae80ed031605fa022c13d076900de01b81f7001e00dc0fd810a807f011450d804720020242019c03703ee07ec08580330ca100f60a08237190100de007803d00663ecc409803305a6195c3e891af09aa0b3412e811b010a1f0401e81fd016e00dc8b185fb0246009c21e89ad01f61dc402f403d806602140be803d122a003c08583cf0fa20b3408d91af04ba223c32784d4807b3ecc019c28d001e00cc15e82bf056a135401bc0850f8216cc13181fd03ee02dc4ca859f131a05b40fb81fd010a1f043358271020a34644d6881308fe064a019c033001e042c15e80608067003c04282bf056a017426a827100b2042c68c8a7316d500c613d8614804700fc038803c803b0024075814c801309ec19481dd21d23db40048017006600dc504839f008a3ea42808015080201b4050803103da008c1208521003a130c24e40238fa20b2c15a809b0046448201bc2bf002e018c01b81dd06520ad400b90e91eda01a418182131eb23dfc35681ed09aa1f443e08077085616cc04a4069802e18042774063801e4432019c017065200cc1a180370652002400b803306860d1428881dd21d23db4031809704cd018e08689e3057e0ad47d287d10f9a28d410982a10faa4482019c1dd1eda3ea4013912521460c8c03181250a7e0964019871b0fa1018e120808280c307ec44740318a0201144f180f10d5a3e9c3dd80c70cbe07243f54009865207748748f6d021a018400b806314120e7c0368009008a3ea41a18015065602840348f1b1b2e37dc65b8c5300620392034c3c707fa1a140854009808a1b8c7d48343002a278c05085a90012403c1dd4063802e0ca420f4061802e04340d3905f057e0ad406b8329083e10641cf8f4906ba10ac1268015037a02d40db8da280bf090c18e4055848615f2026c243011d012e1218334808f090c275403b82162484497889102d6247200dc0410c56006a017c04703c600bc01d834719060cac616801719260f9c03a828a808f00bc01d834719060cac6168c7303762bf201dc02f00760054641403b83be009c174804b040600ec649801709fe180c2e080e30a22063201dc02f0096078c6488027185a010417485ef008e31cc303860101c6030c643815906de317c0aa81330075011e02082e9005e06ec87e86cf0e22038c8588046809700bc02581e32012320c50d8c91025230b4086838506de323c6438717215e3d947c180bd19160a2c22581cd1925012e0178015190632441f1810d070a0dbc0ef8c8f190e122403e4047a1da321a017c02f185900ee0d88c42805f00bc6418c8901aa3242017cc91191204341bf8c8f081e1004206828b19161e54649401b805e1e42002cce1180234d40de8005067a2bf4670400599c234d400d8ccf007634ec0028d13008e17bc0978c01013a083a023cd390036333c01d8d3b000a33840c881d90d9a1df40da8d331a2616ec31584011a6d00ee00d803b199d006e68984131a76006c6898005000e34e42798d0b19c208dc0c286cd0efa468c2048d32807703640374033842203fc3fe4027801e00cc013803b03f62444023804b02fa068c33881fb12223cc408d891f129624ec449811505560342025cf31087209cc48f8d190b920f0c2ce4047810a009c01d803303f6244479891af034900ee0fe8033909a213c013894d010a09147988a250066403401d8a5b008e346480d8a530762175c46c404794b227842cf8271142d00ee15f81de806700cc8d78a5a8067009c4a682451e6228940e3811b11b216ac0864027918a) (ReplayFast.packedGroup 5 0x2b467b402b800600ac630402f89fe021403c402b815a33c200ec00d0221004e010800300b6016401d875f01b5003601081af000600740038017038600340f7804708b613740ed8041009e1b3c00986a1067a019200ec01d002e0084001802b0fc202b4089402b835e00840038017000600ac418805702ad00ae0d78021000e005c001810d00560e243af87b6805702b4011c0030fc5006e01782290035005600180db04520864726400d800608dc02f4003800e00ac00b802b0042000c00a8031001a008c0ef81cf209a1a5413c8098804703cc0de802e801b008c01580150019008e00a8022806300ac0018015035e008c0ef81cf04ea4132011c45b0042008c0798461030e00bc14586cf0e22429c035402b8042000c00a8a1b03be073c159803c800700dc0d780210006005400b845b038600ac57e8031046e327c37f8e1880632bf400b845b006200ba015c00300560cac8738281014100ae0d780210006005400b80f308c201ac3af802e800700dc0018015038a044406482a503c5000e01b8015038a144c01a85a30d3e00ac0808003022100d600a81b9007100c637f8e1080530b1c0cb4015802a3dfc15a904c804f021404c401580de005200cc4ff010a00d200ac06103c212b420d4011837a06ec00d400f9e62002e0148085001e0054008800a802b00dc00a901d0236003c4da807f115605ac4d24015810a265c0088993203a00da005c00b1375004e00b87e68023002c007811b116200dc14d8999022a19cc13d82cd055217644d5400f8cfa402c01b400b8236002c457800f00a61d743c2875b00fa19bc01b829b00621bbc45188a905521744008400f80fa00dc04080311151002e0868171006e0f14044817701521d743c2800b001e0a6c4cb400f8ab611fc031400b806e0a6c0454007801e0d1c00581110026005417480070686026c026806700b9005601f81e28017003c1a38017002a0064010800b0a59006600a8017001e0d1c174801d000e01140104015802a007401f4015801e0d1c1a180170042210420481e1194e02d40588bff02ae301c601825b1da6162c2118093013e01c2007c015002e0214007401581ba044401080190c02181c01380dd1f520054036827700e63b4c0344073879610ac19f912080db005401080dd014a060439480f300da1d82034c50100d101b628080a70fd2040a034c7e90419019e00a906c8033028409780dd0a0201a4010801900cd01a609780dd00420314033c181004d018e31c802080a716cc010403b8fee04843fd40398456008601080390076014c04783d300c63462029c03b00e6019c0108689071a028c82f809508da))) (q (q (ReplayFast.packedGroup 3 0x400280030bd2001c00984ff003202da001c01100030014010800d000e0474195800300ea2bf40004003800a04741958017000e0034010800315fa04e2006c021021a000c0de800d002e01d40898157000e0e24418400d802e000c0de813a80030cac001801708b620c401190c7015e0144000834518b500160d78021001a001c002801b002a1d7c00e821d0af500760018e4b045238fa002c01d035e008400681c5000e004c0028043028a077427f8513000643a40a48f6d00963cd40d64005800e000c0178219005600141fa810c800b43f436786a1000e421400180310f7202b405a8cf3010a00b400240318006) (ReplayFast.packedGroup 2 0x9ec00c8009012e03b400380e7001601d40868003184e0002004c0210012005c10f827b01320064007912c80130af400480070092078400d800d0c3d006e13d8018801700a4005401983ca00da00ac1e50065004e0f28304800300045e440119e4a002a006c1d10015001666c800a80070004012801e8003)) (q (ReplayFast.packedGroup 1 0x40e28003000e03b4000900b0026001402a40078006009c0038f7f19dd001e00180ed0002005410285e91f7e015416a80110165000e088800184fe) (ReplayFast.packedGroup 0 0xe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22126 : (runProg 6 (evenMask 217) (s22126,get4 s22126 0) p22126).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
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
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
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
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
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
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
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
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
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
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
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
  intro h8 h24 h68 h72 h76 h82 h86 h88 h90 h96 h102 h106 h108 h116 h118
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s22126 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4356,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1235,(R Z5577 u90 90),Z1235,Z1235⟩,⟨(R u106 Z2167 106),(R Z6724 u68 68),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u116 Z3106 116),(R (R Z7288 u82 82) u118 118),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u8 Z249 8),Z4700,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u76 Z1440 76),(R Z5816 u102 102),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2368,(R Z6828 u68 68),Z2368,Z2368⟩,⟨(R u127 Z3296 127),Z7633,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z555 79),Z5185,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1771,(R Z6096 u118 118),Z1771,Z1771⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6975,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3596,Z7799,Z3596,Z3596⟩⟩,⟨⟨Z878,(R Z5425 u90 90),Z878,Z878⟩,⟨Z1939,Z6519,Z1939,Z1939⟩,⟨(R u127 Z2850 127),(R Z7126 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4412 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1295,(R Z5663 u102 102),Z1295,Z1295⟩,⟨Z2189,(R (R Z6746 u68 68) u118 118),Z2189,Z2189⟩,⟨(R u127 Z3165 127),(R Z7375 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z5088 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1495 u95 95),Z5863,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6848 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3357,(R Z7671 u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5226 u90 90) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1812,Z6155,Z1812,Z1812⟩,⟨(R u116 Z2679 116),Z7002,(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3665⟩,⟨⟨Z951,Z5471,Z951,Z951⟩,⟨Z2019,(R Z6563 u118 118),Z2019,Z2019⟩,⟨(R u113 Z2946 113),(R Z7178 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4508,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1362,(R Z5757 u102 102),Z1362,Z1362⟩,⟨Z2259,(R Z6767 u68 68),Z2259,Z2259⟩,⟨Z3216,Z7569,Z3216,Z3216⟩⟩,⟨⟨(R u1 Z424 1),(R Z5111 u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u96 Z1542 96),(R Z5988 u68 68),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R Z2504 u80 80),(R (R (R Z6876 u68 68) u108 108) u118 118),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3462,Z7733,Z3462,Z3462⟩⟩,⟨⟨Z706,Z5254,Z706,Z706⟩,⟨Z1845,(R Z6220 u82 82),Z1845,Z1845⟩,⟨(R u116 Z2699 116),(R (R Z7029 u108 108) u118 118),(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3729⟩,⟨⟨(R u24 Z987 24),(R Z5517 u90 90),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u8 Z2043 8),Z6607,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R Z2991 u42 42),(R Z7226 u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z4152⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4616 u102 102),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1403,(R Z5791 u102 102),Z1403,Z1403⟩,⟨Z2341,(R Z6808 u68 68),Z2341,Z2341⟩,⟨(R u127 Z3255 127),(R Z7600 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z5160 u102 102),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6028 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2531 113),(R Z6910 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3547,(R Z7757 u118 118),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z748 79),Z5300,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1920 u102 102),Z6412,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2778 u22 22),Z7076,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3761⟩,⟨⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z5548 u90 90),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨(R (R Z2080 u72 72) u102 102),Z6659,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u127 Z3051 127),(R (R Z7255 u82 82) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4216⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4364,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1260,(R Z5582 u90 90),Z1260,Z1260⟩,⟨(R u106 Z2171 106),(R Z6730 u68 68),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3120 u108 108),Z7323,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u8 Z262 8),Z4724,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1454,Z5828,Z1454,Z1454⟩,⟨(R u106 Z2375 106),(R Z6832 u68 68),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z7646,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108),Z5189,(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108)⟩,⟨Z1785,Z6111,Z1785,Z1785⟩,⟨(R u49 Z2608 49),(R Z6980 u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3632,(R (R Z7810 u108 108) u118 118),Z3632,Z3632⟩⟩,⟨⟨Z888,(R Z5434 u102 102),Z888,Z888⟩,⟨Z1943,Z6539,Z1943,Z1943⟩,⟨(R u24 Z2863 24),Z7131,(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4424,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1299,(R Z5674 u102 102),Z1299,Z1299⟩,⟨Z2199,(R (R Z6751 u68 68) u82 82),Z2199,Z2199⟩,⟨Z3186,(R Z7381 u118 118),Z3186,Z3186⟩⟩,⟨⟨(R Z349 u72 72),Z5096,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1500,Z5902,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6855 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3395,Z7688,Z3395,Z3395⟩⟩,⟨⟨Z669,(R Z5231 u90 90),Z669,Z669⟩,⟨Z1817,(R Z6175 u82 82),Z1817,Z1817⟩,⟨(R u116 Z2685 116),Z7010,(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3688⟩,⟨⟨Z966,(R Z5479 u102 102),Z966,Z966⟩,⟨Z2028,Z6571,Z2028,Z2028⟩,⟨(R u113 Z2955 113),(R Z7187 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3882⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4572,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1370,Z5764,Z1370,Z1370⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z6772 u68 68),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R Z3227 u118 118),Z7577,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u65 Z440 65),(R Z5129 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5996 u68 68),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2511 49),(R Z6884 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3489,Z7740,Z3489,Z3489⟩⟩,⟨⟨Z716,Z5269,Z716,Z716⟩,⟨(R (R Z1866 u68 68) u108 108),Z6244,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u49 Z2719 49),(R Z7036 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3735⟩,⟨⟨(R Z1044 u22 22),(R Z5524 u90 90),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2047,Z6616,Z2047,Z2047⟩,⟨(R u106 Z3005 106),(R Z7232 u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z4172⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4636,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1418 u12 12),(R Z5803 u102 102),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2345,(R Z6812 u68 68),Z2345,Z2345⟩,⟨Z3264,Z7608,Z3264,Z3264⟩⟩,⟨⟨(R u76 Z496 76),(R Z5164 u102 102),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1712,Z6064,Z1712,Z1712⟩,⟨(R u113 Z2535 113),(R (R Z6915 u82 82) u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3560,(R Z7768 u118 118),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z755 79),Z5305,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1926,(R Z6432 u108 108),Z1926,Z1926⟩,⟨(R u63 Z2814 63),Z7099,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3765⟩,⟨⟨Z1167,(R (R Z5555 u90 90) u102 102),Z1167,Z1167⟩,⟨(R Z2104 u42 42),(R (R Z6683 u108 108) u118 118),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3062 127),(R (R Z7260 u82 82) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4388 u90 90) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1285 u90 90),(R Z5586 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u106 Z2181 106),(R Z6735 u68 68),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3140 63),Z7343,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z5059 u90 90),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1478,Z5833,Z1478,Z1478⟩,⟨(R u106 Z2381 106),(R (R Z6837 u68 68) u118 118),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3323,Z7653,Z3323,Z3323⟩⟩,⟨⟨(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108),Z5212,(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108)⟩,⟨Z1789,Z6131,Z1789,Z1789⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6993,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3639,Z7819,Z3639,Z3639⟩⟩,⟨⟨Z927,(R Z5445 u102 102),Z927,Z927⟩,⟨Z2001,Z6544,Z2001,Z2001⟩,⟨(R u116 Z2902 116),(R Z7140 u108 108),(R u116 Z2902 116),(R u116 Z2902 116)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4460,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1303,(R Z5678 u102 102),Z1303,Z1303⟩,⟨(R Z2236 u108 108),(R (R Z6755 u68 68) u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3197,Z7428,Z3197,Z3197⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z5101,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1519,(R Z5960 u68 68),Z1519,Z1519⟩,⟨Z2454,(R Z6862 u68 68),Z2454,Z2454⟩,⟨Z3418,Z7698,Z3418,Z3418⟩⟩,⟨⟨Z689,Z5237,Z689,Z689⟩,⟨Z1822,(R Z6196 u82 82),Z1822,Z1822⟩,⟨(R u116 Z2690 116),Z7015,(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3699⟩,⟨⟨(R u24 Z971 24),Z5503,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2033,(R Z6583 u108 108),Z2033,Z2033⟩,⟨Z2965,(R Z7216 u82 82),Z2965,Z2965⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4580,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1382,Z5780,Z1382,Z1382⟩,⟨Z2318,(R Z6781 u68 68),Z2318,Z2318⟩,⟨(R u63 Z3239 63),Z7588,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z449 65),Z5149,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),(R Z6007 u68 68),(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R u49 Z2522 49),Z6895,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3496,Z7744,Z3496,Z3496⟩⟩,⟨⟨(R Z720 u80 80),Z5276,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1894,Z6260,Z1894,Z1894⟩,⟨(R u113 Z2744 113),(R Z7043 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3745⟩,⟨⟨(R u86 Z1052 86),(R Z5529 u90 90),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2051,(R Z6635 u108 108),Z2051,Z2051⟩,⟨(R u63 Z3024 63),(R (R Z7243 u82 82) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4184⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4648,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R Z5808 u102 102),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2351,(R Z6817 u68 68),Z2351,Z2351⟩,⟨(R u63 Z3269 63),Z7614,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z530 15),Z5169,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1736 u42 42),Z6075,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2541,Z6961,Z2541,Z2541⟩,⟨Z3578,Z7776,Z3578,Z3578⟩⟩,⟨⟨(R u15 (R u8 Z767 8) 15),Z5309,(R u15 (R u8 Z767 8) 15),(R u15 (R u8 Z767 8) 15)⟩,⟨Z1931,Z6448,Z1931,Z1931⟩,⟨(R u63 Z2826 63),Z7106,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3810⟩,⟨⟨(R (R Z1179 u88 88) u95 95),(R Z5560 u90 90),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2109,(R Z6695 u118 118),Z2109,Z2109⟩,⟨Z3083,(R Z7271 u82 82),Z3083,Z3083⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4400 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1290,(R Z5622 u102 102),Z1290,Z1290⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6739 u68 68),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3154 127),Z7361,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z317 15),Z5069,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1482,Z5856,Z1482,Z1482⟩,⟨Z2390,(R Z6841 u68 68),Z2390,Z2390⟩,⟨Z3328,(R Z7662 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z634 15),Z5221,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1798,Z6147,Z1798,Z1798⟩,⟨(R u113 Z2634 113),Z6997,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3647,(R Z7826 u108 108),Z3647,Z3647⟩⟩,⟨⟨Z941,Z5453,Z941,Z941⟩,⟨Z2009,(R Z6551 u108 108),Z2009,Z2009⟩,⟨(R u49 Z2921 49),Z7157,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4484,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1307,Z5700,Z1307,Z1307⟩,⟨Z2241,(R (R Z6760 u68 68) u82 82),Z2241,Z2241⟩,⟨Z3203,(R Z7469 u108 108),Z3203,Z3203⟩⟩,⟨⟨Z406,(R (R Z5106 u90 90) u102 102),Z406,Z406⟩,⟨(R u96 Z1530 96),(R Z5971 u68 68),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2479,(R (R Z6867 u68 68) u118 118),Z2479,Z2479⟩,⟨Z3455,Z7714,Z3455,Z3455⟩⟩,⟨⟨Z696,Z5244,Z696,Z696⟩,⟨Z1829,(R Z6211 u82 82),Z1829,Z1829⟩,⟨(R u116 Z2695 116),(R Z7020 u118 118),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3706⟩,⟨⟨Z978,Z5507,Z978,Z978⟩,⟨(R u8 Z2037 8),(R Z6595 u118 118),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2987,(R Z7220 u82 82),Z2987,Z2987⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4604 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1392 u95 95),Z5786,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2329,(R (R Z6791 u68 68) u118 118),Z2329,Z2329⟩,⟨(R u127 Z3250 127),Z7596,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z459,Z5154,Z459,Z459⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6015 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2527 113),(R Z6906 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3521,(R Z7749 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z731 15),(R Z5282 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1912,Z6311,Z1912,Z1912⟩,⟨Z2761,(R Z7047 u82 82),Z2761,Z2761⟩,Z3756⟩,⟨⟨Z1063,(R Z5543 u90 90),Z1063,Z1063⟩,⟨Z2073,(R Z6647 u118 118),Z2073,Z2073⟩,⟨(R u63 Z3037 63),(R Z7250 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4200 u90 90)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4684,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u76 Z1430 76),(R Z5812 u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2358,(R Z6822 u68 68),Z2358,Z2358⟩,⟨(R u127 Z3292 127),(R Z7623 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5179,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u106 Z1758 106),(R Z6084 u108 108),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2549 49),(R Z6969 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3586,(R Z7782 u108 108),Z3586,Z3586⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5419 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1935,Z6500,Z1935,Z1935⟩,⟨(R u127 Z2841 127),Z7119,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3816⟩,⟨⟨(R u24 Z1189 24),(R Z5565 u90 90),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u106 Z2115 106),(R Z6718 u68 68),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3093 u52 52),(R (R Z7276 u82 82) u118 118),(R Z3093 u52 52),(R Z3093 u52 52)⟩,Z4318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4358,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1236,(R Z5578 u90 90),Z1236,Z1236⟩,⟨(R u106 Z2168 106),(R Z6725 u68 68),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u116 Z3108 116),(R (R Z7292 u82 82) u118 118),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u8 Z251 8),Z4708,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1447,Z5823,Z1447,Z1447⟩,⟨(R Z2369 u42 42),(R Z6829 u68 68),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7642,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u79 Z556 79),Z5186,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1772,Z6099,Z1772,Z1772⟩,⟨(R u113 Z2575 113),Z6976,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3598,(R Z7801 u118 118),Z3598,Z3598⟩⟩,⟨⟨(R Z885 u22 22),(R Z5427 u90 90),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1940,Z6532,Z1940,Z1940⟩,⟨(R u127 Z2852 127),Z7127,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4413 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1296,Z5668,Z1296,Z1296⟩,⟨Z2191,(R Z6747 u68 68),Z2191,Z2191⟩,⟨(R u127 Z3166 127),Z7377,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z343 79),Z5090,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1496 u95 95),Z5864,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6849 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3359,(R Z7678 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z658 79),(R Z5227 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1813,(R Z6163 u118 118),Z1813,Z1813⟩,⟨(R u116 Z2681 116),Z7003,(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3666⟩,⟨⟨Z960,Z5472,Z960,Z960⟩,⟨Z2024,(R Z6564 u118 118),Z2024,Z2024⟩,⟨(R u113 Z2947 113),(R Z7181 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4512,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1364,(R Z5758 u102 102),Z1364,Z1364⟩,⟨(R Z2263 u42 42),(R Z6768 u68 68),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3222,Z7570,Z3222,Z3222⟩⟩,⟨⟨(R u1 Z426 1),(R Z5112 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u86 Z1546 86),(R Z5991 u68 68),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R (R Z2505 u80 80) u108 108),(R (R Z6877 u68 68) u108 108),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3465,Z7734,Z3465,Z3465⟩⟩,⟨⟨Z707,Z5255,Z707,Z707⟩,⟨(R u116 Z1847 116),(R (R Z6227 u82 82) u118 118),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2700,(R Z7030 u108 108),Z2700,Z2700⟩,Z3730⟩,⟨⟨(R u116 Z1005 116),(R Z5520 u90 90),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2044,(R Z6611 u108 108),Z2044,Z2044⟩,⟨(R u106 Z2994 106),(R Z7227 u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩,(R Z4156 u102 102)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4620 u102 102),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1409,(R Z5792 u102 102),Z1409,Z1409⟩,⟨Z2342,(R Z6809 u68 68),Z2342,Z2342⟩,⟨(R u127 Z3257 127),Z7601,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R Z5161 u102 102),(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6031,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2532 113),(R Z6911 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3551,Z7758,Z3551,Z3551⟩⟩,⟨⟨(R u79 Z750 79),Z5302,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1922 u102 102),Z6416,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2779 u22 22),Z7096,(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3762⟩,⟨⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z5549 u90 90),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨(R (R Z2082 u72 72) u102 102),(R Z6667 u118 118),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u127 Z3056 127),(R Z7256 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4220 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4366,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1274,(R Z5583 u90 90),Z1274,Z1274⟩,⟨(R u106 Z2172 106),(R (R Z6731 u68 68) u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3124,Z7325,Z3124,Z3124⟩⟩,⟨⟨(R Z272 u22 22),Z4728,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1469,Z5829,Z1469,Z1469⟩,⟨Z2377,(R Z6833 u68 68),Z2377,Z2377⟩,⟨Z3317,(R Z7647 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),(R Z5208 u90 90),(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z1786,Z6119,Z1786,Z1786⟩,⟨(R u49 Z2610 49),Z6985,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3633,(R Z7813 u118 118),Z3633,Z3633⟩⟩,⟨⟨(R Z889 u22 22),Z5439,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1944,Z6540,Z1944,Z1944⟩,⟨(R u24 Z2875 24),(R Z7132 u108 108),(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4436 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1300,(R Z5675 u102 102),Z1300,Z1300⟩,⟨Z2214,(R (R Z6752 u68 68) u82 82),Z2214,Z2214⟩,⟨Z3194,Z7382,Z3194,Z3194⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z5098,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1506,(R Z5955 u68 68),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6856 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3399,Z7690,Z3399,Z3399⟩⟩,⟨⟨Z671,(R Z5232 u90 90),Z671,Z671⟩,⟨Z1818,(R Z6184 u82 82),Z1818,Z1818⟩,⟨(R u116 Z2686 116),(R Z7011 u108 108),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3689⟩,⟨⟨Z967,(R Z5480 u102 102),Z967,Z967⟩,⟨Z2029,Z6575,Z2029,Z2029⟩,⟨(R u113 Z2956 113),(R Z7193 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3883⟩⟩,⟨⟨⟨Z88,Z4574,Z88,Z88⟩,⟨Z1371,Z5774,Z1371,Z1371⟩,⟨Z2295,(R (R Z6774 u68 68) u108 108),Z2295,Z2295⟩,⟨(R Z3228 u118 118),Z7578,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u65 Z441 65),Z5136,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1645 96),(R Z5999 u68 68),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2514 49),Z6890,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3491,Z7741,Z3491,Z3491⟩⟩,⟨⟨Z717,Z5273,Z717,Z717⟩,⟨Z1873,Z6252,Z1873,Z1873⟩,⟨(R u113 Z2738 113),(R Z7040 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3739⟩,⟨⟨(R Z1046 u22 22),(R Z5526 u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u8 Z2048 8),(R Z6623 u118 118),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z3013 u90 90),(R Z7237 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z4173⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4638,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1419 u12 12) u32 32),(R Z5804 u102 102),(R (R Z1419 u12 12) u32 32),(R (R Z1419 u12 12) u32 32)⟩,⟨Z2347,(R (R Z6813 u68 68) u108 108),Z2347,Z2347⟩,⟨(R u63 Z3265 63),Z7611,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z5166,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨(R Z1733 u42 42),Z6067,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2537 113),(R Z6916 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3561,(R Z7771 u108 108),Z3561,Z3561⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),Z5306,(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z1927,Z6435,Z1927,Z1927⟩,⟨(R u63 Z2815 63),Z7100,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3769⟩,⟨⟨Z1168,(R (R Z5556 u90 90) u102 102),Z1168,Z1168⟩,⟨(R Z2105 u42 42),(R (R Z6684 u108 108) u118 118),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3063 127),(R Z7264 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4392 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1286 u90 90),(R Z5589 u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u106 Z2182 106),(R Z6736 u68 68),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3151 127),Z7352,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z300,Z5063,Z300,Z300⟩,⟨Z1479,Z5834,Z1479,Z1479⟩,⟨Z2384,(R Z6838 u68 68),Z2384,Z2384⟩,⟨Z3324,(R Z7655 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z618,(R Z5213 u102 102),Z618,Z618⟩,⟨Z1791,Z6135,Z1791,Z1791⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6994,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3641,Z7822,Z3641,Z3641⟩⟩,⟨⟨Z936,Z5450,Z936,Z936⟩,⟨Z2002,Z6547,Z2002,Z2002⟩,⟨(R (R Z2909 u88 88) u118 118),Z7144,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4464,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1304,(R Z5679 u102 102),Z1304,Z1304⟩,⟨(R Z2237 u108 108),(R (R Z6756 u68 68) u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3199,Z7446,Z3199,Z3199⟩⟩,⟨⟨(R u24 (R u8 Z370 8) 24),(R Z5102 u90 90),(R u24 (R u8 Z370 8) 24),(R u24 (R u8 Z370 8) 24)⟩,⟨(R Z1525 u22 22),(R (R Z5963 u68 68) u82 82),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2475,(R Z6863 u68 68),Z2475,Z2475⟩,⟨Z3420,(R Z7700 u108 108),Z3420,Z3420⟩⟩,⟨⟨Z693,(R Z5238 u102 102),Z693,Z693⟩,⟨Z1823,(R Z6200 u82 82),Z1823,Z1823⟩,⟨(R u116 Z2692 116),Z7016,(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3701⟩,⟨⟨Z973,Z5504,Z973,Z973⟩,⟨(R u8 Z2034 8),(R Z6584 u108 108),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2978,(R Z7217 u82 82),Z2978,Z2978⟩,(R Z3938 u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4592 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1388 u95 95),Z5783,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2319,(R Z6784 u68 68),Z2319,Z2319⟩,⟨(R u63 Z3247 63),Z7590,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z450 65),Z5151,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R Z6008 u68 68),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96)⟩,⟨(R u49 Z2524 49),Z6900,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3498,(R Z7746 u118 118),Z3498,Z3498⟩⟩,⟨⟨(R Z723 u80 80),(R Z5277 u102 102),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1896,(R Z6276 u108 108),Z1896,Z1896⟩,⟨(R u113 Z2745 113),(R Z7044 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3746⟩,⟨⟨(R u86 Z1053 86),(R Z5530 u90 90),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2061,(R Z6636 u108 108),Z2061,Z2061⟩,⟨(R u63 Z3025 63),(R Z7247 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4676,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1427 96),(R Z5809 u102 102),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2352,(R Z6818 u68 68),Z2352,Z2352⟩,⟨(R u63 Z3270 63),Z7617,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z531 15),Z5170,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1737 u42 42),Z6076,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2546 49),Z6962,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3581,(R Z7777 u108 108),Z3581,Z3581⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5310,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1932,Z6455,Z1932,Z1932⟩,⟨(R u127 Z2834 127),Z7107,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3811⟩,⟨⟨(R (R Z1180 u88 88) u95 95),(R Z5562 u90 90),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u106 Z2110 106),(R Z6696 u118 118),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3087,(R Z7272 u82 82),Z3087,Z3087⟩,Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4408 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1292,Z5628,Z1292,Z1292⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6740 u68 68),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3162 127),Z7363,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z318 15),Z5070,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1483,Z5857,Z1483,Z1483⟩,⟨(R u106 Z2393 106),(R (R Z6843 u68 68) u108 108),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3342,Z7667,Z3342,Z3342⟩⟩,⟨⟨(R u79 Z646 79),(R Z5222 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1799,Z6148,Z1799,Z1799⟩,⟨(R u113 Z2635 113),(R Z6999 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3651,(R Z7828 u118 118),Z3651,Z3651⟩⟩,⟨⟨Z948,Z5467,Z948,Z948⟩,⟨Z2010,(R Z6552 u108 108),Z2010,Z2010⟩,⟨(R u49 Z2932 49),(R Z7166 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4492,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1308,(R Z5753 u102 102),Z1308,Z1308⟩,⟨Z2247,(R (R (R Z6762 u68 68) u82 82) u118 118),Z2247,Z2247⟩,⟨Z3209,Z7478,Z3209,Z3209⟩⟩,⟨⟨(R u1 Z414 1),(R Z5107 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u86 Z1535 86),(R Z5979 u68 68),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2494,(R Z6868 u68 68),Z2494,Z2494⟩,⟨Z3456,(R Z7716 u118 118),Z3456,Z3456⟩⟩,⟨⟨Z697,Z5248,Z697,Z697⟩,⟨Z1831,(R Z6212 u82 82),Z1831,Z1831⟩,⟨(R u116 Z2696 116),Z7021,(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3719⟩,⟨⟨(R u24 Z981 24),Z5508,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u8 Z2039 8),Z6600,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R Z2988 u42 42),(R Z7221 u82 82),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z4132⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4606 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1393 u95 95),Z5787,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2330,(R Z6792 u68 68),Z2330,Z2330⟩,⟨(R u127 Z3251 127),Z7597,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z5155,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6016 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2528 113),(R Z6907 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3524,Z7750,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z734 15),(R Z5283 u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1917,Z6323,Z1917,Z1917⟩,⟨Z2767,(R (R Z7048 u82 82) u108 108),Z2767,Z2767⟩,Z3758⟩,⟨⟨Z1075,(R Z5545 u90 90),Z1075,Z1075⟩,⟨(R Z2077 u102 102),(R Z6648 u118 118),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u127 Z3045 127),(R Z7251 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4204⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4688,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 (R u76 Z1437 76) 96),(R Z5813 u102 102),(R u96 (R u76 Z1437 76) 96),(R u96 (R u76 Z1437 76) 96)⟩,⟨Z2362,(R (R Z6824 u68 68) u108 108),Z2362,Z2362⟩,⟨(R u127 Z3293 127),(R Z7626 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5180,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1761 u102 102),Z6087,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2550 49),Z6970,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3589,(R (R Z7789 u108 108) u118 118),Z3589,Z3589⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5421 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1936,Z6507,Z1936,Z1936⟩,⟨(R u127 Z2846 127),Z7120,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3817⟩,⟨⟨(R u24 (R u8 Z1192 8) 24),(R Z5572 u90 90),(R u24 (R u8 Z1192 8) 24),(R u24 (R u8 Z1192 8) 24)⟩,⟨(R u106 Z2116 106),(R Z6719 u68 68),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3094,(R Z7277 u82 82),Z3094,Z3094⟩,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4360,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1248,(R Z5580 u90 90),Z1248,Z1248⟩,⟨(R u106 Z2169 106),(R (R Z6726 u68 68) u108 108),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u116 Z3112 116),Z7320,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z256,Z4712,Z256,Z256⟩,⟨Z1452,Z5824,Z1452,Z1452⟩,⟨(R Z2370 u42 42),(R Z6830 u68 68),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3298 127),Z7643,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z557 79),Z5187,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1773,(R Z6103 u82 82),Z1773,Z1773⟩,⟨Z2594,(R Z6977 u108 108),Z2594,Z2594⟩,⟨Z3613,(R Z7806 u118 118),Z3613,Z3613⟩⟩,⟨⟨(R Z886 u22 22),(R Z5428 u90 90),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1941,Z6535,Z1941,Z1941⟩,⟨Z2855,Z7128,Z2855,Z2855⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4415 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1297,Z5669,Z1297,Z1297⟩,⟨Z2192,(R (R Z6748 u68 68) u82 82),Z2192,Z2192⟩,⟨Z3175,(R Z7378 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z344 79),Z5092,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1497 u95 95),Z5865,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6851 u68 68) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3380,(R (R Z7680 u108 108) u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z659 79),(R Z5229 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1814,Z6168,Z1814,Z1814⟩,⟨(R u116 Z2683 116),(R Z7007 u118 118),(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3682⟩,⟨⟨Z964,(R Z5477 u102 102),Z964,Z964⟩,⟨Z2025,Z6567,Z2025,Z2025⟩,⟨(R u113 Z2952 113),(R (R Z7183 u82 82) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4556 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1366,Z5762,Z1366,Z1366⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z6769 u68 68),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R Z3224 u118 118),Z7571,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u65 Z434 65),(R Z5113 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5992 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2509 49),(R Z6880 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3467,(R Z7736 u108 108),Z3467,Z3467⟩⟩,⟨⟨Z714,Z5256,Z714,Z714⟩,⟨(R u116 Z1850 116),(R Z6231 u82 82),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u49 Z2706 49),(R Z7032 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3732⟩,⟨⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z5522 u90 90),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R u8 Z2045 8),(R Z6612 u108 108),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u106 Z2997 106),(R Z7228 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z4160⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4628,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z1415 u12 12) u32 32),(R Z5793 u102 102),(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨Z2343,(R Z6810 u68 68),Z2343,Z2343⟩,⟨(R u127 Z3260 127),Z7604,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u76 Z486 76),(R Z5162 u102 102),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6035 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2533 113),(R (R Z6912 u82 82) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3553,(R (R Z7761 u108 108) u118 118),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z751 79),Z5303,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1923,Z6423,Z1923,Z1923⟩,⟨Z2806,Z7097,Z2806,Z2806⟩,Z3763⟩,⟨⟨Z1129,(R Z5550 u90 90),Z1129,Z1129⟩,⟨Z2083,Z6672,Z2083,Z2083⟩,⟨(R u127 Z3057 127),(R Z7257 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4372 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1282 u90 90),(R Z5584 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 Z2179 106),(R Z6732 u68 68),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3127 63),Z7331,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u86 Z281 86),Z4732,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1470,Z5831,Z1470,Z1470⟩,⟨Z2378,(R (R Z6834 u68 68) u108 108),Z2378,Z2378⟩,⟨Z3318,Z7651,Z3318,Z3318⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z5209,(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1787,Z6120,Z1787,Z1787⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6991,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3635,(R Z7817 u118 118),Z3635,Z3635⟩⟩,⟨⟨Z917,Z5440,Z917,Z917⟩,⟨Z1977,Z6541,Z1977,Z1977⟩,⟨(R Z2880 u52 52),Z7136,(R Z2880 u52 52),(R Z2880 u52 52)⟩,Z3858⟩⟩,⟨⟨⟨Z35,Z4448,Z35,Z35⟩,⟨Z1301,(R Z5676 u102 102),Z1301,Z1301⟩,⟨Z2229,(R (R Z6753 u68 68) u82 82),Z2229,Z2229⟩,⟨Z3195,Z7422,Z3195,Z3195⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z5099,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1507,(R Z5957 u68 68),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6858 u68 68) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3412,(R Z7692 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z682,(R Z5233 u90 90),Z682,Z682⟩,⟨Z1819,(R Z6192 u82 82),Z1819,Z1819⟩,⟨(R u116 Z2687 116),Z7012,(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3690⟩,⟨⟨Z969,Z5496,Z969,Z969⟩,⟨Z2030,Z6576,Z2030,Z2030⟩,⟨(R u113 Z2958 113),(R Z7196 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4577,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1375,Z5775,Z1375,Z1375⟩,⟨Z2300,(R Z6775 u68 68),Z2300,Z2300⟩,⟨(R Z3229 u118 118),(R Z7583 u108 108),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u65 Z446 65),Z5137,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R Z6003 u68 68),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96)⟩,⟨(R u49 Z2515 49),Z6892,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3493,Z7742,Z3493,Z3493⟩⟩,⟨⟨(R Z718 u80 80),Z5274,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1892,Z6255,Z1892,Z1892⟩,⟨(R u113 Z2739 113),(R Z7041 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3741⟩,⟨⟨(R Z1048 u22 22),(R Z5527 u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u8 Z2049 8),(R Z6624 u118 118),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z3018,(R Z7238 u82 82),Z3018,Z3018⟩,Z4176⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4640,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1420 u12 12) u32 32),(R Z5806 u102 102),(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩,⟨Z2348,(R Z6814 u68 68),Z2348,Z2348⟩,⟨(R u63 Z3266 63),Z7612,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z5167,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨(R Z1734 u42 42),Z6071,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2538 113),Z6959,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3572,(R Z7774 u118 118),Z3572,Z3572⟩⟩,⟨⟨(R u15 (R u8 Z760 8) 15),Z5307,(R u15 (R u8 Z760 8) 15),(R u15 (R u8 Z760 8) 15)⟩,⟨Z1929,Z6445,Z1929,Z1929⟩,⟨(R u63 Z2823 63),Z7101,(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3771⟩,⟨⟨(R (R Z1176 u88 88) u95 95),(R (R Z5557 u90 90) u102 102),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R Z2107 u42 42),(R Z6687 u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3068,(R Z7266 u82 82),Z3068,Z3068⟩,Z4240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4397 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1287,Z5613,Z1287,Z1287⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z6737 u68 68),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3152 127),Z7355,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),(R Z5064 u102 102),(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨Z1480,Z5853,Z1480,Z1480⟩,⟨(R u106 Z2386 106),(R Z6839 u68 68),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3325,Z7660,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z621 15),Z5218,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1796,Z6139,Z1796,Z1796⟩,⟨(R u113 Z2632 113),Z6995,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3642,(R Z7823 u108 108),Z3642,Z3642⟩⟩,⟨⟨Z938,Z5451,Z938,Z938⟩,⟨Z2004,Z6548,Z2004,Z2004⟩,⟨Z2912,Z7146,Z2912,Z2912⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4468,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1305,Z5683,Z1305,Z1305⟩,⟨(R Z2238 u108 108),(R (R Z6757 u68 68) u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3200,(R Z7456 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R Z5103 u90 90),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R (R Z5964 u68 68) u82 82),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2477,(R (R Z6864 u68 68) u108 108),Z2477,Z2477⟩,⟨Z3451,Z7711,Z3451,Z3451⟩⟩,⟨⟨Z694,Z5241,Z694,Z694⟩,⟨Z1825,(R Z6203 u82 82),Z1825,Z1825⟩,⟨(R u116 Z2693 116),(R Z7017 u108 108),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3703⟩,⟨⟨(R u24 Z975 24),Z5505,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2035,Z6587,Z2035,Z2035⟩,⟨Z2980,(R Z7218 u82 82),Z2980,Z2980⟩,Z4122⟩⟩,⟨⟨⟨Z113,(R Z4597 u102 102),Z113,Z113⟩,⟨(R Z1389 u95 95),Z5784,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2326,(R Z6785 u68 68),Z2326,Z2326⟩,⟨(R u127 Z3248 127),Z7591,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z452 65),Z5152,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R (R Z6011 u68 68) u108 108),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96)⟩,⟨(R u113 Z2525 113),(R Z6904 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3506,Z7747,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z726 15),(R Z5280 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1897,(R Z6287 u118 118),Z1897,Z1897⟩,⟨(R Z2750 u118 118),(R Z7045 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3747⟩,⟨⟨(R u86 Z1057 86),(R Z5531 u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2062,Z6639,Z2062,Z2062⟩,⟨(R u63 Z3035 63),(R Z7248 u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩,Z4194⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4678,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u76 Z1428 76),(R Z5810 u102 102),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2356,(R Z6819 u68 68),Z2356,Z2356⟩,⟨(R u63 Z3272 63),Z7619,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5171,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u106 Z1752 106),Z6079,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2547 49),Z6965,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3582,Z7778,Z3582,Z3582⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5311,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1933,Z6495,Z1933,Z1933⟩,⟨(R u127 Z2837 127),Z7117,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3813⟩,⟨⟨(R Z1181 u95 95),(R Z5563 u90 90),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2112 106),(R Z6713 u68 68),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3090,(R (R Z7273 u82 82) u108 108),Z3090,Z3090⟩,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4409 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1293,Z5639,Z1293,Z1293⟩,⟨(R u106 Z2187 106),(R Z6741 u68 68),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3163 127),(R Z7365 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z320 15),Z5071,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1493,Z5858,Z1493,Z1493⟩,⟨(R Z2398 u102 102),(R (R Z6846 u68 68) u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3345,(R Z7668 u108 108),Z3345,Z3345⟩⟩,⟨⟨(R u79 Z647 79),(R Z5223 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1800,(R Z6151 u108 108),Z1800,Z1800⟩,⟨(R u113 Z2636 113),Z7000,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3661,Z7829,Z3661,Z3661⟩⟩,⟨⟨Z949,Z5469,Z949,Z949⟩,⟨Z2015,Z6555,Z2015,Z2015⟩,⟨(R u113 Z2940 113),(R Z7176 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4496,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1341,(R Z5755 u102 102),Z1341,Z1341⟩,⟨Z2248,(R (R Z6763 u68 68) u82 82),Z2248,Z2248⟩,⟨Z3210,Z7567,Z3210,Z3210⟩⟩,⟨⟨(R u1 Z415 1),(R Z5109 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 (R u86 Z1540 86) 96),(R Z5980 u68 68),(R u96 (R u86 Z1540 86) 96),(R u96 (R u86 Z1540 86) 96)⟩,⟨(R (R Z2502 u80 80) u108 108),(R (R Z6869 u68 68) u108 108),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3458,Z7717,Z3458,Z3458⟩⟩,⟨⟨Z702,(R Z5249 u102 102),Z702,Z702⟩,⟨Z1833,(R (R Z6216 u82 82) u108 108),Z1833,Z1833⟩,⟨(R u116 Z2697 116),(R Z7025 u118 118),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3725⟩,⟨⟨(R u24 Z982 24),(R Z5509 u90 90),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u8 Z2040 8),Z6603,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R Z2989 u42 42),(R (R Z7222 u82 82) u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩,(R Z4136 u90 90)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4608 u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1394,Z5788,Z1394,Z1394⟩,⟨Z2338,(R Z6806 u68 68),Z2338,Z2338⟩,⟨(R u127 Z3253 127),Z7598,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R Z5157 u102 102),(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6023 u68 68) u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2529 113),(R Z6908 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3525,(R Z7752 u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z741 15),(R Z5284 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1918 u102 102),(R Z6332 u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2776 u22 22),(R Z7052 u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3759⟩,⟨⟨(R u86 Z1110 86),(R Z5546 u90 90),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R Z2078 u72 72) u102 102),Z6651,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u127 Z3049 127),(R (R Z7252 u82 82) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4206⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4692,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 Z1438 96),(R Z5814 u102 102),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2363,(R Z6825 u68 68),Z2363,Z2363⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7629,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u79 Z550 79),Z5182,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1765,Z6088,Z1765,Z1765⟩,⟨(R u49 Z2551 49),Z6972,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3591,(R Z7790 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5422 u90 90) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1937,Z6512,Z1937,Z1937⟩,⟨(R u127 Z2847 127),Z7121,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3823⟩,⟨⟨(R u24 (R u8 Z1201 8) 24),(R Z5573 u90 90),(R u24 (R u8 Z1201 8) 24),(R u24 (R u8 Z1201 8) 24)⟩,⟨Z2125,(R Z6721 u68 68),Z2125,Z2125⟩,⟨(R Z3096 u52 52),(R Z7282 u82 82),(R Z3096 u52 52),(R Z3096 u52 52)⟩,Z4332⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4362,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1259,(R Z5581 u90 90),Z1259,Z1259⟩,⟨(R u106 Z2170 106),(R (R Z6729 u68 68) u118 118),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u116 Z3115 116),Z7321,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u8 Z258 8),Z4716,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1453,Z5825,Z1453,Z1453⟩,⟨(R Z2371 u42 42),(R Z6831 u68 68),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 (R u96 Z3299 96) 127),Z7645,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u76 Z594 76),Z5188,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1784,(R Z6104 u82 82),Z1784,Z1784⟩,⟨(R u49 Z2606 49),Z6978,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3620,Z7807,Z3620,Z3620⟩⟩,⟨⟨(R Z887 u22 22),(R Z5430 u90 90),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1942,Z6536,Z1942,Z1942⟩,⟨Z2859,Z7130,Z2859,Z2859⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4420 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1298,Z5670,Z1298,Z1298⟩,⟨Z2193,(R (R Z6749 u68 68) u82 82),Z2193,Z2193⟩,⟨Z3177,Z7379,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z346 79),(R Z5093 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1499 u95 95),(R Z5886 u82 82),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6854 u68 68) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3393,(R Z7683 u118 118),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z660 79),(R Z5230 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1815,(R Z6172 u82 82),Z1815,Z1815⟩,⟨(R u116 Z2684 116),Z7008,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3683⟩,⟨⟨Z965,(R Z5478 u102 102),Z965,Z965⟩,⟨Z2027,Z6568,Z2027,Z2027⟩,⟨(R u113 Z2953 113),(R Z7184 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4560,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1369,Z5763,Z1369,Z1369⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z6771 u68 68),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨(R Z3225 u118 118),Z7572,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u65 Z437 65),(R Z5114 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5995 u68 68),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2510 49),(R (R Z6883 u68 68) u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3488,(R Z7739 u118 118),Z3488,Z3488⟩⟩,⟨⟨Z715,(R Z5268 u102 102),Z715,Z715⟩,⟨(R u116 Z1856 116),(R Z6232 u82 82),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u49 Z2707 49),Z7033,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3733⟩,⟨⟨Z1023,(R (R Z5523 u90 90) u102 102),Z1023,Z1023⟩,⟨(R u8 Z2046 8),Z6615,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u106 Z3003 106),(R Z7231 u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z4168⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4634,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1416 u32 32),(R Z5802 u102 102),(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨Z2344,(R Z6811 u68 68),Z2344,Z2344⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7606,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),(R Z5163 u102 102),(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6063,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2534 113),(R Z6913 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3555,(R Z7764 u118 118),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z753 79),Z5304,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1925,Z6428,Z1925,Z1925⟩,⟨(R u63 Z2811 63),Z7098,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3764⟩,⟨⟨(R u24 Z1130 24),(R (R Z5554 u90 90) u102 102),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2096,(R Z6675 u108 108),Z2096,Z2096⟩,⟨(R u127 Z3061 127),(R Z7258 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4376 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1283 u90 90),(R Z5585 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 Z2180 106),(R Z6733 u68 68),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3128 63),Z7336,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u86 Z290 86),Z5058,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1471,Z5832,Z1471,Z1471⟩,⟨(R u106 Z2380 106),(R Z6835 u68 68),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3320,Z7652,Z3320,Z3320⟩⟩,⟨⟨(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108),Z5210,(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108)⟩,⟨Z1788,Z6128,Z1788,Z1788⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6992,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3637,(R Z7818 u108 108),Z3637,Z3637⟩⟩,⟨⟨Z922,Z5444,Z922,Z922⟩,⟨Z1978,Z6543,Z1978,Z1978⟩,⟨(R u116 Z2891 116),Z7137,(R u116 Z2891 116),(R u116 Z2891 116)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4456,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1302,(R Z5677 u102 102),Z1302,Z1302⟩,⟨Z2230,(R (R Z6754 u68 68) u82 82),Z2230,Z2230⟩,⟨Z3196,Z7425,Z3196,Z3196⟩⟩,⟨⟨(R u8 Z366 8),Z5100,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1510,(R Z5959 u68 68),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6861 u68 68) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3417,Z7696,Z3417,Z3417⟩⟩,⟨⟨Z688,(R Z5234 u90 90),Z688,Z688⟩,⟨Z1820,(R Z6195 u82 82),Z1820,Z1820⟩,⟨(R u116 Z2689 116),(R Z7014 u118 118),(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3697⟩,⟨⟨Z970,Z5499,Z970,Z970⟩,⟨Z2032,Z6579,Z2032,Z2032⟩,⟨Z2961,(R Z7215 u82 82),Z2961,Z2961⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4579,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1376,Z5779,Z1376,Z1376⟩,⟨Z2312,(R Z6778 u68 68),Z2312,Z2312⟩,⟨(R u63 Z3237 63),Z7587,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z5148 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),(R Z6004 u68 68),(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u49 Z2518 49),Z6894,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3495,(R Z7743 u108 108),Z3495,Z3495⟩⟩,⟨⟨(R Z719 u80 80),Z5275,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1893,Z6256,Z1893,Z1893⟩,⟨(R u113 Z2743 113),(R Z7042 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3742⟩,⟨⟨(R u86 Z1051 86),(R Z5528 u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u8 Z2050 8),Z6631,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u63 Z3023 63),(R Z7241 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z4180⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4644,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1425 96),(R Z5807 u102 102),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2350,(R (R Z6816 u68 68) u118 118),Z2350,Z2350⟩,⟨(R u63 Z3267 63),(R Z7613 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z512,Z5168,Z512,Z512⟩,⟨Z1735,Z6072,Z1735,Z1735⟩,⟨(R u113 Z2540 113),Z6960,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3575,Z7775,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z762 15),Z5308,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1930,Z6447,Z1930,Z1930⟩,⟨(R u63 Z2824 63),(R Z7102 u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3774⟩,⟨⟨(R (R Z1177 u88 88) u95 95),(R (R Z5558 u90 90) u102 102),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R Z2108 u42 42),(R Z6688 u108 108),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3071,(R (R Z7270 u82 82) u118 118),Z3071,Z3071⟩,Z4244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4399 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1289,Z5614,Z1289,Z1289⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z6738 u68 68),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u127 Z3153 127),(R Z7360 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z5067,(R u15 (R u8 Z309 8) 15),(R u15 (R u8 Z309 8) 15)⟩,⟨Z1481,Z5854,Z1481,Z1481⟩,⟨(R u106 Z2387 106),(R Z6840 u68 68),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3327,Z7661,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z622 15),Z5220,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1797,Z6143,Z1797,Z1797⟩,⟨(R u113 Z2633 113),(R Z6996 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3644,(R (R Z7825 u108 108) u118 118),Z3644,Z3644⟩⟩,⟨⟨Z940,Z5452,Z940,Z940⟩,⟨Z2007,(R Z6549 u108 108),Z2007,Z2007⟩,⟨(R u49 Z2920 49),Z7154,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4480 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1306,Z5694,Z1306,Z1306⟩,⟨(R Z2240 u108 108),(R (R (R Z6759 u68 68) u82 82) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3201,Z7460,Z3201,Z3201⟩⟩,⟨⟨(R u8 Z375 8),(R Z5105 u90 90),(R u8 Z375 8),(R u8 Z375 8)⟩,⟨(R u96 Z1529 96),(R Z5968 u68 68),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2478,(R Z6865 u68 68),Z2478,Z2478⟩,⟨Z3452,(R Z7713 u108 108),Z3452,Z3452⟩⟩,⟨⟨Z695,Z5243,Z695,Z695⟩,⟨Z1827,(R Z6207 u82 82),Z1827,Z1827⟩,⟨(R u116 Z2694 116),Z7018,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3704⟩,⟨⟨(R u24 Z976 24),Z5506,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2036,Z6588,Z2036,Z2036⟩,⟨(R Z2986 u42 42),(R Z7219 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4600 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1390 u95 95),Z5785,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2327,(R (R Z6788 u68 68) u108 108),Z2327,Z2327⟩,⟨(R u127 Z3249 127),(R Z7592 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z455,Z5153,Z455,Z455⟩,⟨Z1659,(R (R Z6012 u68 68) u108 108),Z1659,Z1659⟩,⟨(R u113 Z2526 113),(R Z6905 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3517,Z7748,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z730 15),(R Z5281 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1911,Z6292,Z1911,Z1911⟩,⟨Z2755,(R Z7046 u82 82),Z2755,Z2755⟩,Z3749⟩,⟨⟨(R u86 Z1059 86),(R (R Z5542 u90 90) u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2064,Z6640,Z2064,Z2064⟩,⟨(R u63 Z3036 63),(R Z7249 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z4198 u90 90)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4680,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1429,(R Z5811 u102 102),Z1429,Z1429⟩,⟨Z2357,(R Z6821 u68 68),Z2357,Z2357⟩,⟨(R u127 Z3291 127),Z7622,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5178,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u106 Z1753 106),(R Z6083 u108 108),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2548 49),(R Z6966 u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3585,Z7781,Z3585,Z3585⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5312,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1934,Z6496,Z1934,Z1934⟩,⟨(R u127 Z2840 127),Z7118,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3814⟩,⟨⟨(R u24 (R u8 Z1188 8) 24),(R Z5564 u90 90),(R u24 (R u8 Z1188 8) 24),(R u24 (R u8 Z1188 8) 24)⟩,⟨(R u106 Z2113 106),(R (R Z6714 u68 68) u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3092 u52 52),(R Z7274 u82 82),(R Z3092 u52 52),(R Z3092 u52 52)⟩,(R Z4314 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4411 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1294,Z5643,Z1294,Z1294⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R Z6743 u68 68) u108 108),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u127 Z3164 127),Z7370,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z340 79),Z5072,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1494 u95 95),Z5859,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2401,(R Z6847 u68 68),Z2401,Z2401⟩,⟨Z3352,Z7669,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z648 79),(R Z5225 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1808,(R Z6152 u108 108),Z1808,Z1808⟩,⟨(R u116 Z2678 116),Z7001,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3663,(R Z7832 u118 118),Z3663,Z3663⟩⟩,⟨⟨Z950,Z5470,Z950,Z950⟩,⟨Z2016,Z6556,Z2016,Z2016⟩,⟨(R u113 Z2943 113),(R Z7177 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4504,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1343,(R Z5756 u102 102),Z1343,Z1343⟩,⟨Z2250,(R Z6766 u68 68),Z2250,Z2250⟩,⟨Z3215,Z7568,Z3215,Z3215⟩⟩,⟨⟨(R u1 Z421 1),(R Z5110 u90 90),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u96 (R u86 Z1541 86) 96),(R Z5983 u68 68),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6873 u68 68),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3460,(R Z7726 u108 108),Z3460,Z3460⟩⟩,⟨⟨Z705,Z5252,Z705,Z705⟩,⟨Z1836,(R Z6219 u82 82),Z1836,Z1836⟩,⟨(R u116 Z2698 116),Z7026,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3726⟩,⟨⟨Z984,(R Z5515 u90 90),Z984,Z984⟩,⟨Z2042,Z6604,Z2042,Z2042⟩,⟨(R Z2990 u42 42),(R Z7223 u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z4140⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4612 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1398,(R Z5790 u102 102),Z1398,Z1398⟩,⟨Z2339,(R Z6807 u68 68),Z2339,Z2339⟩,⟨(R u127 Z3254 127),Z7599,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z5159 u102 102),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6027 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2530 113),(R Z6909 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3546,Z7753,Z3546,Z3546⟩⟩,⟨⟨(R u79 Z747 79),Z5288,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1919 u102 102),Z6411,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2777 u22 22),Z7073,(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3760⟩,⟨⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z5547 u90 90),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨(R (R Z2079 u72 72) u102 102),(R Z6655 u108 108),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u127 Z3050 127),(R Z7253 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4208⟩⟩,⟨⟨⟨Z247,Z4694,Z247,Z247⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z5815 u102 102),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2364,(R (R Z6827 u68 68) u118 118),Z2364,Z2364⟩,⟨(R u127 Z3295 127),(R Z7632 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z551 79),Z5183,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1770,(R Z6095 u118 118),Z1770,Z1770⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6973,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3595,(R Z7798 u108 108),Z3595,Z3595⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5423 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1938,(R Z6516 u108 108),Z1938,Z1938⟩,⟨(R u127 Z2849 127),(R Z7123 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3829⟩,⟨⟨(R (R u24 (R Z1204 u22 22) 24) u32 32),(R Z5576 u90 90),(R (R u24 (R Z1204 u22 22) 24) u32 32),(R (R u24 (R Z1204 u22 22) 24) u32 32)⟩,⟨Z2135,(R Z6722 u68 68),Z2135,Z2135⟩,⟨(R u116 Z3099 116),(R (R Z7286 u82 82) u108 108),(R u116 Z3099 116),(R u116 Z3099 116)⟩,(R Z4336 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22126 ok22126)

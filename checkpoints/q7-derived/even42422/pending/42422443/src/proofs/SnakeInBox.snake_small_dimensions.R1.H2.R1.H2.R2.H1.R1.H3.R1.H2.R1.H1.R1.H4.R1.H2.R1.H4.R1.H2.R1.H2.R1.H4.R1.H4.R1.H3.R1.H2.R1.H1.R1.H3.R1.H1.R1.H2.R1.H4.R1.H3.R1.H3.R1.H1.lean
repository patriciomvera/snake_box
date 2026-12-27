import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s13002 : Store4 := (node (node (node (node (node (lf 155659) (lf 385065) (lf 16712114409) (lf 945860936248999974)) (node (lf 79174300680324) (lf 66524279136309) (lf 3260741) (lf 7231862342004387381256)) (node (lf 10537361555) (lf 1835214) (lf 1116992771199516696) (lf 8560181039900245147660)) (node (lf 30239724216359) (lf 778331) (lf 102262098051124) (lf 882795691884707876))) (node (node (lf 4630683653) (lf 32439284441139) (lf 974959) (lf 945860937054306354)) (node (lf 9731956873) (lf 136351858475176) (lf 3178857) (lf 8560136001704948105224)) (node (lf 51131384569869) (lf 64327135158293) (lf 85766739230748) (lf 882786895388819476)) (node (lf 22542605918217) (lf 7047258181) (lf 860290892048072712) (lf 891820483057057834))) (node (node (lf 4765048839) (lf 33538661834789) (lf 3260675) (lf 1044940129527726140)) (node (lf 12013756563) (lf 12685107357) (lf 3383707) (lf 747674506776330252)) (node (lf 1319067) (lf 12618104422856248672278) (lf 100059182432300) (lf 7305793440084505690132)) (node (lf 128105521160357) (lf 8657969257) (lf 945860934504169484) (lf 7305757431078695960632))) (node (node (lf 92368641532038) (lf 31339772796967) (lf 3162407) (lf 1044956072647655516)) (node (lf 116558232961156) (lf 14362984647) (lf 85764859985944) (lf 828739302216630284)) (node (lf 15100813469) (lf 1794139) (lf 819750793317351470) (lf 990882084149346340)) (node (lf 3020251149) (lf 7986667575) (lf 860278799299035172) (lf 990895278289141820)))) (node (node (node (lf 1204357) (lf 925743) (lf 17249018041) (lf 105015708942378)) (node (lf 3154239499) (lf 66524279136281) (lf 3162451) (lf 882780298319052808)) (node (lf 12550627475) (lf 102158438020455122562727954) (lf 85765396987932) (lf 9002956940865608237068)) (node (lf 88859811084653856798556166) (lf 1827031) (lf 136347495825460) (lf 9002893903664964468772))) (node (node (lf 11074084997) (lf 92487031301390908245950482) (lf 140753998954686) (lf 860290895269298232)) (node (lf 10805715081) (lf 103916399648923) (lf 3457393) (lf 6789068428839538032652)) (node (lf 88521223348365) (lf 64327135043605) (lf 92362466754600) (lf 7305712375291212873748)) (node (lf 57727112241161) (lf 6778560549) (lf 945860934235734024) (lf 9002839868166017318962))) (node (node (lf 13355835527) (lf 64324987412517) (lf 3293449) (lf 990899682979577924)) (node (lf 29139004497941) (lf 1564847) (lf 756683905188560912) (lf 891789696731267084)) (node (lf 1269911) (lf 14430134423) (lf 117653515960364) (lf 8560172037099036901396)) (node (lf 1044936279962468516) (lf 7718199347) (lf 860278798225293332) (lf 882806687000985656))) (node (node (lf 5033517067) (lf 101717107957927) (lf 3244331) (lf 630578717441228808)) (node (lf 1677910023) (lf 57729259987013) (lf 95660598984728) (lf 9002839847275296391180)) (node (lf 352291) (lf 122060556427418) (lf 95665028235310) (lf 7231925407792333471780)) (node (lf 4094009381) (lf 136356019486902) (lf 860290893927120932) (lf 8560280145480326545468)))) (node (node (node (lf 80273610948740) (lf 7583670313) (lf 2105589) (lf 120959097602090)) (node (lf 13892722831) (lf 66524279119897) (lf 3391835) (lf 7231952413996934955016)) (node (lf 14698373275) (lf 119860996235410) (lf 927827290380140572) (lf 6936714443421567451156)) (node (lf 100616656707719) (lf 1843421) (lf 134153237332063) (lf 8117513238520078680100))) (node (node (lf 13221601413) (lf 12483739827) (lf 8657969249) (lf 945860937456959544)) (node (lf 5570207763) (lf 104466155454618) (lf 3309941) (lf 6789140486433576091660)) (node (lf 121508719730829) (lf 14832804037) (lf 819747494782468136) (lf 7231952420594004721684)) (node (lf 57727112224777) (lf 1908841) (lf 860268902083624972) (lf 9002857882564526833714))) (node (node (lf 1122313) (lf 64325524332597) (lf 3424537) (lf 945864786217418822)) (node (lf 83418980840614172431630340) (lf 614467) (lf 79168327221264) (lf 1098955282677317644)) (node (lf 1237135) (lf 15101255893) (lf 136347495333932) (lf 8117513229723985657876)) (node (lf 1044936279962452104) (lf 13724918087124272316468) (lf 860290892853379092) (lf 990893079265886264))) (node (node (lf 1155085) (lf 135802102669463) (lf 3309875) (lf 7305541231908302716936)) (node (lf 12282159251) (lf 12175256455500754599946) (lf 136347495268376) (lf 8117414146134136815628)) (node (lf 88255274378863047984037892) (lf 6241869853) (lf 837769590141796404) (lf 6936804524210208047140)) (node (lf 3154468903) (lf 13872528070710259417144) (lf 945860936114782244) (lf 9002956971651933814852)))) (node (node (node (lf 2483101701) (lf 335889) (lf 2007229) (lf 860290894866645042)) (node (lf 1187857) (lf 136901614297257) (lf 3490145) (lf 7305757404690416893960)) (node (lf 33537319477269) (lf 64327672045651) (lf 85769423519772) (lf 8117306064141126238228)) (node (lf 100067236438150) (lf 942181) (lf 860278797419986952) (lf 882808885621522474))) (node (node (lf 1105927) (lf 33538930286643) (lf 2105569) (lf 882810542942093372)) (node (lf 12013707411) (lf 4094124061) (lf 3449251) (lf 738667309669056524)) (node (lf 8117414157133615939724) (lf 14295802005) (lf 95662343831596) (lf 7231970434992514236436)) (node (lf 101716168335497) (lf 108807751456828358694338600) (lf 860288693293219852) (lf 9002902918560800620594))) (node (node (lf 92918464454791) (lf 33538661720085) (lf 3195173) (lf 120959097602122)) (node (lf 117108525670533) (lf 1736901) (lf 783705504831881232) (lf 9002812825677532119052)) (node (lf 270361) (lf 15034138836) (lf 123151745351724) (lf 828752495148089380)) (node (lf 10994466657705893576714) (lf 16712114389) (lf 945860935041040404) (lf 8117450201319434911804))) (node (node (lf 80999653353768227677749252) (lf 9076653869361651826838) (lf 3350935) (lf 7305577260705321746440)) (node (lf 31337759285257) (lf 6241689613) (lf 7516618776) (lf 7748515293456293724172)) (node (lf 11275640964) (lf 15101305045) (lf 1116992771199516724) (lf 8117414159328276348964)) (node (lf 3154485289) (lf 136905775456441) (lf 860285396503117862) (lf 9003056051943247773766))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3154452497) (lf 16712114361) (lf 1044940128051331110)) (node (lf 85771571798154) (lf 3825655849) (lf 3293509) (lf 7305649318299359805448)) (node (lf 10537361547) (lf 1687696) (lf 136347495497752) (lf 945832893065281548)) (node (lf 30239724199943) (lf 778327) (lf 119852807815220) (lf 7748515306650433257508))) (node (node (lf 4630814725) (lf 32439284424723) (lf 2105591) (lf 990896933328093234)) (node (lf 88520417976457) (lf 136351858475176) (lf 3211625) (lf 9002893888271801679880)) (node (lf 86322065875085) (lf 64327672045637) (lf 85769423585308) (lf 6789203541226405904404)) (node (lf 57727112241189) (lf 7047258149) (lf 882810539452432392) (lf 1044942872669356074))) (node (node (lf 11208302727) (lf 33538661834773) (lf 3285391) (lf 1098983325056270396)) (node (lf 14161240211) (lf 12685099164) (lf 79167790186512) (lf 828739301008556044)) (node (lf 1319063) (lf 12618104422856248573974) (lf 102258474123308) (lf 882786895791685652)) (node (lf 128104447385737) (lf 1657395039200723048) (lf 990896930777956364) (lf 8117414170323392626744))) (node (node (lf 92368641532036) (lf 30239992635415) (lf 3211559) (lf 1098999268176199772)) (node (lf 954848892909928580) (lf 117661570228358) (lf 92362466721816) (lf 7748461250260765179916)) (node (lf 15100813457) (lf 51133398278219) (lf 837765192095268910) (lf 1044925280483098660)) (node (lf 33538124898341) (lf 16712130775) (lf 105014366650404) (lf 1044938474622894140)))) (node (node (node (lf 1138823) (lf 7583686673) (lf 16712016057) (lf 105015977410602)) (node (lf 9731956875) (lf 3825639465) (lf 3277139) (lf 891787497708011528)) (node (lf 14698111123) (lf 119861130461395) (lf 819740897712635932) (lf 8560280119092047478796)) (node (lf 88859811120682653817520134) (lf 1827023) (lf 7822257256844736544822) (lf 8560181053094384680996))) (node (node (lf 13221568645) (lf 92487031319405306755432466) (lf 8658034801) (lf 882810542673657912)) (node (lf 720655664502898824) (lf 855787295844221082) (lf 3482023) (lf 6936642381429482881036)) (node (lf 103914386137229) (lf 14832804051) (lf 92366493286440) (lf 8560090972305744085012)) (node (lf 7046766629) (lf 7047274567) (lf 990896930509520904) (lf 7231970451485188653106))) (node (node (lf 11208417415) (lf 64324987412501) (lf 3326217) (lf 1044942878508122180)) (node (lf 46731190542357) (lf 499769) (lf 6420223621556246741008) (lf 76970780344332)) (node (lf 1269903) (lf 16577650887) (lf 119852807651372) (lf 9002893894868871446548)) (node (lf 1044928033423917192) (lf 2007157) (lf 105013292908564) (lf 8117450199120411656248))) (node (node (lf 9597722763) (lf 101717107957911) (lf 3162419) (lf 6789032397843495747592)) (node (lf 3691192343) (lf 40136939708425) (lf 3490021400) (lf 7231970430594467725324)) (node (lf 417827) (lf 1810525) (lf 7822239238048180518958) (lf 7305712384087305895972)) (node (lf 3020201997) (lf 2039929) (lf 882810541331480612) (lf 9002902928456405270596)))) (node (node (node (lf 1089541) (lf 368657) (lf 2105565) (lf 127556167467050)) (node (lf 13892706443) (lf 3825541145) (lf 3318163) (lf 7305739390291907379208)) (node (lf 8043618171440365453450) (lf 119861130453138) (lf 954848888547016732) (lf 7231862348601457147924)) (node (lf 819750800968704134) (lf 2105569) (lf 860264503768612872) (lf 9003056033251550101540))) (node (node (lf 11074183301) (lf 12215279762) (lf 1056881) (lf 990896933730746424)) (node (lf 5570453523) (lf 1548349) (lf 3252619) (lf 6936714439023520940044)) (node (lf 6936696433977169445004) (lf 16443482325) (lf 95661001654316) (lf 828743700263141396)) (node (lf 7046766601) (lf 66528037642313) (lf 860277698176778252) (lf 882803388466102322))) (node (node (lf 79790579942186610048679940) (lf 31339638464533) (lf 3490073) (lf 990900782491205702)) (node (lf 83418980840616371454885892) (lf 680003) (lf 79169669398544) (lf 6936777489418304241676)) (node (lf 1564823) (lf 16711868629) (lf 954863182198259756) (lf 9002956945263654748180)) (node (lf 32438747504683) (lf 112434528969722038816768052) (lf 882810540257738772) (lf 7305793462074738245692))) (node (node (lf 1946296333) (lf 100617327796375) (lf 3359031) (lf 8559919828922833928200)) (node (lf 12282159239) (lf 6241738821) (lf 95665028186136) (lf 8560136003903971360780)) (node (lf 88255274414891845003001860) (lf 15101305051) (lf 100060390408244) (lf 9002839860469435924516)) (node (lf 104465350049934) (lf 16712130805) (lf 990896932388569124) (lf 8560280149878373056580)))) (node (node (node (lf 4630585349) (lf 925737) (lf 16443482301) (lf 882810542271004722)) (node (lf 1140957193) (lf 12416630952) (lf 3514795) (lf 846751501702889480)) (node (lf 33537050976269) (lf 51132995624981) (lf 1116978477548273692) (lf 8560027921910960783380)) (node (lf 1384489) (lf 942183) (lf 105012487602184) (lf 891816085010481194))) (node (node (lf 2617319431) (lf 31339638579237) (lf 17249018081) (lf 891817742196850748)) (node (lf 14161191059) (lf 4094074925) (lf 3187075) (lf 8117306059743079727116)) (node (lf 8117414155484147122316) (lf 16443416725) (lf 954858784151683116) (lf 846758098772656148)) (node (lf 128105521160359) (lf 2031849) (lf 860290892316508172) (lf 1098976173398507570))) (node (node (lf 92918464454789) (lf 64325524299813) (lf 3260709) (lf 127556167467082)) (node (lf 85771907383428) (lf 1613956) (lf 783705507516235792) (lf 6936804511016068513804)) (node (lf 6509830169) (lf 16644751572) (lf 7516782636) (lf 846766893926006820)) (node (lf 10994520700901422022666) (lf 16645005524) (lf 990896931314827284) (lf 8560172059089269456956))) (node (node (lf 86321394720907) (lf 9076653868811560468630) (lf 3506497) (lf 8559955857719852957704)) (node (lf 10330428900450345598996) (lf 1695823) (lf 136347495333912) (lf 8117450174931155845132)) (node (lf 11275640964) (lf 15101304989) (lf 102259413696564) (lf 8560136017098110894116)) (node (lf 385069) (lf 16712130745) (lf 860288695038050342) (lf 1044956066809086026))))) (node (node (node (node (lf 1106053) (lf 7583686697) (lf 17249018089) (lf 1098983323579875366)) (node (lf 85771370446980) (lf 3825655833) (lf 3342661) (lf 8560027915313891016712)) (node (lf 12550643867) (lf 1835152) (lf 756690502258327580) (lf 1044912086343827468)) (node (lf 56628540203047) (lf 1843423) (lf 123151745351732) (lf 8117450188125295378468))) (node (node (lf 9463472261) (lf 63225878470707) (lf 2105535) (lf 1044940128856637490)) (node (lf 9731940489) (lf 16644513960) (lf 3309929) (lf 9002902895471056437256)) (node (lf 103914386186389) (lf 51132995510293) (lf 837755300114546716) (lf 6936777493816350752788)) (node (lf 2751782921) (lf 7852564549) (lf 891817738707189768) (lf 1044943972181000234))) (node (node (lf 13355786375) (lf 64325524299827) (lf 3178761) (lf 891820491177246788)) (node (lf 14161436819) (lf 1564859) (lf 702640709660016656) (lf 846753699786473484)) (node (lf 1319055) (lf 14430134471) (lf 4832264236) (lf 7748515297854340235284)) (node (lf 128105521160329) (lf 7852679251) (lf 1098983321835044876) (lf 9002857885863061717048))) (node (node (lf 2885787659) (lf 11437512781245968695318) (lf 3162411) (lf 1099005865245966440)) (node (lf 116558702747780) (lf 13826056326) (lf 819747494782369816) (lf 8117396131735627300876)) (node (lf 303139) (lf 104576584825608357357961242) (lf 95662343880750) (lf 1098968476816850980)) (node (lf 24741897609229) (lf 16712130743) (lf 860285396368900132) (lf 1098981670956646460)))) (node (node (node (lf 1204359) (lf 368681) (lf 9445854497302812360888) (lf 107764957872170)) (node (lf 9731956871) (lf 3825639449) (lf 3408215) (lf 1044909887320309768)) (node (lf 12550627467) (lf 981902380739747986) (lf 837755296490553372) (lf 6567779561946705330196)) (node (lf 100617059377319) (lf 12987084341976450695200) (lf 963870383332311094) (lf 9002902910864219226148))) (node (node (lf 10000375941) (lf 102816619585683) (lf 8658034785) (lf 891817741928415288)) (node (lf 1204243) (lf 104466222637234) (lf 3178869) (lf 7231790286609372577804)) (node (lf 121506572181645) (lf 16443416787) (lf 783718698971414568) (lf 9002812830075578630164)) (node (lf 31338833158153) (lf 7047274535) (lf 1044940126038065160) (lf 846774591447072818))) (node (node (lf 13355901063) (lf 33538930286629) (lf 3293453) (lf 1098986074036666436)) (node (lf 46732801155093) (lf 1441222253529727008) (lf 756683909751963664) (lf 990868890009813004)) (node (lf 1564827) (lf 14430036119) (lf 123151745187884) (lf 8560181044298291658772)) (node (lf 8560118005452542083208) (lf 66528305913909) (lf 860285395295158292) (lf 8560172056890246201400))) (node (node (lf 10403029131) (lf 135802102669491) (lf 3195187) (lf 6936606350433440595976)) (node (lf 5838675991) (lf 57729259986953) (lf 116553870049304) (lf 846753700726145036)) (node (lf 1351717) (lf 53332555816989) (lf 95665028399150) (lf 8560090981101837107236)) (node (lf 4094009357) (lf 66528306077753) (lf 891817740586237988) (lf 1044942872669405252)))) (node (node (node (lf 872488965) (lf 925741) (lf 2105533) (lf 134153237332010)) (node (lf 13892706439) (lf 8120639529) (lf 3440993) (lf 8560117987306438590472)) (node (lf 1286173) (lf 1744981) (lf 963856087935975452) (lf 7305649324896429572116)) (node (lf 100067236446375) (lf 1843361) (lf 860268901815189512) (lf 7231970444888118886438))) (node (node (lf 13221666949) (lf 12483715218) (lf 1056865) (lf 1044940129259290680)) (node (lf 10134659219) (lf 4094124085) (lf 3375481) (lf 7231862344203410636812)) (node (lf 8117288054694580748428) (lf 14832803989) (lf 819750793317302316) (lf 8117396136133673811988)) (node (lf 101716168335525) (lf 108807751488355205487820840) (lf 105012756037644) (lf 9002893911361545863218))) (node (node (lf 79791760605864921497911300) (lf 64325255864357) (lf 3522847) (lf 1044943978019749958)) (node (lf 83418980840616371656237060) (lf 5704851525) (lf 954842291477250064) (lf 7231925394598193938444)) (node (lf 1564815) (lf 16711950551) (lf 954865381221548076) (lf 9003001981259928535060)) (node (lf 32438747488267) (lf 13724904574675183108148) (lf 891817739512496148) (lf 882808886024241212))) (node (node (lf 3020038157) (lf 135801968418983) (lf 3424567) (lf 6936642379230459625480)) (node (lf 14429905047) (lf 5033730061) (lf 100059182432280) (lf 9002857861673805905932)) (node (lf 88255274414894044026257412) (lf 14832853205) (lf 954863182198259764) (lf 7231970443788607258660)) (node (lf 12752117926) (lf 136905775554745) (lf 1044940127917113380) (lf 9003002007648207601732)))) (node (node (node (lf 2483134469) (lf 7583637521) (lf 1810621) (lf 891817741525762098)) (node (lf 79724190736521) (lf 136351858475176) (lf 3539297) (lf 7748479262460251439112)) (node (lf 51129237020685) (lf 64327135158341) (lf 819740897712701468) (lf 9002749779680795328532)) (node (lf 2751782949) (lf 13060808270625687224354) (lf 860285394489851912) (lf 990895278289027114))) (node (node (lf 4764803079) (lf 31339638579221) (lf 3162371) (lf 945860937725395004)) (node (lf 12013723795) (lf 4094074909) (lf 3219847) (lf 8560027917512914272268)) (node (lf 8117414157133615890572) (lf 134704470204565) (lf 1008901980485435436) (lf 8117414150532183326740)) (node (lf 128104447402121) (lf 16644907176) (lf 882810539720867852) (lf 9003056040948131495986))) (node (node (lf 79174032212100) (lf 64325524299797) (lf 3309861) (lf 134153237332042)) (node (lf 954848892909928580) (lf 14228693124) (lf 79172353982480) (lf 7231952416195958210572)) (node (lf 794657) (lf 16644833494) (lf 116555749425196) (lf 882795691481841700)) (node (lf 3020251173) (lf 2023543) (lf 1044940126843371540) (lf 9002893916859104002108))) (node (node (lf 86321394720901) (lf 1515577) (lf 3547567) (lf 738665108498317320)) (node (lf 10330428900450345598984) (lf 122059683840142) (lf 100060390408216) (lf 8560172032700990390284)) (node (lf 1351812) (lf 14832803997) (lf 954865381221548084) (lf 9002857874867945439268)) (node (lf 3154485265) (lf 17249018101) (lf 860290894061338662) (lf 9003002015344788996178))))) (node (node (node (node (lf 1138821) (lf 385041) (lf 141303956185273) (lf 105015306240042)) (node (lf 85771571798148) (lf 8120639543) (lf 3162443) (lf 846751500763217928)) (node (lf 14698127515) (lf 50033618231379) (lf 783712100156801052) (lf 1098955282677579788)) (node (lf 88859811120685952419553314) (lf 1827035) (lf 7516782644) (lf 8560172045895129923620))) (node (node (lf 10000343173) (lf 92484965266054652776169490) (lf 2023615) (lf 1098983324385181746)) (node (lf 10805715085) (lf 33539064487979) (lf 3285391) (lf 9003056017858387312648)) (node (lf 103914386186381) (lf 64327672045589) (lf 783718697226567720) (lf 7231925398996240449556)) (node (lf 7046766631) (lf 7852564517) (lf 105012487864328) (lf 6936804531906789441586))) (node (node (lf 11208351879) (lf 29140480991253) (lf 3211529) (lf 945863686705791044)) (node (lf 1220629) (lf 1564855) (lf 702640711539064848) (lf 882782497342308364)) (node (lf 1564833) (lf 16577650899) (lf 116553870114860) (lf 8117450179329202356244)) (node (lf 828755251310133384) (lf 7852679219) (lf 860277698713649172) (lf 7305793459875714990136))) (node (node (lf 5033271307) (lf 11437512781245968597014) (lf 3195179) (lf 6051162634893771505672)) (node (lf 1237015) (lf 14362927238) (lf 1116985074618007576) (lf 8560117989505461846028)) (node (lf 319523) (lf 122060556427474) (lf 954858784151732270) (lf 6936777502612443775012)) (node (lf 33538124898317) (lf 16577650871) (lf 860288694903832612) (lf 8560235109484052758588)))) (node (node (node (lf 1204363) (lf 3020234769) (lf 8255135803) (lf 108864469516330)) (node (lf 11745239183) (lf 8120639541) (lf 3490135) (lf 6936804508817045258248)) (node (lf 14698111115) (lf 117661972979858) (lf 85766739165212) (lf 6789140490831622602772)) (node (lf 96218610196615) (lf 1585337444088922144) (lf 1008922872280514644) (lf 990882084149608484))) (node (node (lf 11074117765) (lf 102266796662930) (lf 1056889) (lf 105015709089848)) (node (lf 3422724115) (lf 104466222637210) (lf 3277173) (lf 738667307521572876)) (node (lf 121508719730837) (lf 14295916693) (lf 783718701655769128) (lf 6936804515414115024916)) (node (lf 57728185999397) (lf 6912794663) (lf 1098983321566609416) (lf 8117414167024857743410))) (node (node (lf 13356032135) (lf 33538930286613) (lf 3293461) (lf 108864469549126)) (node (lf 46732801187861) (lf 565315) (lf 783705503087034384) (lf 1044912086343565324)) (node (lf 1826971) (lf 9076798001593970114710) (lf 7516618796) (lf 9002902902068126203924)) (node (lf 1044936279962468488) (lf 13724918087124272316500) (lf 860288693830090772) (lf 8560181064089500958776))) (node (node (lf 84671925944459) (lf 135802102669479) (lf 3227955) (lf 7231754255613330292744)) (node (lf 5838921751) (lf 57729259970569) (lf 7516553240) (lf 7748479264659274694668)) (node (lf 88253503491431971867082756) (lf 6241869909) (lf 1008901981559586862) (lf 9002812838871671652388)) (node (lf 33538124849165) (lf 13872528070710259515448) (lf 105014366912548) (lf 8117513256112264724548)))) (node (node (node (lf 1409359877) (lf 7583670289) (lf 2007261) (lf 860288695843356722)) (node (lf 13892968591) (lf 8120639513) (lf 3473761) (lf 7231970428395444469768)) (node (lf 33537051025429) (lf 51132995625029) (lf 1008892084880769052) (lf 7748371182666264117268)) (node (lf 95668787273862) (lf 843877) (lf 860277697908342792) (lf 846777889042399274))) (node (node (lf 13221798021) (lf 102266796662930) (lf 2105593) (lf 1098983324787834936)) (node (lf 10403094675) (lf 4094124077) (lf 3424633) (lf 7305649320498383061004)) (node (lf 8117414157133615939732) (lf 16443416773) (lf 837765192095219756) (lf 9002839851673342902292)) (node (lf 128104447402149) (lf 108807456308923179341512744) (lf 860285394758287372) (lf 8117459203021131530290))) (node (node (lf 79791760605869319544422404) (lf 64325255864341) (lf 3178789) (lf 1098987173548294214)) (node (lf 117108525670547) (lf 97926681115941660810297348) (lf 79172353753104) (lf 801717704452358156)) (node (lf 8191210140627507527822) (lf 16711950549) (lf 1116994970222805036) (lf 9003056024455457079316)) (node (lf 10994520702001000833058) (lf 13724918087123332661300) (lf 105013293170708) (lf 7748515319844572790844))) (node (node (lf 3020136461) (lf 9076653869361651925142) (lf 3506487) (lf 7231790284410349322248)) (node (lf 963870385950048390) (lf 6241738765) (lf 4832264216) (lf 7305793435686459179020)) (node (lf 1376421) (lf 14832853149) (lf 100063074762804) (lf 846766894865678372)) (node (lf 12752117902) (lf 16712130793) (lf 1098983323445657636) (lf 9003056050843736145988)))) (node (node (node (lf 2483200005) (lf 925713) (lf 140753864720572) (lf 105015306436658)) (node (lf 9731956877) (lf 16644513974) (lf 3162467) (lf 8117414143935113560072)) (node (lf 51131384569877) (lf 46734814781461) (lf 837755296490618908) (lf 7231871355800711905300)) (node (lf 31338833174565) (lf 7852597349) (lf 860288693024784392) (lf 1044938474622779434))) (node (node (lf 2617434119) (lf 64325255864371) (lf 3219847) (lf 990896933999181884)) (node (lf 14161207443) (lf 4094009373) (lf 3416479) (lf 9002749775282748817420)) (node (lf 10551960966120767406094) (lf 9003002017000365523092) (lf 95665028186156) (lf 9002857866071852417044)) (node (lf 101716168319113) (lf 7584210991) (lf 891817738975625228) (lf 7231970454783723536440))) (node (node (lf 92368171745412) (lf 64324987297813) (lf 3326245) (lf 990907379560972370)) (node (lf 116558702747794) (lf 47834058006599) (lf 954842293356625936) (lf 7305739392490930634764)) (node (lf 10805813393) (lf 16644833492) (lf 123152819290156) (lf 891802890870800420)) (node (lf 4094009387) (lf 8121147447) (lf 1098983322371915796) (lf 8560181066288524214332))) (node (node (lf 702640716170477700) (lf 3825655861) (lf 3195205) (lf 6936714436824497684488)) (node (lf 6107389979) (lf 15101190289) (lf 100063074762776) (lf 9002893890470824935436)) (node (lf 1368103) (lf 794719) (lf 1008908577555300404) (lf 7305793448880598712356)) (node (lf 7583686701) (lf 141303956283577) (lf 882810541465698342) (lf 7583686701))))))
set_option maxRecDepth 524288 in
private def p13002 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x178416d44b5813607ac25a45e1858e0b2400281988b930b1c1648599809e0662238c04505cd031616282c7018a08da19cc3c7015e0ce41148471088e113c25680d10ae70a5c1e94339850e0a14068838d07a502b609582c2802702b42e480130bc20b1416385730bfa0ce412182310bf10ce600985e1067215ce40882c5028e053420e87f48673004c2f08811058a051c0a685fd067204cc28f82b70a110ce616282b9057e150a056c01300661782009c81b0bf2004c11d85fb049220743024013802602b4163840b053d02b6009881b0bf202b40cd82c70c060e8c38c85ff0046059422d839d0ae60bbc2cc829f07d6100c30283c707a60ca418a831d0b92180401383388ae70b1416385730af6089440e8605053e0fac1e8481d858e203e201829e8feb04d41614719815a05b401581ca8b0f0fac14f457985d20eac2bc4565868a1c62117c5650412161a009c5fb058e13ec0098401045d0ce605d80e0845f05b40e480ac82f70b1c0bcc573050a13da009c5fb0c0a05e42e4817b0026008c19c85fe82f717ec30282c709f605e42e480ad103617e41e383a707d6066c0b9845b073a0f4c18a817b0fea009c2ff80e1063a02ec300417b82da071c0564179858e13ec056881b0bf20f1c1d383eb0336007c0b9845b073a0f4c18a832905b217fa056c0ad0bc2207416388230a620b2441640ad90460b1c164881f02f217e440785ff1052208c163860502f617240568021065220941e3822908e2111c22784ad01a20f4c14b882082f30b14163822f001205e2412c81b049617e214ec825053920a64158605074e0e94414482b905e20ac2f0482f90460b1c164881f903e14c4416c2010ac120ae4158603075217fc200833707b500ae01582da90570e8c1d088298bc2203c2ff40ad858a0b1c05680af045e17e2411c2c70536208c2fd882785060a142714825884a0b1c213829b0819207640d85f9058e2072411c81b0bf20b1c41185e1103b08ec12485fb103a1812411c81b0bf20b1c40f8605047e208614d85fa903f206c2fc82c702f6172411e85fb103b100c14e481b858a0b1c1184193858e0b24021819282df007c0b7447380ae11cc0b9481987c203bc1334421892a125c25b844107e210841e140c38512030a40ac0f5069d030e0758814817f030c05f8156902f0bf41804815885a03f60ad80fc8ffb001400580848fdf0414155416186f60584409458985ce0bf22a8c4af06051406013805c8983040406b8134897f02e411744bd86260cfa04bc09703e512ee00680da897306340fa44af812e07da1a6c48b01c10136026834d05cd12ae05c80e0895300a40be44a78202040c3e8449f8202040c0084273817a09cc119449b86760382249c0bb065e0382019c03302f912460ae8435071d1226244858881fb0e3c25c80fc891308542a8447b859a114c07e4107820e0da209ec47b027a0e3a23ec08f03ed114e229847a8703031411a41a18032068206fc28901bd03fe1c080fe88f3006c280416582ca12f222fc0210981110e1d18442844f05ac113416f82ca05ba0ebc16903ad076e0b481da83b305a40ec42f185a20bc20c5c1670315061e0b381868313059c0c4417382ca05ca0bac16502e908ae0b5822a827f11f409f44538936114a22ac47908bd112e23c844a889b124c2264441895612a221ec4bf09210e7625384ae870712ec1c1434389760d0a1c4c4bb09110e0e24f839c827f115409f40038882000a1a1c43d00050d061c1834086130e0c1a142d385a60c221c3c15d06fd00d601a833883eb0b240fa42fd87160bf21b3c38706cd09e6163827884f70b1c13d42b1858a0ac2156c2c505590aae16282aa869f0e241a74369870e0da2072c2c701c900c601882da867b00d419e478381f612e624a845189721142247c49b091d11d625c8474881f0cd4031438d889e12c216bc2cf05ad0dfe1bf843507190d96014817886430c843f740ff81fe103c18383648e2f1c5c3c1871306361e121c7c37f071d1fd601582dc896f12e425b47918eaa1fd418f87fc8aaf0afc15c8556845305ac114471981760c3a38bc7910e2e0c5c38c4791864a0c7c3c844a5894a11262498448855f0b141574813820a04e22bcc3a10771140617783a105ad13ee28084fb050a0a5c2bc44fb8a0213ec14384f48907124c241444f8926113a408c02f02f9203e01b8178901b10dc214446b80d20762223c4bb08d505ee019817a810f111c23f40838106001c043449988f604f624d8498827704ec0a0813c8983092c19480af01a512f61d181728343068425ac17100aa11ce22c8447897a111a221c1ab03ba05c213bc443095e0f52072c3e701ea09da06fc0eb07be099c1f88473098212d2031c0e50012037a030c063000a0182405c3bb10130fdc20284288947036c245c0b7016a055a230c48b08c107de16481f6890f12ec243448b89761282232c4bb08c911b6221848a887f10fc251446388c612f42364807897a118a19ec33d05b907ce16481f288cf118c25e846686730ce416e44b389761182234c4b308d103ce05d832f01c503c607980f100211f4602c805b00211406147827f051a14023e5c143029204e23e4c7c90f960bd43e847c985ee0be43e44805828a052c09c426984d20a7a0b8c16502e1200e36986b304921bd2400c0470096055a3ffc15d0599) (ReplayFast.packedGroup 6 0x2c040407f8012003c03f4099878a0f52043c1c5058e102c1514079833a004a02bc27708b5014e0c28382807b06740b9403983e21832009c013058e0b242f08165032a06dc0de803d00ae014c03c80390046006c2cb4039858e0b240cc800d000a06540db80390bee14c41e6809880730b1c1648199001a00e40028195033606f42e483a9010e093411d881b0c3211fc2ce862705d6026409584b50b6d026619d80e2810f0ea416382c9032a066c0b9845d09060b1c1648199001a00140ca81bd010e126c2d74087858e0b240cc800d000a1724043865705d606ec16b4087858e0b240cc800d000a126a03cc05300ae0b1c1648199001a001424d864c80a7015c01e80530c9a0b1c03c4053858e0b240ca81bd033200340058039000a066c2e4808700a601e42ef405380460ea4129817308ba113c224809901f2034406a80af022a0314029859c81f303e41dc85ae818b0b14163823681330ea4129809905aa06b204cc2c700f216ba029c1b100a6026403f4087858e0b240ca81b70bee01e620084fa80af00f416382c90332002c01c8005032a066c0de81b70b9201e414883a500ae17b42cb85c705d6006c07c8329079e021c16b4057874a0954011817308b60e7402b80c501f21754175817a818b0e940a984270b2a0ca41f68391018a0d3c2d4835d078a0ce61f583d2818b165406283390b39015e1d2802304aa05cc22e8449089e015c04c80530b2a0ca406880af0162167406285a880af0e94011825502e61174224844f00ae112c1f6405780ae06c4175807f0baa045419480d4852317ac2d185d3074e095400c80f902e6117422480530132026c04085bc80f300f416382c9033206540cd81bd036e0f2c2f583a70b46006412a817308b60e7422e8449001a002c01c800500f20f440298099052201fa1e8c255074e0f44148c12b05210f4606e831501ba0cbc32383c50ae501e61d385a3003209540b9845b073a1174226800d000a16f40f5809b07a2115403c811501ba0f5419783c50c8d1156032860c87a3003400281ba87970b1c1648199001a002c01c8005032a066c0de81b70b920f2c0dd83a507da006c23c82d707a2121404c84550102169412a81728b4b026c2d94531859617a223cc2eb0887194c179864e87db16ac17985a687970b1c1648199001a00140ca81bd079604b419a80e287a3006c16b808700a90f2e0aa81470156112a0ddc31501c106c602b805305d6026c2df403d858e0b240cc800b007200140ca819b037606f40db85c90bce18ac2cf862d0752008c17581b102e21174224848300aa00f416b809900fe0ee431b83290646173c0968632877310041dd41b183ba18220b2c0130362059201ec62d0b7200f4221429d87d613ea0d8c2c705920664002817c832720442de41658bc205940c983a3074217aa0c9c64b075217d20b2c5e10026064c0b285eb03620a74201819302ca17ac2e485ed0bea0ba40bd85e68757209c298429d858e13ec14e41b18bea0b1c2fb81b109120fb414ec29f0bcd06c640d85e50bee0f1c0b585f5084a0b1c21383eb081a0a6c2e485ed07560b3c0cd8579070612820c9c1650b92109416384270592064c1dc86550c8a195c16780230796103414e85a5036205cc22e848308f20c5418e83290ca217540cc80bb000a03821e5c5c9058e12241f6829f0c590ee61dc83cb07a20b1c27d829f0c690f461e58665103618941e38023084a109c1f5840d0b0e066c0b9845b073a0f422c3c2c7053511ce163829e879f00f402b43cb85d20b2411743b9884a109c325864d0772168c14e862b081a0fb42444291859618e20d7c043033106b600f80f9035a11ca0c9c3cb02ca0f3c30281930b0e0bac1488613035e1064320444381360152148c023059e06c40b9829108b211e421f84428b0f0f2c30281650b921954177860f0b9206bc20c863a835f0b14153857a832717240d781930b4a0a743168419059618ea0d7c5ad053a18d420c82cb0c81064e1e78587033606bc0c9881d0b3d161e17480230c0605ca1e7c5c90c8a192c20c86390772168c14e82cb0c550ee61d582c703620064176817308b210fc1dc83eb09f60a7c3154165903605942f5861b0c02090432684190c71059640d85c9058e05942fa85ed0bca0ba438c85e7053a165c00d87f50bee0f1c12285e9083a17cc19182d709020e742c383ce8feb059440d85e50e3220742f34719847e08e42fb861d883217a21e6c12f025617cc17c85b282cb0f343028241048e08ec30e81648c53001400680e08c3b106440e8628853b06e40c941658c3a008c2e486570cca190c2ef863707560ba414e81b90b5e00f40b282d7062a018c097812b0cc60be42e2461d83360b1c0d5829b0c69181640d85c90c4e11fc3128605033606c40c9859c8c0b1874011860502e1187630381e308321862302c2e90c07117422c8483087e0b5c221c579062a0fac1ed43cd8046206c2e483cb0492095430b861d0c4a0ba414e819b0886117422c8483087e0b5c1e685788887110c303429d858e0a72300c5eb0bff092430d45fd88b210fc2bc447f858a0b1c118861c88970e44182429180320eac176803d090a11fc2258455087e01540b88217076d0596163848508fe112c22a843f00ae05941dc829107d60a7c31b45fb87d60a7c30b45f98686115c0b945e18026)) (q (ReplayFast.packedGroup 6 0x7ac0d5817081670eb401d81a90311000e16881530166000a0a9c36302a502e605c8234827f06fc1b2400388da000a098c2770901046619882d8806f00dc16d4117871a0f5208ac1f10311035602282e28163013c173408987220c02043c35f00f30f8c1ac406987ce205202bc2c102c1014e00e80190cdd00e60078084800316dc000823b007100f60ce817080030cec00085bb0836170c1d48023002616d401e85c1103a15942dc85bf04c2067c1d7804102e6062c4038458807b0c5c0598086800306c401183a902ea115c23284470b6a004c153800104c200e640e85b88003089c00081da803f03cc40d8053003e00e402b80b1007a090412385d0807b02c41d48023062a01e42e8803d015e115c22e8389089e034c18a832d066618f4034863e80f302c41d48023062a004c163803d08ae11741c4844f0112098406a80af01a6203c03c40d580260b14164813081630ea401185cd0c32096401e845d089e02c408f81808113051c0a680d480af0ea40118147029a059402b86190c4e00f422e845b089e0e7404480d582f60df409b4089862a022404c8620811318642e681150b9a0c5406a82c70111045608f816681130a142fd83d680af0ea4011831500260b1416480570bbe190c2c880af007a117422780d3022a047c08c811702f6198c13182b90ac6060c0448379027e15fc24e837e826306542e54057878e0ea40118057007900e600f805301e6206c01c8419062a0594098845b073a117422783a900460b14163816f0586045406980af0c4e185c27d83eb07ad0606199862281630c5406980b1065a1882098c3a9004600f203cc315065a0ccc318863300d30dc40a9403981e6014c18a881b00d216dc2d8803900f2171201cc3c7048e00e4009406981e6007c0298315103610640b2816f026201a431182f30c3d01a620c8013059201a430a81dd03e214ca034c069002505be0b283a9004617342e585df078e015c0ee817482cf0cac3114165844a173412f862680f30b1c0b2401f80a60c54079881b0c36174c03c801e82cb0f6414f4079848e004c20c864d00d30f1c01cc19d00f1007e30d80130ba600e4130862b015e091c00f863900d200f41cc860d03c60a9c0b7822b030211bc23481d680d318e430d85d3015e091c00f8315058e117422d844f073a034c08f86490666193414f83a7078e0ce201cc013033a007c12380af002600e40b2405380a601a40b385d282cb059422b817307320e5c1148463030d0596259844702c9059e07981670b7a068c20c864c83470c9c3248131826208da0b3c0f91036186c12382c90acd03e630681f1002501e600f83a700ae05ca034c05301e6206c03485b70b6216d4057824700f2021e00982c5058e0b242ba857d03aa159a03cc3250652170c20d85c480d3074c03485cd064a0ca4311841b0c4d01a60e98223034601a419283230bba01e42ef406983a6088c0d18239065201a4331866100f310041ed4069865202bc12382230752008c167801302ce01e40b984570836199407c80870b5e00ec1a180690cb903e600982c7059218dc13080f88473004c2ed841b044a177c0ce831d0bb20ea4011801302e60a7422b83af090e17541a282e105ce0bec006830d06c2175c03482f08347004c0d183ad052208e42ed829d0836177a14ec3a900460b3c0098167078e09240b9838308ad08e600983ad03460ea401183230bbe20742e78261047605cc22b84b304710a4600981a30752008c1638247064a0ca40b98457096608dc0988663101e004c1d6863304c208e60f88186846f0b1416142238b960c941948611083618520e9c1d30b96181c12382c90ace07ec2a341d383a6004c20c85cd0c4e097c16481f10acd074e20c822503ba074c00982c50592155429d822303ab07540c142258492091c2ef41838752008c16781670302060c2fc41d3858a0b1c164858b0ad6074c2a9415381660f24169405381e6206c0a9863900460ea430c85d1048e00f422b82cf00a60c94194863f082e190a029c01302ce0b1416382c90aea15f42b3822500a506ee2a182b90a1106c60f185b482a703cc40d81531036186c1208013058a0b243068195854e065201ec03d0025054e162815303621734120857d054e172a0d8c2c504b215f415b854682a7054c2e683290c4e0c9420b862282a7054c2e58329064a185420b8610835b100c1ed418588160eea0a9c241054e0b1416a857a81e7206c2f5815301e617a42f385e5035a09140c241ad858a03cc2f4881b0bca178c1538013059206560f8856281e7206c2f285eb02a6179c2d982c501e602b42e340f38b6603cc0d684b1083217dc1e3824b032906b622781ad083217da0d6c2c508be04541614195874a0f52079c0f3063a061640e85f682a716cc0a98531030a03ce2f882c501e617cc09882c281e70c942e3802d01e5061618e83170bee106c2f9417b858a0b1c2b882b90a3903ce09580f282a7179400982610b66054c1d285f7030a08f40bd85c6830b178c0c282a70c39061616282c70ae1054e2f2801304c216cc16381530b8e05ec2ba85e502a616cc2e3817b067617dc0c2832f0be106161e3801304c20b1c0598229088e12b414e83d282f70b1411c80ad0bd105960c3839b0451054e2f2823d0026098416382c90bc603e60f8856081a300240078080818b) (q (ReplayFast.packedGroup 6 0xf7e17787a484f30f9413c428787be0a1c1f744798f921b92237c7f30dfa0bdc3f643078dd60bcc37640ef860e03ba153c15b054d11b61be833e88d70de41ae4221811e0882234c301060a119e04882fc88c70bd43f2433d8f761b6417a87b4829f053c21442b5867a0ad221ec7d905ea1f820cbc19708c610f2121c24304b60ad2121c2430e3a09143864243848609743b7446388aa12bc0cb4461882610a221ec1f3011e01820cbc1970879117e1f3847088bb0d5406a444b87c611c2222c2f905ea19620d4c44b035110f60fc822704310db61b681b0881f103c142827f09f1103e2bb828d09fd08e61f38238835306a43c4407380e6134a19ec24904b6097c39242b5856a091c12c87b0856b1cfc120872c844306340f941d9867a0062056c2c50159000600085b281ef03dc0ab41a982da112c3da82470e9506961d081a88327127c09940f9858e0b2429982210a69006616282c90032183407c81df021f14dc15a8532803318e4306801903ba0e5c2f540198026064c2d181a5007618e407c860d083219341cb85eb00320764087801e872f0b140a3814d00660b0c4088448832718e40c984a90c7203e4164860d03c217ac20c864d03b2174c12f853283b30b1416382c90a6612fc2ff4193858a16f40c980ad003d062624581a2821f0194087839702e306240ec410f82e2115c23281d8820b11140828813026e00b425540fb887a1232066c0cd02b603ea085c10f0216004204cc3a70632096c04c405f8052017a096c12d081d00f61d4803c87bb0b1c1f2842884cf0f74133817f03e5115602782e488a70f8c206427784ee07ac0ee86d0889f20040cc444b8896097c1248726889b00c401a8134870f1e843d182ed0d1101ce03a8072819f11341c380ce889b1a1434082e90d05112e389824b0ed107560af81d50893107409a4447826a01c400f42898fae1f9c177869c84cb09942a742138512087c109855c84230844269821f0ab50a2626f821509a9068614481a0859b0f9c166444585821fba1f6c3ed03c607bc36343d787ae1aca220c08f015510b633582ef0db9106e33882e90ce50fc617782eb0ff10fb63ae81e70d690f5e3ba82f50eed0f560f8816e83530e943c9416f835205ba01cc00900710f4e3a8831d0e8d0f46175870086d30da4189407f86f2107a02ec07f07310096012805c832b0ba40ca436385e60be43824263821a0d8a0a1c14304c50f3e12187a8879b1f14397824b0f4d0f2e14b828f09ed0ae61e58523057216021e5c2bd056a1492036c091060101ae036806b02ad012602482e4879302ac04781f8859f03ac1ef82ce878712a40e7439b851a12220ddc1bb057a0ad4286414984f605241584399805a036a104c2090a0d0e3e104853a871b082429940cf8f160bac3c340cb819613ac27680cf09c10dde0fd821309b10d060bf81c8841b08340fd852c861f0a5c14784ea820f0ddc083407380e6143a11cc0f504f503be07783408197032c11c850881970324065854684ef1d940f086be830f061c13b830f0f250e2e1c586b103ba1b0a1c5c1eb03c21d621c4c1e10d690c3e125825f0ed90bc60af818084570a1c11541a181d60682112c36906ce042c187415d876605741124277830e1c6a0cac19505e108ee1b98368840f072c0c6829f03a10806169823b040d07e60fc833304ee080429f438785de0bb43bf438586720986130855a870713a410484ee86ff08540fd84f281ef122c07b4225886208941c740fd886203f21b8c43506c10b46104853c840f135c103853e859b03d413c42298cd21b2417686ce801b003402e4203859a02aa0fcc33304ee14aa005c1f9001614ac26b82030a7d086616882290a56086426b434f86be0d74195834e86c704243e842d3842a0b4a1b0c15908f50bc63c6871504961daa108c21505e107e60fc821703fe084426542d1842a0b4219cc21506710cce10a833286870bb435b433983f615b2088c11105610cce10681fb0a5d065e0278196861b0eb40598461076d0c2609e858e85f703b4075858c841f1a9435382e90d4507e610784cd03f2136a107c1fd041e14ba178c21309b90b7e0fd856885a7084c0fd84da85a3084c10684cc859f114423a84b7034203ec12583ee859b058c180421d885a08160ad838e8017002c102821d099d082e07580fc8313119c0c4400b8992082c2934007800e002a153c783071d0a7616f83088523087c26142778412086c293413d82ba04f2132c21f09a1098e0a880aa83630e1c24c81b0827b10d409e81b080ab129402a4261841214e211dc209043e133a05fc0bf062508e60668512846f100c1af422b87be0fc2114c21f04361322113c08f03e5089624b84410785088e244828d09e1002e005805c83b705040a580aa82df006c177803b016605bc02a41d7814a009404041d582be04ca0e9c04505c9070e0af80aa82d7082c1db400382d6000a000c81b0001014e011805282d305a423541b1886a1ffa071c48b01c5068e01380e083430f7c132419f82be02340ab4195832a0924123874e832b1ca412f87b8830f061c3de825f0e55061e12482470ead060e0e18364800300042de4181871602440ab417b870a0e2c180405f837e017a0bac13105ad05be259844482cf04ac20f416584660ac20b0c28d01f6114c16641538076068200ec01d0746) (ReplayFast.packedGroup 6 0x105420c827481ab12a40ba40bb804a017c19c817500b6074c05d82ff02ea04fc1ab835505ba03540da40bb804a017c14c827d06fe05d402d81d3000e085405480a105b610740fd805f080605d409f827d00b60d4c0b78177094e07540d1834d017609dc1148323063a197a0bbc007027e018c1618177058a098c0f441d382ea02940e94275881a0f940cc41fb85f605d40288025000e0acc0fd83710add085e078829e83a70094169405f804a08040ba802b004a017c0038415067202140ba805b02fa05d402c81c902fe004c13a82ff03a606d60da822905d2085a13ac429004a07240cc827507bd017e0038419082a05d402c805f004a0ce4165829f058e10a413883e708be09b40158175000e061c1ae816301420f4c0928156842f085c0ee81eb0d910216052817480d701ac04242b18212055c05e82b085bf0d2c1ae4229845207740f586c6836b06d40ee81eb0d9d07d60a381550155044e16b806b022505d6012833306120b4c0ba81f505ca001a0fac175004a0ccc0e582df03a105d60ba8037004a0c2419c8333039616640fa4175804a0b4c18481db06720ccc003831f00660754161817505610c960af8134863f00940e58599061b033c0f5825e8613204401283330396074419c830905bf0b7c0034309804a166401880cf03ba01da172c2c703b6105401981d508520b0c158827504da073a16fc41502fe004c137842885af029c04f81568597085416f4025804a11f410c41f583ea07ac0f081b5042e0bb433e425f84be106c17783d084f30f9c1ae425f8dee1bf4176866e84530e243ae42178d6e07843af4207864a0c5a0fbc31706521e420fac22903ba06d41a1866683e70d641af41ed810e0cfc1a3835c83d30d240ab41778e2e0c5c0f581e902ee1bfa0f4c31f06521c22012c025000e00cc408817d001212e40fb814b028a11240db41df83be1d2433d82eb0e99077e0ef82ef05d219e20efc67705da1d020dbc1650585063e1fa83ff0851009623e81e90392063c0c681df004a06da0f4c1df037207d20efc1d1040e0b2400d41b7842e0e2a0dac76303c21af20bbc3270df505be00382b3042a0c2204bc415085100a614f801b87f610242144007800e05dc207801b00520e1c24c4029881e001c00d81c102dd006e003801b081e025c0be803706ee0b5c014830d04bd006e003817d0052103c01b81df03da19a436386cf05de006c0da816f859607a204bc279000e05f400281b7012e0b94216802902de00dc23e821103e60f5213cc00702fa00a4002816f006e120402a84af05c9010e37980430dd505be0b7800702fa00140db809705ca10b401481ed081e00dc23e8211076e07ce0f9815104f2085a0b7c42d000e05f401481ed081e00dc24082cb02dd120623e8210885b001c0da81f4881f204400343df81ca0d721eac68f0f7e0bac3e043b78cd61b7417586de870f16ec0f0860a86ef1bac0f0879885af1bcc0f0879e83ff00642d082ef0c81045e30583d50c81034e08b80d280ef0e1c03b83df0d1501de17482eb0d1901d603b8075098d015616b80550fa505be21686e68037077c0f686c10d9e19a4363816f03fe006a12fc68703c219b20f4c1e903be07b43614217842a103a0fec17f002609d421441e98db607843cb41b388fa15420b7c01b042e05ba02ac7df05de1a62022c7c504be1cba021c2ef0cd9001e003847d0aa2001e0218007008a015401881b303d2077c3b1830d0cf907a6003804500aa00c40d981e90671001e02a80a506ee011402a80310366001c0f481df0ec60bbc33e41e98ef60bbc33f4007800e075a02ac04500aa011424141b38eea077c3ae405583be07b4357401b80760eb40d9801b07420152022c04500870614021404583ba07a40fe879f00621e6402280a50d0e0c361778338808b07f40ee81e900621e7c3cc837705d20bbc3cd8687008a127a0fec1e90901015618683b703fa01521c6c2570ef9010e1c683330086128c0e885e90931128e1008043071a1d6c0f080a50d65010e1c681dd0086182c24c4043871a120419981d10392010c052849f804a1202040c06b01010e36165838d03d2077c3ac438d8ee207743cb42b5871a153a13cc2790775092e08681090021012e15a824b0e21011e025804702ad0f4e0138496862f0f4c18b875306461d1218bc31706321d2a1e9c3d30ea90ff60ab849f092d05ee0bd83fc88c305ec23040f782f603da1a6c17b069912760bd8808831305ec0c4406b82f601aa227c17b089d0f760bd83dc81c705ec071419f82f6067a24dc17b101912660bd880a892f05ec251448b82f6122a214c17b0851055e0bd8156817f05ec05f448d82f6048c2514023878a008a223c005097505d6119800902f9031600280c480470ea4011831d02e90cde0a68147088d092e3be824b0ecd025604a801081f71ff405540ef81f603ba0a7c14d029d090e1598242807b008c01e422d821208b20d2c3a903490b3e19b82d885030a04167422b885e08aa243c23906b9121615882c281ff08e41ad40fb81f603fa241c6b303c21d6a240c1dd03d61b1223fc34b05cd08b611682b087fb0fcc1fe8428869f03d41f3834e85af0b5c34b82ed0fb50b5e17582e90d4106a61d282d6832b0bb43e34187835206540c3447b8d260ba434a43ef85d60bbc3e740ef87c203ba1acc45306b1)))) (q (q (ReplayFast.packedGroup 6 0x31606283ba80830ebc02040c580c2029417f802b087606f41ab835507ee10040448429044a0c2c00c8445047e087205bc0c5060607ac23f82fc811b0544026830280bb04f42af4047811a03ea014c029006600a40ae8207008e01740af8441053202da02ec029006605740148447040e011c14c81cb047a0662023c09f014e204402e81230916011c0e5420787f2101c214415d877605720c8c245042905760148033053e08d41038191042e072c003826904de118401a8033012a05720c8c29f005200cc20a823503960644123424d84b20be417986d6840f085c0b18439005200cc1034247885209bc0cc4217805200b404f80a700ba04840ab807b042d08a6113820e8193050c0648180805300a420583bb0051012e025820e8413095c1ad41b1800e0b442af41718b0a14841b68582828b0ecc2a7406583621562014c065041205c40148299000e0512104c06502e211f4104843902c6081a104c2ff0062072c22a8182816f02dc0e542078882072c0ed842904de113a0b8c41500ca072c214826f07f60a7a0acc43302b102d605a833f040d05160e5829f04d208d4025815c80cb20440324143800e0822032c037028605c4114833f00fe0194036830106ba05141a282fc8453050c2098379085201b4180814505fa06de00d82de8303001c1c141718286076c01b841d02fa0cfc0048097068e0da2020c1f1008205c20a1c1b703b60c940a1815f03020222103c007040d0876003855d044e0e3a0dbc01b03b60d6c1af8393072205f40048429083e0f9c0db4183800e060c130420f800e0ad2106c21d06c611ba104c2090a31081e1c7855c83cf0ab40b74077890a0aaa021c07700a9000e114804300061a6c17a869680070a2400182f5040d000e3ee831900050576244854d0a8a14cc2a783bf02b901de03b81e704bd060e0c182b483df0aec15e850e819f01d40678255041905de294821b0a9d04c61d2813082eb0b6c002858880db01b4055412984020b2421440e181a20382040c083005a020206dc12501b501f603e842881c300b4070411d82ea04a408e82470da505d63bc82470f5d05061078738824305340904113814e044a090c141091903ce0ba817701e5047e0f28121023e1aa2008c0d901ae00420f2c72f0f86047436d41e38a32087c262418983de0fb40f182f30d9505ce21c8373083d02660038264804706ec0b9845b073a05d401181ef0445008e04c802282eb05d407940ef8a8615242a3854b01de150204ac095031206ea022c045049a07941c6871083cb0944127871c808b01140f2877304ba1c3a126c253049a095439f4195832a0f32037c10300dd08ce163826d085101fe21c807e801b002400641a5846606943c4839f0f0d035606a82e90885062612d8241067904ce0c4813282c30ecc0b042598daa0bdc3d9425786a212f2121c09f102d02de0ed844e816b0e440ee405d8732017405b80b505ad08f6257808f040508d60c681ca807705fc009401584d609b40a78156800700543ca87990f561f543eb803b000502561eb8803047a0bd412182490f59024e0498094813308d4179870301321c1a122c423083d090e23186f481ff03fc151423f8b820c742e2423d8eea1eac12487dc846b1bac37f80990df108ce0d283a707461fda077c36f01dd08a634f87d905de1fa2111c2f705f21f5210ec7f30e160bd43fd42158f9609ec09d88130171083e35582f50e7504260848230817702ec11941298ef21c4408e86b2810304a4040420d841e0fc43f582ed0fed081e34d82ef0fc506560ca8257047e1c920cac73f047a1ec203ec34b00f901d60ca83ef08f501ce03a807283f71384142850a82f30f2c0bc8488832b1f340ca869083f3091412e872283bf07e40ef404d809a0bf203ec3e90851011e023807c83f30a2c149828309e901160228770821b043411a41f784d60aa40ab404b8486012a0f0c22703f1043605e810c83bb077418b832703c106ae2138425081903063e4847903ee0bcc370406181c6018200ec01d035617f205dc0c1017a02ec118416182c208720e9c4370819038e23e81f8804b038c0e9802483ef1f2436e4065886e107a001c065000507ae2088428837706ec0f5878505ee1ad20f5c2f305ea1aea0ddc6b90f020be43c7416f83760aec0b741e9885e0a1a01ec00700790586215842082b305640b04105858204120f2c25904b61cda0efc1df0755078618d82070fe105e6146850282cb05e413f828d09f904360608156801f003c086816483bf09fc14684e483bb1e440fb8321062d0756187822283a70a5c1cd41b5815202840ab4197878607220c1c0cf03be096402a407d80f601f400841778d76079c3b0417583de078c366416f856e0afc28f4109855e042411982ac81e71e7437881e50ef10006000801e80471bac37a86ef00461aca071c28b052a122205dc2c502ad021601680e280bf0d3c1ae402589c60a3c2734007800e009416982c909310096012847d06650096003805f010a060c01283f7080a00ac05d8428810b017c0fa8499000d017e0528811000e009420581c702fe004c24e40258776001e012800700160214003802502ea065c1b2805f0419035633082f30cb502ee05d81dd03c203ca05dc5e303d616d202fc175005606d2003c0250402009402f80bb02ea016400380d50392) (ReplayFast.packedGroup 6 0x7d2000c00100e20034408801e8003020c1d8801302fe0b1c01a80110002072c14d4001806a004c00380010bc607c400584a108ca05a42f7400b802600d400085e303e20144008800b0106069c00383ad00320e8421282c7084e0b2414f83eb0af20ed42f683c1025213a429a8123041606c2000c011006a004c00382c705920a7c00e881b0b6a00040f8808f0a6500760098083075a006401e8459087e115c25980510022002c0d383a1084a109c16483eb003a0ed41e08403041e04a40c0803f024606c407e820b00d100fe009860f0cae045412d803f06c1004607d800b806a09f404183b1002605fc008800a806b00d4254800b81060ec4009817f0592073c0fa800a806b020c00c82c9027e00d42cd82ef070900d600981f1011a020c1d88019002605fc1648397006a16ec0df85a10136022a046c007058a0b240874083812a020c1648093003e01c404682008127020c4088092812b020c0068093811a008a047c5b70b6609242e2408d818a07d2041c00700260b14164881b0c4a184c0f880f90a6d0006000800d003d01961c881f28037006c1ab843704fa107c1b5800700c9006e21b8357060a006c20f402180420ca4041408b822e004a042c2230879020e09881a881030b14158407f8532018202fc16d0311015e08f81e50dca046c39a4047814a009e1818305004e020a00dc413008e006c1ae8057069610a202bc05f053d011e20b837d06620cd402380c5037e06e4163847306a611c41148109030d011e13e80290592051c16281f5008e01c412182e7003e0d4c0e081ff028606040d882b902c2155a019c0e503fa0b32016c33b046e000c031400d825a02b40068425083d0036019800d058e01fc0ef800d0b0e00b431a85e70026167c02b81d880ff0034030402d801a10041de400d805a100419d881d002605fc0e3800d00060d7a016c81d0101003601680dd001a031403f40818682004a01dc0c5007606d203fc0a3013a021401dc03b002101ee01481d080df092c157406981d2062a02bc3ad007a116421f845709660ea40ce800705de02cc0b5815280a70f940e9404f83720182024c1bf005100d60f0800a801306540fc83cf0e6d000e01a800306f6014c0be80090092106408382570622013a029c37b0006012419b849906f6000c0248337006a10641608027020e0e5404b804f07020d1c1708313017e0c2c047809f0981013e01a80490832000c1bd846d03ba02d423e8212809300d4013839506f61134015812703b60c0a01ac37b00060e5409b8439006a09140a7403586f6000c09d803500620e5409b847d0206075c0a6802702f612641ed835105c220440c140358606009e001839506f6009c09b814d029604ec17f8439016e107a013c2ff020e000c1bd8419006a052c080802706a205d412b402785b2009a01ac2ff072a04d422680d104ae009e18881dd0425008e1648200802307240304003820e02bc0018023004e04ac09282ff072a0a7c15280350022022c03740358012016c06c80ab06b60c4401a4011858e124c0788157033e00441ad8035809201a2013c027005a01ec14f82c701e20482013c2ff072a0dec09c88050132080a011c0af08720dec201841f00060bfc1aa80af06ae18a41ca837b0816100c01a812b0046001c14d82e3009e009c0dc80a101b6089c00c80d504c1013e0fa802880470a6403083c880070234011835707760cec06b80d9065e0d441ca80af00fe015c1bd80350066020418180b901260ff40ab812505fa11c402781910542066c04a81bb041a122402980030199008e05780330185000e0d280950006008a066c1450a89030e314850100ae020421c8185060602e400d80c3039603fa061c4af048d020616380130b0e0a7c0bf8357081618a428081ca80ff04ac070833b00fd015e162808100ad02be057843906f603340b380c2819b0cec1ed40c3815e00d41bd800703aa0302057c033006a10e41bd835706aa18a4061812b015e0fdc17383dd085203340aa801905fa0c0c0628443088a0bac2c940af8066030c20c812502560d5c1ca837b020a18a41aa8035020e10e420681ab07ca03dc1738151015e033418680cf01dd03360b280c081870d5c1ca837b0872030c214814d002604e420f817f01c2029420081cd01c5030e1f98244815f068c0da800c809b05440264099894e018200ac0150175023e10881870131005e27080170a0a086c28c4017811e146c09e80df0a2e10d4066831502b6124424a8475096e03b428580eb0456030c14081e903420a9c00b839f078e02bc06940ed83c608840a1408f886e04f406f8517086a078c10283dd092a050c28584750592023c0758267093503360f1851301be145c28c8431040a1254228821b0a0a037c28b8143044e063428581fb01d6033428440df8286078c28c80df0436141206fc0df0a2a03b4113818d0a1e05fc28581fb07c2206423b848f053a0bfc28840df81be0d5428d40df8a1e146421583b30286087c10d84c50a0a089c0bf818d01be142a09ec28d0a11000e0798003031206ea090c09f02420b5a02ec15900b9048e17f845c81b7122c06d80f6818b018402d82db0246031405083bb086e205c225842882470314180846708e2006416383bb06a6048c03081bd02ca0b5410e4123814a01840e2849901f700642dc82f50c5d)) (q (ReplayFast.packedGroup 5 0x2840038085002e00ec20b802700ae0fcc0ea403b8082079c023401589520b0c125803b04e61212007c00f009e018402d80010036007c0b1802b053e00541618419083a08b4050808b00f208e4104401f82c6028401f40158036005402782270952007c02540158872058c0508014808305cc0b1837906a20cfc050805e803f003c14f804f044e000401584a900c2066c0628417003a009c22f80a5070a024c064820d03760064020824105d209343db400f809e089c00d8001095201fc1ab800f00c60b0c11880710095006e000802b00c201dc00f80a1015201a402e807f07b20d4c05d808103ce006a040c2c3083a020408884bc80bb0284054801f00560004034804f053e01741618419083a01e40f6814880bb018402c805b00de0214243401f80c201640628197011e007c0cc806106ba03d402e80e4811f018402c80c5011d01de0308059018a01dc0cb835f011f020c23e819881070f94013805280ef0d7c00084a900fe003c11880710586013c11380630095003e000806100b2016c007824b0fa201dc05e80828117018402c805b021608ea012c02500a6077a03cc08f0109011e0658018806300c402381190e61011e03c8811008e019e02481d1006900c601886a90e6a0bdc399403180621cc40338734808f00ac398804700f31aa417a873280cf0bcc399404180821d0c03386ac80db0f8c1734041800e1c843a080410e3d017604180a10152098c042401d883210441198108802707240d781d08003000400183048003000405288110026000400e800307b2009c13c8811014a0a7c02481d101c5007600080a500062044009802700f20f6a000c15f000601b404a8001025e0df403080a1011500060af8001100a04e404c81c28003025406380030566049400e800101ce12bc0038181056a0a3402e4095812a0c9404c81da812b057c001806d00c2016c02c841d0325024e0498221041d024e00381768117057c25380a50115000600082f080530004014401580020052047c00103ed023600081b680fb000403e408b800204ca042c0010219020e00081b480f70004089406b800201aa038c001031d01a600083d280bf000405f405180021182024c001093100fe0008496807b0004214403581c60862013c00103d5008e000849c803f12bc180400b8396073c201800a8033006433a802b008e050200ec0030601006600c80310d560b64198873d05ee1cea00cc0191022050200cc7390282006439e82f30e7500660288417004e004e00080e3093201ea008c1ef0a8a0afc290400d837603cc02f8085060d002e0008049039d0006011800b00560002005c0010062) (q (ReplayFast.packedGroup 4 0x1c00080c0800b11f4002828d041d001e01b802b00ce000e00380030609001e009800306020244013808d05f9000e01a801b0006004423e82ff002a0ee400e82ad059e00240df81ad02de0d4400340098022005421c8417005a0b3c00d801d055a01c41dc82ff08fa00f4001816f07b60a7c1a8832d04e20b841b3800b001e006402a822f001a002400b4013802600d200dc419002b00d40088013801e00a2008c303095e0802005c03900f50016002847d03010026063811c800f0e141708054800b001c14884ee8003000420b8049004a000420e80510012012408c8811095205f4002800b01060f9c0bc81d505ce010a005c4fb00da119c044400988fa0124009804900a2020c1f38014800300040048049001610742098417023202241c8830503e60dd419a832b003600c400880a7005e013403540118dd21b6c36e86e304ba0f140104009882e002c20980490012114c0008073011200cc03e84668013000400a80090092104c20b80648013012420b8053001610741bc8375066a0044084800902e1006e19a8045002205c200ac46b06b5002e1c8805100160d741a584688017008c1c88413082e074c22980870662005403a83050162002c01a4015889611a2007c06100b2016c000801b001e03140cb801500de007c0b1802b014a) (ReplayFast.packedGroup 0 0x1b304020124001800f006a074440880050006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13002 : (runProg 6 (evenMask 217) (s13002,get4 s13002 0) p13002).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h76 h86 h88 h90 h96 h100 h102 h104 h108 h114 h118 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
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
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u117 := (R (R u118 (R (R (R Z2802 u86 86) u102 102) u114 114) 118) u120 120)
  have u126 := (R (R u118 (R (R (R Z2805 u86 86) u102 102) u114 114) 118) u120 120)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u115 := (R u117 (R u113 Z2530 113) 117)
  have u121 := (R u117 (R u113 Z2534 113) 117)
  have u97 := (R u117 (R u113 Z2535 113) 117)
  have u81 := (R u117 (R u113 Z2536 113) 117)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u118 (R u117 (R u113 Z2727 113) 117) 118)
  have u125 := (R u118 (R u117 (R u113 Z2731 113) 117) 118)
  have u101 := (R u118 (R u117 (R u113 Z2732 113) 117) 118)
  have u85 := (R u118 (R u117 (R u113 Z2733 113) 117) 118)
  have good : Claims4 f s13002 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u32 (R u24 Z1187 24) 32),(R u108 Z3111 108),Z6270⟩,⟨(R (R Z296 u86 86) u102 102),Z1398,Z3637,Z6754⟩,⟨(R u79 Z645 79),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u120 120),(R Z4989 u76 76),Z7006⟩,⟨Z922,(R u63 (R u15 Z2417 15) 63),(R (R Z5529 u90 90) u120 120),(R Z7249 u101 101)⟩⟩,⟨⟨(R u1 Z44 1),Z1236,(R u63 Z3241 63),Z6426⟩,⟨(R u104 Z386 104),(R (R Z1444 u76 76) u90 90),Z3793,Z6836⟩,⟨Z691,Z2146,(R (R Z5105 u90 90) u100 100),(R Z7072 u85 85)⟩,⟨Z973,(R u49 Z2544 49),Z5986,(R Z7444 u85 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1293,Z3323,Z6522⟩,⟨(R u65 Z449 65),(R u126 Z1536 126),Z3881,(R Z6917 u85 85)⟩,⟨(R u79 Z742 79),(R Z2212 u44 44),(R (R Z5327 u86 86) u90 90),Z7128⟩,⟨Z1011,(R u24 Z2877 24),Z6078,Z7634⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z1343,Z3498,Z6690⟩,⟨(R (R Z509 u76 76) u90 90),(R (R (R Z1812 u97 97) u100 100) u115 115),(R (R Z4905 u76 76) u86 86),(R Z6974 u101 101)⟩,⟨(R u79 Z788 79),Z2295,(R Z5418 u90 90),(R Z7198 u85 85)⟩,⟨(R u24 Z1079 24),(R u63 Z3037 63),Z6170,(R Z7708 u101 101)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u32 (R u24 Z1191 24) 32),(R u108 Z3116 108),(R Z6302 u85 85)⟩,⟨(R u15 Z314 15),Z1404,Z3697,(R Z6783 u85 85)⟩,⟨(R u79 Z656 79),Z2108,(R (R Z5074 u86 86) u90 90),Z7026⟩,⟨Z940,(R u127 (R u79 Z2446 79) 127),(R (R Z5584 u90 90) u120 120),Z7256⟩⟩,⟨⟨(R u65 Z64 65),Z1259,(R u127 (R (R Z3263 u119 119) u125 125) 127),Z6450⟩,⟨(R u104 Z397 104),Z1479,Z3829,Z6889⟩,⟨Z708,Z2156,(R (R Z5194 u86 86) u90 90),Z7098⟩,⟨Z980,(R u49 Z2551 49),Z6006,Z7577⟩⟩,⟨⟨(R u65 Z127 65),Z1297,Z3357,Z6554⟩,⟨Z471,(R u127 (R u79 Z1599 79) 127),(R Z4768 u86 86),(R Z6937 u85 85)⟩,⟨(R u79 Z747 79),(R u108 Z2219 108),(R (R Z5334 u86 86) u90 90),Z7134⟩,⟨(R Z1018 u88 88),(R u49 Z2932 49),Z6106,(R Z7644 u101 101)⟩⟩,⟨⟨(R u1 Z213 1),Z1369,Z3521,(R Z6716 u85 85)⟩,⟨(R u15 Z517 15),Z1821,(R (R Z4937 u76 76) u86 86),Z6981⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z2345 u101 101) u125 125),(R (R Z5428 u90 90) u120 120),Z7217⟩,⟨(R u24 Z1087 24),(R (R Z3068 u115 115) u121 121),Z6190,Z7727⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u24 Z1195 24),(R u126 (R u118 Z3214 118) 126),(R Z6334 u85 85)⟩,⟨(R u79 Z335 79),Z1410,Z3735,Z6819⟩,⟨(R u79 Z660 79),(R (R Z2134 u97 97) u121 121),(R Z5080 u86 86),Z7042⟩,⟨Z951,(R u108 (R u104 Z2491 104) 108),Z5951,Z7279⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1283 u81 81) u90 90) u121 121),(R u63 Z3272 63),Z6470⟩,⟨(R u1 Z415 1),(R (R Z1499 u85 85) u125 125),Z3848,Z6905⟩,⟨Z717,(R u108 Z2173 108),(R Z5222 u90 90),Z7108⟩,⟨Z986,Z2647,Z6030,Z7587⟩⟩,⟨⟨Z141,Z1301,Z3434,Z6578⟩,⟨Z483,(R u49 (R u1 Z1678 1) 49),(R (R Z4785 u86 86) u90 90),(R Z6945 u85 85)⟩,⟨(R u79 Z751 79),(R u108 Z2269 108),(R (R Z5338 u86 86) u90 90),Z7159⟩,⟨(R Z1022 u88 88),(R Z2987 u62 62),Z6126,(R Z7663 u101 101)⟩⟩,⟨⟨Z247,Z1377,Z3560,Z6722⟩,⟨(R u79 Z550 79),(R Z1897 u53 53),(R (R Z4950 u76 76) u86 86),Z6988⟩,⟨Z887,(R u38 Z2357 38),(R Z5509 u90 90),Z7227⟩,⟨(R u24 Z1130 24),(R Z3096 u44 44),Z6210,Z7758⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 (R u24 Z1199 24) 32),(R u126 (R u118 Z3221 118) 126),Z6406⟩,⟨Z353,Z1429,Z3762,Z6830⟩,⟨Z683,Z2142,(R (R Z5085 u86 86) u120 120),Z7049⟩,⟨(R (R Z969 u81 81) u115 115),(R u49 Z2511 49),Z5966,(R Z7434 u85 85)⟩⟩,⟨⟨Z88,Z1289,(R u127 (R u126 Z3293 126) 127),Z6494⟩,⟨(R u65 Z440 65),(R u32 Z1503 32),Z3861,(R Z6909 u101 101)⟩,⟨Z721,(R u108 Z2177 108),(R (R Z5317 u86 86) u100 100),Z7118⟩,⟨Z1004,Z2671,Z6054,Z7604⟩⟩,⟨⟨Z173,Z1305,Z3489,(R Z6614 u101 101)⟩,⟨Z503,(R (R (R (R Z1759 u97 97) u100 100) u102 102) u114 114),(R Z4803 u100 100),Z6970⟩,⟨(R u32 (R u15 Z764 15) 32),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R (R Z5378 u86 86) u100 100),(R Z7190 u85 85)⟩,⟨(R Z1046 u53 53),(R u126 Z3003 126),Z6146,Z7693⟩⟩,⟨⟨Z268,Z1392,Z3613,Z6739⟩,⟨Z579,(R u38 Z1942 38),(R (R (R Z4976 u76 76) u90 90) u120 120),Z6995⟩,⟨(R (R (R Z913 u81 81) u86 86) u114 114),(R u126 Z2386 126),(R Z5519 u90 90),Z7244⟩,⟨(R u24 Z1183 24),Z3106,Z6242,Z7795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u24 Z1188 24),(R u108 Z3113 108),Z6282⟩,⟨(R (R Z297 u86 86) u102 102),(R u32 Z1399 32),Z3639,Z6755⟩,⟨(R u79 Z646 79),(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120),(R (R Z5019 u76 76) u100 100),(R Z7010 u101 101)⟩,⟨Z934,(R u63 (R u15 Z2420 15) 63),(R (R Z5546 u90 90) u100 100),Z7251⟩⟩,⟨⟨(R u1 Z45 1),Z1247,(R u127 Z3249 127),Z6434⟩,⟨Z390,(R (R Z1445 u76 76) u96 96),Z3794,Z6847⟩,⟨Z702,Z2153,(R (R Z5112 u90 90) u120 120),Z7095⟩,⟨Z974,(R u49 Z2545 49),Z5990,(R Z7450 u85 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1294,Z3324,Z6530⟩,⟨(R u65 Z450 65),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R Z4735 u76 76) u86 86),(R Z6934 u85 85)⟩,⟨(R u79 Z743 79),(R Z2214 u44 44),(R (R Z5328 u86 86) u90 90),(R Z7129 u101 101)⟩,⟨Z1012,(R (R Z2880 u40 40) u54 54),Z6086,Z7639⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z1355,Z3500,Z6698⟩,⟨(R Z510 u90 90),(R (R Z1813 u97 97) u100 100),(R (R Z4923 u76 76) u90 90),Z6976⟩,⟨(R u79 Z793 79),Z2300,(R Z5419 u90 90),(R Z7199 u85 85)⟩,⟨Z1081,(R u127 Z3050 127),(R Z6174 u85 85),(R Z7709 u101 101)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u24 Z1192 24),(R u108 Z3117 108),(R Z6306 u85 85)⟩,⟨(R u79 Z328 79),(R u32 Z1405 32),Z3703,(R Z6784 u85 85)⟩,⟨(R u79 Z657 79),(R (R Z2130 u97 97) u121 121),(R Z5075 u86 86),Z7031⟩,⟨Z941,(R u127 (R u79 Z2447 79) 127),Z5591,Z7262⟩⟩,⟨⟨(R u65 Z65 65),Z1260,(R u63 Z3269 63),Z6454⟩,⟨(R Z400 u88 88),(R Z1494 u85 85),Z3830,Z6890⟩,⟨Z714,(R u108 Z2163 108),(R (R Z5205 u86 86) u120 120),Z7104⟩,⟨(R u24 Z983 24),(R u49 Z2597 49),Z6014,Z7578⟩⟩,⟨⟨(R u65 Z128 65),Z1298,Z3359,Z6558⟩,⟨Z472,(R u32 (R u24 Z1617 24) 32),Z4769,(R (R Z6938 u85 85) u101 101)⟩,⟨(R u79 Z748 79),(R u108 Z2223 108),(R (R Z5335 u86 86) u90 90),Z7136⟩,⟨(R Z1019 u88 88),Z2965,(R Z6110 u85 85),Z7648⟩⟩,⟨⟨(R u65 Z221 65),Z1370,Z3553,Z6719⟩,⟨(R u15 Z518 15),Z1822,(R (R (R Z4938 u76 76) u86 86) u90 90),Z6982⟩,⟨(R u49 (R u1 Z831 1) 49),Z2348,Z5436,Z7218⟩,⟨(R u24 Z1088 24),Z3071,Z6194,Z7740⟩⟩⟩,⟨⟨⟨Z35,(R u32 (R u24 Z1196 24) 32),(R u126 (R u118 Z3217 118) 126),(R Z6338 u85 85)⟩,⟨(R u79 Z341 79),(R u32 Z1411 32),Z3756,Z6820⟩,⟨Z669,(R (R Z2135 u97 97) u121 121),(R Z5081 u86 86),Z7043⟩,⟨(R Z964 u81 81),(R u108 (R u104 Z2497 104) 108),Z5954,Z7291⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1285 u81 81) u90 90) u121 121),(R u63 (R u32 Z3273 32) 63),Z6478⟩,⟨(R u1 Z426 1),Z1500,Z3854,Z6906⟩,⟨Z718,(R u108 Z2174 108),(R (R Z5313 u86 86) u90 90),(R Z7110 u101 101)⟩,⟨(R u24 Z989 24),Z2664,Z6034,(R Z7589 u101 101)⟩⟩,⟨⟨Z162,Z1302,Z3437,Z6586⟩,⟨Z484,(R u49 (R u1 Z1679 1) 49),(R (R Z4789 u86 86) u100 100),Z6960⟩,⟨(R u79 Z752 79),(R u108 Z2271 108),(R Z5345 u86 86),Z7162⟩,⟨Z1025,Z2989,Z6130,Z7688⟩⟩,⟨⟨(R u38 Z262 38),Z1381,Z3572,Z6728⟩,⟨(R u79 Z555 79),(R u38 Z1929 38),(R (R Z4963 u76 76) u120 120),Z6989⟩,⟨Z888,(R u126 Z2377 126),(R (R Z5511 u90 90) u100 100),Z7237⟩,⟨(R (R Z1176 u85 85) u88 88),(R u108 Z3100 108),Z6218,Z7763⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 (R u24 Z1200 24) 32),(R u126 Z3222 126),Z6410⟩,⟨(R u24 Z365 24),(R (R (R Z1441 u76 76) u90 90) u96 96),Z3763,(R Z6831 u101 101)⟩,⟨Z688,Z2143,(R Z5086 u86 86),Z7050⟩,⟨Z970,(R u49 Z2515 49),(R Z5970 u85 85),(R Z7435 u85 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1290,(R u127 Z3296 127),Z6498⟩,⟨(R u65 Z441 65),(R u32 Z1511 32),Z3866,Z6913⟩,⟨Z722,(R u108 Z2178 108),(R Z5320 u86 86),(R Z7120 u101 101)⟩,⟨Z1005,(R (R (R (R Z2694 u100 100) u114 114) u115 115) u120 120),Z6058,(R Z7611 u101 101)⟩⟩,⟨⟨Z179,Z1306,Z3493,(R Z6618 u101 101)⟩,⟨(R (R Z506 u76 76) u90 90),(R (R (R (R Z1761 u97 97) u100 100) u102 102) u114 114),(R Z4810 u120 120),Z6971⟩,⟨(R u15 Z765 15),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R (R Z5379 u86 86) u100 100) u120 120),(R Z7191 u85 85)⟩,⟨(R Z1048 u53 53),(R (R (R Z3015 u90 90) u114 114) u121 121),Z6154,Z7694⟩⟩,⟨⟨Z275,Z1393,Z3618,Z6745⟩,⟨(R Z588 u44 44),Z1977,(R (R Z4977 u76 76) u90 90),Z6997⟩,⟨(R (R (R Z914 u81 81) u90 90) u114 114),(R u126 Z2390 126),(R (R Z5522 u90 90) u100 100),Z7245⟩,⟨(R u32 (R u24 Z1184 24) 32),(R u108 Z3107 108),Z6246,(R Z7812 u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u24 Z1189 24),(R u108 Z3114 108),Z6290⟩,⟨(R (R Z298 u86 86) u102 102),(R u32 Z1400 32),Z3641,Z6761⟩,⟨(R u79 Z647 79),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u120 120),(R Z5057 u86 86),(R Z7013 u101 101)⟩,⟨Z935,(R u127 (R u79 Z2437 79) 127),(R (R Z5547 u90 90) u100 100),Z7253⟩⟩,⟨⟨(R u65 Z62 65),Z1248,(R u127 Z3252 127),Z6438⟩,⟨(R u104 Z392 104),(R (R (R Z1446 u76 76) u90 90) u96 96),Z3799,Z6855⟩,⟨Z703,Z2154,(R Z5135 u120 120),Z7096⟩,⟨(R u24 Z976 24),(R u49 Z2549 49),Z5994,(R Z7458 u85 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1295,Z3351,Z6534⟩,⟨(R u65 Z452 65),(R u127 (R u79 Z1595 79) 127),(R Z4752 u86 86),(R Z6935 u85 85)⟩,⟨(R u79 Z744 79),(R u108 Z2217 108),(R (R (R Z5330 u86 86) u90 90) u100 100),Z7131⟩,⟨Z1016,(R u49 Z2920 49),Z6098,Z7642⟩⟩,⟨⟨(R u1 Z200 1),(R Z1364 u31 31),Z3517,Z6706⟩,⟨(R (R Z511 u76 76) u90 90),(R (R (R Z1814 u97 97) u100 100) u115 115),(R Z4924 u76 76),Z6978⟩,⟨(R u49 (R u1 Z821 1) 49),Z2318,(R (R Z5421 u90 90) u100 100),(R Z7201 u85 85)⟩,⟨Z1082,(R u127 Z3051 127),Z6182,(R Z7711 u101 101)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 (R u24 Z1193 24) 32),Z3119,(R Z6310 u85 85)⟩,⟨(R u79 Z331 79),(R u32 Z1406 32),Z3718,(R Z6790 u85 85)⟩,⟨(R u79 Z658 79),(R Z2131 u97 97),(R Z5076 u86 86),Z7040⟩,⟨Z948,(R Z2477 u44 44),(R Z5640 u120 120),Z7264⟩⟩,⟨⟨(R u65 Z66 65),Z1273,(R u63 Z3270 63),Z6458⟩,⟨Z406,(R (R Z1495 u85 85) u125 125),Z3842,Z6891⟩,⟨Z715,(R u108 Z2165 108),(R Z5212 u100 100),Z7106⟩,⟨Z984,(R u49 Z2598 49),Z6018,(R Z7580 u101 101)⟩⟩,⟨⟨(R u65 Z129 65),Z1299,Z3378,Z6566⟩,⟨Z475,(R u32 (R Z1629 u31 31) 32),(R Z4781 u120 120),(R Z6942 u85 85)⟩,⟨(R u79 Z749 79),(R u108 Z2224 108),(R (R Z5336 u86 86) u90 90),Z7142⟩,⟨Z1020,Z2981,Z6118,Z7649⟩⟩,⟨⟨(R u65 Z225 65),Z1371,Z3555,Z6720⟩,⟨(R u15 Z519 15),Z1828,(R (R Z4945 u76 76) u86 86),(R Z6984 u101 101)⟩,⟨Z864,Z2352,(R (R Z5470 u100 100) u120 120),Z7224⟩,⟨(R u24 Z1090 24),Z3086,Z6198,(R Z7745 u101 101)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u32 (R u24 Z1197 24) 32),(R u126 (R u118 Z3218 118) 126),(R Z6346 u85 85)⟩,⟨(R u79 Z344 79),(R u32 Z1412 32),Z3760,Z6826⟩,⟨Z671,Z2136,(R Z5082 u86 86),Z7044⟩,⟨(R (R Z965 u81 81) u115 115),(R u108 (R u104 Z2498 104) 108),Z5958,Z7343⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1286 u81 81) u90 90) u121 121),(R u63 (R u32 Z3274 32) 63),Z6482⟩,⟨(R u65 Z434 65),(R u32 Z1501 32),Z3858,Z6907⟩,⟨Z719,(R u108 Z2175 108),(R Z5314 u86 86),Z7114⟩,⟨Z998,Z2669,(R Z6042 u85 85),Z7596⟩⟩,⟨⟨Z164,Z1303,Z3467,Z6590⟩,⟨Z485,(R u38 Z1723 38),(R Z4792 u86 86),Z6961⟩,⟨(R u79 Z754 79),(R u108 Z2274 108),(R Z5356 u86 86),Z7169⟩,⟨Z1037,(R Z2990 u62 62),Z6134,(R Z7689 u101 101)⟩⟩,⟨⟨(R u38 Z263 38),Z1382,Z3575,Z6737⟩,⟨(R u79 Z557 79),(R u38 Z1931 38),(R (R Z4966 u76 76) u90 90),Z6991⟩,⟨Z889,(R u126 Z2380 126),(R Z5514 u90 90),Z7238⟩,⟨(R (R (R Z1177 u85 85) u88 88) u119 119),Z3101,Z6222,Z7765⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u24 Z1201 24),(R u126 (R u118 Z3223 118) 126),Z6414⟩,⟨Z380,(R (R Z1442 u90 90) u96 96),Z3764,Z6833⟩,⟨Z689,Z2144,(R Z5102 u90 90),Z7052⟩,⟨(R u24 Z971 24),(R (R u49 Z2524 49) u53 53),Z5978,(R Z7440 u85 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1291,Z3317,Z6510⟩,⟨(R u65 Z446 65),(R u32 Z1512 32),Z3868,Z6914⟩,⟨Z723,Z2182,(R Z5323 u86 86),Z7124⟩,⟨Z1006,(R (R (R Z2699 u100 100) u114 114) u120 120),Z6062,Z7631⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1307,Z3495,(R Z6626 u101 101)⟩,⟨(R Z507 u76 76),(R (R (R Z1762 u97 97) u100 100) u114 114),(R (R Z4865 u100 100) u120 120),Z6972⟩,⟨(R u32 (R u15 Z768 15) 32),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R (R Z5400 u86 86) u120 120),(R Z7192 u85 85)⟩,⟨(R u24 Z1077 24),Z3018,Z6158,Z7696⟩⟩,⟨⟨Z284,Z1394,Z3620,(R Z6749 u85 85)⟩,⟨(R Z590 u44 44),(R (R Z2029 u101 101) u119 119),(R (R Z4981 u76 76) u100 100),Z6998⟩,⟨(R (R (R (R Z915 u81 81) u86 86) u90 90) u114 114),(R u126 Z2393 126),(R Z5525 u90 90),Z7247⟩,⟨(R u24 Z1185 24),(R u108 Z3109 108),Z6250,Z7839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u32 (R u24 Z1190 24) 32),Z3115,(R Z6298 u85 85)⟩,⟨(R (R Z299 u86 86) u102 102),(R u32 Z1401 32),Z3661,(R Z6782 u85 85)⟩,⟨(R u79 Z648 79),Z2084,(R Z5073 u86 86),(R Z7015 u101 101)⟩,⟨Z939,(R u127 (R u79 Z2443 79) 127),(R (R (R Z5548 u90 90) u100 100) u120 120),Z7254⟩⟩,⟨⟨(R u65 Z63 65),Z1256,(R u127 Z3259 127),Z6446⟩,⟨(R u104 Z394 104),Z1452,Z3823,Z6882⟩,⟨Z705,Z2155,(R Z5193 u86 86),Z7097⟩,⟨(R u24 Z977 24),(R u49 Z2550 49),(R Z5998 u101 101),Z7567⟩⟩,⟨⟨(R u65 Z126 65),Z1296,Z3352,Z6546⟩,⟨Z459,(R u127 (R u79 Z1598 79) 127),(R Z4758 u100 100),(R Z6936 u85 85)⟩,⟨(R u79 Z745 79),(R u108 Z2218 108),(R (R Z5333 u86 86) u90 90),Z7133⟩,⟨(R Z1017 u88 88),(R u49 Z2921 49),Z6102,Z7643⟩⟩,⟨⟨(R u1 Z201 1),(R Z1366 u31 31),Z3519,Z6714⟩,⟨Z512,(R (R (R Z1815 u97 97) u100 100) u115 115),(R Z4935 u76 76),Z6979⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z2342 u101 101) u125 125),(R Z5424 u90 90),Z7216⟩,⟨Z1084,(R u127 Z3063 127),Z6186,Z7720⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u24 Z1194 24),(R u63 Z3140 63),(R Z6314 u85 85)⟩,⟨(R u79 Z334 79),(R u32 Z1407 32),Z3722,Z6818⟩,⟨(R u79 Z659 79),(R (R Z2133 u97 97) u121 121),(R (R Z5078 u86 86) u100 100),Z7041⟩,⟨Z949,(R (R Z2479 u40 40) u44 44),(R Z5847 u120 120),(R Z7268 u101 101)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1282 u81 81) u90 90),(R u63 (R u32 Z3271 32) 63),(R Z6462 u101 101)⟩,⟨(R u1 Z414 1),(R (R Z1497 u85 85) u125 125),Z3847,(R Z6902 u85 85)⟩,⟨Z716,(R u108 Z2166 108),(R Z5219 u120 120),Z7107⟩,⟨Z985,(R u49 Z2610 49),Z6026,Z7584⟩⟩,⟨⟨(R u65 Z130 65),Z1300,Z3418,(R Z6570 u101 101)⟩,⟨Z478,(R u49 (R u1 Z1669 1) 49),(R Z4784 u86 86),(R Z6943 u85 85)⟩,⟨(R u79 Z750 79),Z2241,(R (R (R Z5337 u86 86) u90 90) u120 120),Z7144⟩,⟨(R Z1021 u88 88),(R Z2986 u62 62),Z6122,Z7657⟩⟩,⟨⟨(R (R Z244 u85 85) u101 101),Z1376,Z3557,Z6721⟩,⟨(R u15 Z531 15),Z1834,(R (R (R Z4949 u76 76) u86 86) u120 120),Z6986⟩,⟨Z885,(R u38 Z2353 38),(R Z5503 u120 120),Z7226⟩,⟨Z1093,(R Z3094 u44 44),(R Z6202 u101 101),Z7755⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u24 Z1198 24),(R u126 (R u118 Z3220 118) 126),Z6402⟩,⟨(R u79 Z346 79),(R u32 Z1413 32),Z3761,Z6829⟩,⟨Z677,Z2141,(R Z5084 u86 86),Z7047⟩,⟨(R (R Z966 u81 81) u115 115),(R u49 Z2509 49),Z5962,(R Z7423 u85 85)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1287 u81 81) u121 121),(R u127 (R u126 Z3291 126) 127),Z6490⟩,⟨(R u65 Z437 65),(R u32 Z1502 32),Z3860,Z6908⟩,⟨Z720,(R u108 Z2176 108),(R Z5315 u86 86),Z7117⟩,⟨Z1000,Z2670,Z6050,Z7601⟩⟩,⟨⟨Z165,Z1304,Z3488,Z6598⟩,⟨Z492,Z1736,(R (R Z4796 u86 86) u120 120),(R Z6963 u101 101)⟩,⟨(R u79 Z757 79),(R u108 Z2280 108),(R Z5361 u86 86),Z7171⟩,⟨(R Z1045 u53 53),(R Z2991 u62 62),(R Z6138 u101 101),Z7691⟩⟩,⟨⟨(R u38 Z267 38),Z1390,Z3578,Z6738⟩,⟨(R Z562 u76 76),(R u38 Z1933 38),(R (R (R Z4969 u76 76) u90 90) u100 100),Z6992⟩,⟨(R (R (R (R Z912 u81 81) u86 86) u90 90) u114 114),(R u126 Z2384 126),(R (R Z5518 u90 90) u120 120),(R Z7240 u101 101)⟩,⟨(R (R (R Z1179 u85 85) u88 88) u119 119),(R u108 Z3105 108),Z6230,Z7767⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 (R u24 Z1202 24) 32),(R u126 (R Z3226 u125 125) 126),(R Z6418 u101 101)⟩,⟨(R u104 Z383 104),(R (R (R Z1443 u76 76) u90 90) u96 96),Z3765,Z6835⟩,⟨Z690,Z2145,(R Z5103 u90 90),Z7058⟩,⟨Z972,(R u49 Z2543 49),Z5982,(R Z7441 u85 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1292,Z3320,Z6518⟩,⟨(R u65 Z447 65),(R u32 Z1514 32),Z3875,Z6916⟩,⟨(R (R u15 Z741 15) u31 31),Z2187,(R (R Z5324 u86 86) u120 120),Z7127⟩,⟨Z1010,(R u63 Z2815 63),Z6066,Z7633⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1308,Z3496,Z6658⟩,⟨(R (R Z508 u76 76) u90 90),Z1770,(R Z4886 u120 120),Z6973⟩,⟨(R u79 Z786 79),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R (R Z5412 u86 86) u120 120),(R Z7193 u85 85)⟩,⟨(R u24 Z1078 24),(R u63 Z3025 63),Z6166,Z7702⟩⟩,⟨⟨(R Z295 u102 102),(R u32 Z1395 32),Z3633,Z6753⟩,⟨(R u15 Z634 15),(R u104 Z2065 104),(R (R Z4988 u76 76) u120 120),Z7000⟩,⟨Z917,(R u63 (R u15 Z2411 15) 63),(R Z5528 u90 90),Z7248⟩,⟨(R u24 Z1186 24),Z3110,Z6254,(R u24 Z1186 24)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13002 ok13002)

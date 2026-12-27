import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s33077 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3195219) (lf 9002893914660080746552) (lf 548875)) (node (lf 92919941079177) (lf 1135020364117164048) (lf 92919941079177) (lf 92919941079177)) (node (lf 7315529797) (lf 8855401042256591503444) (lf 7315529797) (lf 7315529797)) (node (lf 136355549839528) (lf 7231952413996934955016) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 11476787339) (lf 102265520603152) (lf 11476787339) (lf 11476787339)) (node (lf 7583686673) (lf 8855392004271011168284) (lf 7583686673) (lf 7583686673)) (node (lf 133605361361107) (lf 120952655151116) (lf 133605361361107) (lf 133605361361107)) (node (lf 1117027414004498644) (lf 936846584397053964) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1237141) (lf 1080971124630487086) (lf 1237141) (lf 1237141)) (node (lf 1515577) (lf 9298239969427482083368) (lf 1515577) (lf 1515577)) (node (lf 121510733439179) (lf 882798991828877354) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719069) (lf 9002839851673342902292) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1237135) (lf 774711497837576208) (lf 1237135) (lf 1237135)) (node (lf 466977) (lf 963865983540854830) (lf 466977) (lf 466977)) (node (lf 15101305041) (lf 1098989367538212938) (lf 15101305041) (lf 15101305041)) (node (lf 3375389) (lf 8117513238520078680100) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3408225) (lf 891816087560699964) (lf 1089541)) (node (lf 102815948431499) (lf 1135030259721961488) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405666967755) (lf 1004384089891045384) (lf 131405666967755) (lf 131405666967755)) (node (lf 1957999) (lf 9002902895471056437256) (lf 1957999) (lf 1957999))) (node (node (lf 13892706443) (lf 136352529055760) (lf 13892706443) (lf 13892706443)) (node (lf 837769598262853778) (lf 7895981175048344272936) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51132995510293) (lf 882786897200971796) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577650871) (lf 909834881834975244) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361555) (lf 119859854393416) (lf 10537361555) (lf 10537361555)) (node (lf 33539064487963) (lf 8043600165833586163756) (lf 33539064487963) (lf 33539064487963)) (node (lf 6510321755) (lf 882810542673657912) (lf 6510321755) (lf 6510321755)) (node (lf 14093889000144529899614) (lf 9002947938064399990804) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 303139) (lf 94562832187408) (lf 303139) (lf 303139)) (node (lf 125358554259650) (lf 8855401021365870575662) (lf 125358554259650) (lf 125358554259650)) (node (lf 1876163) (lf 134155384815724) (lf 1876163) (lf 1876163)) (node (lf 3506473) (lf 891803992932794406) (lf 3506473) (lf 3506473)))) (node (node (node (lf 13221798021) (lf 3375481) (lf 909834884116725828) (lf 13221798021)) (node (lf 4094009381) (lf 6862963500321660567580) (lf 4094009381) (lf 4094009381)) (node (lf 5436465169) (lf 1098983321566609416) (lf 5436465169) (lf 5436465169)) (node (lf 7584194641) (lf 846758097832804364) (lf 7584194641) (lf 7584194641))) (node (node (lf 10134659219) (lf 878301994170105896) (lf 10134659219) (lf 10134659219)) (node (lf 4094107669) (lf 819747495990444072) (lf 4094107669) (lf 4094107669)) (node (lf 16443416725) (lf 882795693293994020) (lf 16443416725) (lf 16443416725)) (node (lf 16712114361) (lf 990906273405468684) (lf 16712114361) (lf 16712114361))) (node (node (lf 85837127663781805736280084) (lf 1080980471888609364) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224227824150620029098) (lf 9298086849239174463532) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241820701) (lf 1099000917242314812) (lf 6241820701) (lf 6241820701)) (node (lf 2105473) (lf 8117369123332002562084) (lf 2105473) (lf 2105473))) (node (node (lf 1368103) (lf 1008901980485435408) (lf 1368103) (lf 1368103)) (node (lf 1035941177349128326) (lf 8855392018564662329398) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7852564549) (lf 7231790284410349322248) (lf 7852564549) (lf 7852564549)) (node (lf 3359035) (lf 6936804531906789441586) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3408255) (lf 9003002008747719229510) (lf 1122313)) (node (lf 12617883812) (lf 9150368772665060474908) (lf 12617883812) (lf 12617883812)) (node (lf 132506252353743) (lf 101161445556236) (lf 132506252353743) (lf 132506252353743)) (node (lf 9224480056519836713138) (lf 936838887815544844) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295474325) (lf 878301994438541356) (lf 14295474325) (lf 14295474325)) (node (lf 11437512781245968695334) (lf 7896161319033439420456) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 9076798001593970114710) (lf 860285396503117862) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 9002749779680795328532) (lf 16846250171) (lf 16846250171))) (node (node (lf 270351) (lf 1117024662070427760) (lf 270351) (lf 270351)) (node (lf 8389107741) (lf 7822239238048180518958) (lf 8389107741) (lf 8389107741)) (node (lf 1135030266232471708) (lf 1098986069003329604) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3162371) (lf 7305793448880598712356) (lf 3162371) (lf 3162371))) (node (node (lf 8486285992611741450374) (lf 1080966172666970128) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053962173398212802) (lf 1080980466318344264) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911015) (lf 7748371176069194350600) (lf 16040911015) (lf 16040911015)) (node (lf 3342661) (lf 9002947954557074407474) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 909828287046959160) (lf 1204357)) (node (lf 101716168319113) (lf 1117009263874179088) (lf 101716168319113) (lf 101716168319113)) (node (lf 7315529741) (lf 9150593983432754987092) (lf 7315529741) (lf 7315529741)) (node (lf 16040943819) (lf 9002839845076273135624) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624500363) (lf 113260637044752) (lf 13624500363) (lf 13624500363)) (node (lf 7583670289) (lf 8855401011470265925660) (lf 7583670289) (lf 7583670289)) (node (lf 8043744303020015894674) (lf 14966161420) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147507) (lf 891813885987192844) (lf 8121147507) (lf 8121147507))) (node (node (lf 1220745) (lf 981891933365026870) (lf 1220745) (lf 1220745)) (node (lf 8120639543) (lf 783720897994670124) (lf 8120639543) (lf 8120639543)) (node (lf 121510733373595) (lf 1099000916034355242) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606975708) (lf 7453367392674450538516) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1826959) (lf 92363808899088) (lf 1826959) (lf 1826959)) (node (lf 565315) (lf 1116988373153153070) (lf 565315) (lf 565315)) (node (lf 123709890896033) (lf 1098992666073096272) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522845) (lf 1098968476817391652) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 8117504244514963456060) (lf 4630585349)) (node (lf 6862972516324592599178) (lf 6346436651858344083484) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 131405666967695) (lf 860288693024784392) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194347) (lf 8117504215927661133832) (lf 16175194347) (lf 16175194347))) (node (node (lf 927837190347636870) (lf 783715955829489692) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 8929061901273685835922) (lf 9150359772062875484200) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14832804051) (lf 1004418175557320724) (lf 14832804051) (lf 14832804051)) (node (lf 13872528070710259515448) (lf 107759387836428) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12550627475) (lf 136352529055816) (lf 12550627475) (lf 12550627475)) (node (lf 11585104750433446215706) (lf 9297978762848117375020) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 68725718605909) (lf 909832140437930040) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105567) (lf 9003001981259928535060) (lf 2105567) (lf 2105567))) (node (node (lf 1351843) (lf 981879282806915088) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 8855419035764380090414) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 846751500762972168) (lf 1892547) (lf 1892547)) (node (lf 3326251) (lf 6789203553321033809962) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4764803079) (lf 3473785) (lf 936856481880997956) (lf 4764803079)) (node (lf 7315365933) (lf 7895981168451274506268) (lf 7315365933) (lf 7315365933)) (node (lf 53331750412305) (lf 81370235961356) (lf 53331750412305) (lf 53331750412305)) (node (lf 140753663541456) (lf 936830091722391564) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 12013723795) (lf 954870334661230632) (lf 12013723795) (lf 12013723795)) (node (lf 7852204053) (lf 9150404808059149271080) (lf 7852204053) (lf 7852204053)) (node (lf 134704470204565) (lf 909817291058266148) (lf 134704470204565) (lf 134704470204565)) (node (lf 2039993) (lf 1098993765584617484) (lf 2039993) (lf 2039993))) (node (node (lf 121508719730843) (lf 1008923977362178134) (lf 121508719730843) (lf 121508719730843)) (node (lf 1548349) (lf 8043744281021662281772) (lf 1548349) (lf 1548349)) (node (lf 123709890977949) (lf 909834883244310596) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658034801) (lf 7231952429390097743908) (lf 8658034801) (lf 8658034801))) (node (node (lf 88859811084653856798556166) (lf 100060390408208) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 9150593966940080570422) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876165) (lf 7748299118475156291592) (lf 1876165) (lf 1876165)) (node (lf 3522875) (lf 9002839868166017318962) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740061023700435124228) (lf 3539327) (lf 8117513259410799607882) (lf 9740061023700435124228)) (node (lf 96218744414351) (lf 7896026204447548293148) (lf 96218744414351) (lf 96218744414351)) (node (lf 131956429430990) (lf 122608163454988) (lf 131956429430990) (lf 131956429430990)) (node (lf 8121131093) (lf 828753594659684364) (lf 8121131093) (lf 8121131093))) (node (node (lf 3691175943) (lf 1080958479508570156) (lf 3691175943) (lf 3691175943)) (node (lf 101717107957911) (lf 9150539916047970631720) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711950551) (lf 860290894061338662) (lf 16711950551) (lf 16711950551)) (node (lf 70926889492541) (lf 7231925398996240449556) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 188431) (lf 774704900767711248) (lf 188431) (lf 188431)) (node (lf 139100906021021) (lf 9150404811357684154414) (lf 139100906021021) (lf 139100906021021)) (node (lf 778319) (lf 1004423676470984774) (lf 778319) (lf 778319)) (node (lf 3285391) (lf 8117450188125295378468) (lf 3285391) (lf 3285391))) (node (node (lf 2751782949) (lf 116553870278672) (lf 2751782949) (lf 2751782949)) (node (lf 8634058124478159274122) (lf 1008926169741606984) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712081639) (lf 6789149491433807593480) (lf 16712081639) (lf 16712081639)) (node (lf 3342663) (lf 7231970454783723536440) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204359) (lf 3473751) (lf 990893080339775544) (lf 1204359)) (node (lf 828755251310133384) (lf 1080981565829988368) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7315628045) (lf 9298276022413756923988) (lf 7315628045) (lf 7315628045)) (node (lf 15772246187) (lf 846751503984590856) (lf 15772246187) (lf 15772246187))) (node (node (lf 3020038157) (lf 117660831105040) (lf 3020038157) (lf 3020038157)) (node (lf 11216124825265393434640) (lf 8855446047466539712540) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 1744981) (lf 1004392886789505044) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 101162317971468) (lf 7986667575) (lf 7986667575))) (node (node (lf 1515681) (lf 1116999922186387510) (lf 1515681) (lf 1515681)) (node (lf 8120639529) (lf 8264925065921484406828) (lf 8120639529) (lf 8120639529)) (node (lf 138003407790235) (lf 882810542271004722) (lf 138003407790235) (lf 138003407790235)) (node (lf 1139548161054572732) (lf 882786898073387028) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 270365) (lf 981877083783626768) (lf 270365) (lf 270365)) (node (lf 1614019) (lf 8265069182209072152622) (lf 1614019) (lf 1614019)) (node (lf 9445746397716005126304) (lf 1099000918718709842) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3195173) (lf 7305739406784581795878) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3309923) (lf 9003002003250161090620) (lf 2483200005)) (node (lf 8633913991695749628042) (lf 7822176177757792567324) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8191291231262545068174) (lf 882810539452432392) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943823) (lf 945830695786921992) (lf 16040943823) (lf 16040943823))) (node (node (lf 5435957261) (lf 954870333855924252) (lf 5435957261) (lf 5435957261)) (node (lf 7852204083) (lf 783718698971414568) (lf 7852204083) (lf 7852204083)) (node (lf 134705007206611) (lf 81371108990996) (lf 134705007206611) (lf 134705007206611)) (node (lf 1693423836756607032) (lf 108858899480588) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 14698373275) (lf 981897981551394894) (lf 14698373275) (lf 14698373275)) (node (lf 103916399583387) (lf 1008900880974020652) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605853) (lf 101162318291000) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056415) (lf 6789167521225479897124) (lf 2056415) (lf 2056415))) (node (node (lf 1351717) (lf 1135001672419213328) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 9298167915131978907694) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925283) (lf 74774038544392) (lf 1925283) (lf 1925283)) (node (lf 3391797) (lf 846770195682263082) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 9002956971651933814852) (lf 11208302727)) (node (lf 59926403915789) (lf 9150359765465805717532) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436416017) (lf 122606552645644) (lf 5436416017) (lf 5436416017)) (node (lf 16846332147) (lf 1098959680723648524) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161436819) (lf 1008913530189774888) (lf 14161436819) (lf 14161436819)) (node (lf 7852040213) (lf 954855485617012776) (lf 7852040213) (lf 7852040213)) (node (lf 12618104422856248672278) (lf 990882084351082532) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255135803) (lf 6567779561946705330196) (lf 8255135803) (lf 8255135803))) (node (node (lf 121508719730837) (lf 1008926176385433690) (lf 121508719730837) (lf 121508719730837)) (node (lf 8389107771) (lf 8855446056262632734764) (lf 8389107771) (lf 8389107771)) (node (lf 139103322218709) (lf 945863686705791044) (lf 139103322218709) (lf 139103322218709)) (node (lf 1056881) (lf 8117396144929766834212) (lf 1056881) (lf 1056881))) (node (node (lf 127005338443943) (lf 1008906378532012048) (lf 127005338443943) (lf 127005338443943)) (node (lf 12101424440460528091144) (lf 8855392020763685584954) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15369543845) (lf 6125057697579801018376) (lf 15369543845) (lf 15369543845)) (node (lf 3440961) (lf 7453367409167124955186) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11342520455) (lf 92369915805712) (lf 1098989367538319434) (lf 11342520455)) (node (lf 1071961176664260774) (lf 9297996768450533867548) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 50033618231379) (lf 108864469516300) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664576213) (lf 91266713174028) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1499287) (lf 878301994572759086) (lf 1499287) (lf 1499287)) (node (lf 100617327796375) (lf 8265123222106065813544) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843413) (lf 990896932522786854) (lf 1843413) (lf 1843413)) (node (lf 68726792364093) (lf 801722104780570644) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1319063) (lf 85766739034128) (lf 1319063) (lf 1319063)) (node (lf 138551150198940) (lf 7822257252446690033710) (lf 138551150198940) (lf 138551150198940)) (node (lf 1827023) (lf 1098987168514957382) (lf 1827023) (lf 1827023)) (node (lf 3293449) (lf 7748524313849688014884) (lf 3293449) (lf 3293449))) (node (node (lf 2751782921) (lf 131948912115728) (lf 2751782921) (lf 2751782921)) (node (lf 5436432397) (lf 1135030259721961544) (lf 5436432397) (lf 5436432397)) (node (lf 16175112361) (lf 7674611221371986198536) (lf 16175112361) (lf 16175112361)) (node (lf 3539273) (lf 846777892263657528) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1335435) (lf 3391835) (lf 7674728343549600366652) (lf 1335435)) (node (lf 90068884532266470469812234) (lf 1117012562409111568) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100948774286038799349235726) (lf 9150666042126304673878) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8389533805) (lf 8117450172732132589576) (lf 8389533805) (lf 8389533805))) (node (node (lf 3154255887) (lf 123158389325840) (lf 3154255887) (lf 3154255887)) (node (lf 102816619585683) (lf 6862963506918730334248) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135158341) (lf 1004400583371014164) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880279) (lf 909830483788398604) (lf 16577880279) (lf 16577880279))) (node (node (lf 3959660571) (lf 1008913531397734458) (lf 3959660571) (lf 3959660571)) (node (lf 16711622825) (lf 819749695013699628) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029609626) (lf 105015306715186) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056879) (lf 8117477200926966628372) (lf 1056879) (lf 1056879))) (node (node (lf 794657) (lf 1134999473395925008) (lf 794657) (lf 794657)) (node (lf 1613893) (lf 8265096203806836424750) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 1098999263142862940) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 846767996659007526) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3441009) (lf 891820485607211076) (lf 11074084997)) (node (lf 3020251149) (lf 9150341751067296202780) (lf 3020251149) (lf 3020251149)) (node (lf 1712209) (lf 990896930509520904) (lf 1712209) (lf 1712209)) (node (lf 16040714415) (lf 1098953083654602760) (lf 16040714415) (lf 16040714415))) (node (node (lf 3422724115) (lf 1116999920441557020) (lf 3422724115) (lf 3422724115)) (node (lf 3422855189) (lf 8264925063722461151272) (lf 3422855189) (lf 3422855189)) (node (lf 16443482325) (lf 860288694903832612) (lf 16443482325) (lf 16443482325)) (node (lf 16712130745) (lf 990902974870536204) (lf 16712130745) (lf 16712130745))) (node (node (lf 51129237020685) (lf 1135020368882270286) (lf 51129237020685) (lf 51129237020685)) (node (lf 138001260109995) (lf 7896134299634698403884) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389402717) (lf 882810542942093372) (lf 8389402717) (lf 8389402717)) (node (lf 2023615) (lf 6936777502612443775012) (lf 2023615) (lf 2023615))) (node (node (lf 1026915284316102818) (lf 927837185984806928) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 98531217821735768159698950) (lf 8855274924974350483510) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876069) (lf 6272559592575707807752) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 7674737340853250474026) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208417415) (lf 3506557) (lf 7674755370644922777670) (lf 11208417415)) (node (lf 103365704237220) (lf 7822203199355556839452) (lf 103365704237220) (lf 103365704237220)) (node (lf 62128917192777) (lf 105015306240012) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577880243) (lf 846766893925957644) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981046450943836164) (lf 1135014319756378152) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11363716797751540088852) (lf 1116985074618269736) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 14430134423) (lf 122606553235492) (lf 14430134423) (lf 14430134423)) (node (lf 16980598971) (lf 7305649324896429572116) (lf 16980598971) (lf 16980598971))) (node (node (lf 990895282853224602) (lf 1080987068958376032) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 499757) (lf 9298239971626505338924) (lf 499757) (lf 499757)) (node (lf 1135030266232520916) (lf 107764958199876) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17249050849) (lf 7674692301558441803812) (lf 17249050849) (lf 17249050849))) (node (node (lf 100617059360903) (lf 102259413696528) (lf 100617059360903) (lf 100617059360903)) (node (lf 129207314800843) (lf 9298167921729048674362) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023655) (lf 7231862342004387381256) (lf 2023655) (lf 2023655)) (node (lf 3178821) (lf 882803390747803698) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2885787659) (lf 107213926793232) (lf 1098992666073202768) (lf 2885787659)) (node (lf 385069) (lf 1116978477548503068) (lf 385069) (lf 385069)) (node (lf 102157552558725185994768402) (lf 122609103093772) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104664461525) (lf 936842186350477324) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12282159239) (lf 954870335063883822) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925158) (lf 8855446054063609479208) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 1099000915765919782) (lf 1794139) (lf 1794139)) (node (lf 114852675792886373586534460) (lf 7674674278363839266836) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1269911) (lf 1008892084880637968) (lf 1269911) (lf 1269911)) (node (lf 1564859) (lf 9150422825756193669166) (lf 1564859) (lf 1564859)) (node (lf 12986944728738600452128) (lf 1004423676739420234) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3457297) (lf 909817291930681380) (lf 3457297) (lf 3457297))) (node (node (lf 31338833158153) (lf 981897974504865808) (lf 31338833158153) (lf 31338833158153)) (node (lf 7315628107) (lf 8855392031758801862734) (lf 7315628107) (lf 7315628107)) (node (lf 1117024664420122792) (lf 7231925392399170682888) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3440975) (lf 7674728341350577111096) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3277139) (lf 7674737348549831868472) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 981901273039798288) (lf 11342766245) (lf 11342766245)) (node (lf 5436383245) (lf 8265123246295321624660) (lf 5436383245) (lf 5436383245)) (node (lf 1925227) (lf 7305739390291907379208) (lf 1925227) (lf 1925227))) (node (node (lf 13624270987) (lf 107214866432016) (lf 13624270987) (lf 13624270987)) (node (lf 368681) (lf 9150539909450900865052) (lf 368681) (lf 368681)) (node (lf 133605361377491) (lf 122610311200780) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135041812513980628) (lf 1098976173398310924) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1237129) (lf 1116999921649516590) (lf 1237129) (lf 1237129)) (node (lf 466999) (lf 9298275998224501112872) (lf 466999) (lf 466999)) (node (lf 138003542139091) (lf 990896932791222314) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719037) (lf 7674692292762348781588) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1564823) (lf 783718697226534928) (lf 1564823) (lf 1564823)) (node (lf 1056825) (lf 981880382318772270) (lf 1056825) (lf 1056825)) (node (lf 17248821469) (lf 990906273606893648) (lf 17248821469) (lf 17248821469)) (node (lf 3391773) (lf 9002956954059747770404) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3440993) (lf 9002902924058358759484) (lf 872488965)) (node (lf 129205167038635) (lf 1117024657037197328) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912858300559) (lf 860277697908342792) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211023) (lf 909801898767892488) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222791) (lf 138549404860432) (lf 11745222791) (lf 11745222791)) (node (lf 1089973376620322978) (lf 8043555127638289121320) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327672045589) (lf 1004410478975811604) (lf 64327672045589) (lf 64327672045589)) (node (lf 9150697582724241866934) (lf 936856480001851404) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537361547) (lf 123158389325896) (lf 10537361547) (lf 10537361547)) (node (lf 11584825526706189451290) (lf 8264961094718503436332) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 68725987057755) (lf 882806688410271800) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105595) (lf 8117513229723985657876) (lf 2105595) (lf 2105595))) (node (node (lf 319523) (lf 927836086473162768) (lf 319523) (lf 319523)) (node (lf 116561454579844) (lf 9150548926545760272430) (lf 116561454579844) (lf 116561454579844)) (node (lf 1876131) (lf 666607512983797768) (lf 1876131) (lf 1876131)) (node (lf 3162411) (lf 936839989206581286) (lf 3162411) (lf 3162411)))) (node (node (node (lf 882795696851320965) (lf 3408249) (lf 9002920942854914785348) (lf 882795696851320965)) (node (lf 3020201997) (lf 774704902646890524) (lf 3020201997) (lf 3020201997)) (node (lf 53331750412361) (lf 1098953083654496264) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577380161132323242064) (lf 882786895388639244) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10403094675) (lf 878304193193394216) (lf 10403094675) (lf 10403094675)) (node (lf 7852236857) (lf 7822239234749645635624) (lf 7852236857) (lf 7852236857)) (node (lf 134705007206597) (lf 1004410480049553444) (lf 134705007206597) (lf 134705007206597)) (node (lf 2105593) (lf 114356457701388) (lf 2105593) (lf 2105593))) (node (node (lf 85837127663781805736280076) (lf 1117009268907638868) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227824150620029082) (lf 8265096202707324796972) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718556701) (lf 891820491177246788) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067577) (lf 801730900873592868) (lf 8658067577) (lf 8658067577))) (node (node (lf 30239724216359) (lf 1080959575597105168) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575395639430) (lf 9150539923744552026166) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564517) (lf 7305577260705321746440) (lf 7852564517) (lf 7852564517)) (node (lf 3391803) (lf 7231952437086679138354) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40133315338247) (lf 3441023) (lf 1098987168515063878) (lf 40133315338247)) (node (lf 1433647) (lf 9297942725255005323292) (lf 1433647) (lf 1433647)) (node (lf 131956429430990) (lf 122607894986764) (lf 131956429430990) (lf 131956429430990)) (node (lf 2007157) (lf 990882084149297164) (lf 2007157) (lf 2007157))) (node (node (lf 14295408773) (lf 954870334929666092) (lf 14295408773) (lf 14295408773)) (node (lf 11437512781245968695318) (lf 8043735271623384268840) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 15101255893) (lf 1004400584578973734) (lf 15101255893) (lf 15101255893)) (node (lf 16846119099) (lf 747678909252026388) (lf 16846119099) (lf 16846119099))) (node (node (lf 221207) (lf 1135039060579942512) (lf 221207) (lf 221207)) (node (lf 8389107741) (lf 7896026214343152943150) (lf 8389107741) (lf 8389107741)) (node (lf 794719) (lf 1099000917779185732) (lf 794719) (lf 794719)) (node (lf 3187075) (lf 7453367401470543560740) (lf 3187075) (lf 3187075))) (node (node (lf 8486322021408760414342) (lf 1116994970222805008) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 981897982089117834) (lf 1117009263874179144) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577781959) (lf 8117306057544056471560) (lf 16577781959) (lf 16577781959)) (node (lf 3162439) (lf 990889781804892210) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 936849884811231288) (lf 1335429)) (node (lf 12416524453) (lf 1135023662652096528) (lf 12416524453) (lf 12416524453)) (node (lf 7315628101) (lf 9298167936022699835476) (lf 7315628101) (lf 7315628101)) (node (lf 16040943787) (lf 7231970428395444469768) (lf 16040943787) (lf 16040943787))) (node (node (lf 909820593553129611) (lf 113262784528400) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 335889) (lf 9298122869240100470812) (lf 335889) (lf 335889)) (node (lf 8929188018558074372242) (lf 134153237331980) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147495) (lf 909828284765110284) (lf 8121147495) (lf 8121147495))) (node (node (lf 1515669) (lf 1008913531129298998) (lf 1515669) (lf 1515669)) (node (lf 466985) (lf 7600842279266732589100) (lf 466985) (lf 466985)) (node (lf 138003542139035) (lf 860288695843356722) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153060609606975676) (lf 7674728321559367811092) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 8191210140627507527822) (lf 927833887449874448) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 581699) (lf 1135002771931070510) (lf 581699) (lf 581699)) (node (lf 17248821457) (lf 1004423677276291154) (lf 17248821457) (lf 17248821457)) (node (lf 3359007) (lf 6789203551122010554406) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 936852083834486844) (lf 1409392645)) (node (lf 8633913991695816810658) (lf 6420223628153316507676) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 131405532717255) (lf 1004403881100640264) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194343) (lf 936823496532164616) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973581) (lf 878297595318222876) (lf 1140973581) (lf 1140973581)) (node (lf 4094107699) (lf 9297933724652820332584) (lf 4094107699) (lf 4094107699)) (node (lf 14295916741) (lf 990873288258060308) (lf 14295916741) (lf 14295916741)) (node (lf 13872528070710259515448) (lf 1098986069003108364) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14698111123) (lf 138551552344136) (lf 14698111123) (lf 14698111123)) (node (lf 103916399648939) (lf 8855274919476792344620) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398294557) (lf 1004413779926663224) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105535) (lf 1098959680724369428) (lf 2105535) (lf 2105535))) (node (node (lf 1368227) (lf 1008900880973791248) (lf 1368227) (lf 1368227)) (node (lf 47834058006599) (lf 9150566940944269787182) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892515) (lf 882780298318807048) (lf 1892515) (lf 1892515)) (node (lf 3211569) (lf 7231925411090868355114) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4765048839) (lf 3506553) (lf 9002947964452679057476) (lf 4765048839)) (node (lf 7315234829) (lf 8043555121041219354652) (lf 7315234829) (lf 7315234829)) (node (lf 62127843434513) (lf 122605478772748) (lf 62127843434513) (lf 62127843434513)) (node (lf 1990771) (lf 945837291111350284) (lf 1990771) (lf 1990771))) (node (node (lf 14161207443) (lf 963877533915988008) (lf 14161207443) (lf 14161207443)) (node (lf 4093943829) (lf 8264979106917989695528) (lf 4093943829) (lf 4093943829)) (node (lf 9003002017000365523092) (lf 1004417077119418404) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056315) (lf 120953527566348) (lf 2056315) (lf 2056315))) (node (node (lf 103914654638229) (lf 1080981571400237142) (lf 103914654638229) (lf 103914654638229)) (node (lf 499771) (lf 8855401020266358947884) (lf 499771) (lf 499771)) (node (lf 139103053766869) (lf 936856487451033668) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658034785) (lf 7305739405685070168100) (lf 8658034785) (lf 8658034785))) (node (node (lf 88859811120682653817520134) (lf 927841584031383568) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453641) (lf 9150666024534118629430) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876133) (lf 8117233999950018412552) (lf 1876133) (lf 1876133)) (node (lf 3350935) (lf 7231970451485188653106) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605864921497911300) (lf 107213658325027) (lf 945866979670638666) (lf 79791760605864921497911300)) (node (lf 131403384971431) (lf 8855256896282189807644) (lf 131403384971431) (lf 131403384971431)) (node (lf 131956429430990) (lf 107764957872140) (lf 131956429430990) (lf 131956429430990)) (node (lf 8389566549) (lf 846767993437601804) (lf 8389566549) (lf 8389566549))) (node (node (lf 5838921751) (lf 1080971124496269356) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669491) (lf 9298113868637915480104) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843415) (lf 1004406082137194534) (lf 1843415) (lf 1843415)) (node (lf 68727329366109) (lf 7305712375291212873748) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 778263) (lf 783712100156669968) (lf 778263) (lf 778263)) (node (lf 139100905906333) (lf 9297978763947629002798) (lf 139100905906333) (lf 139100905906333)) (node (lf 1843423) (lf 108864469827654) (lf 1843423) (lf 1843423)) (node (lf 3293443) (lf 882795694166409252) (lf 3293443) (lf 3293443))) (node (node (lf 31338833174565) (lf 117653516124176) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436432453) (lf 1080983764853276744) (lf 5436432453) (lf 5436432453)) (node (lf 16175128745) (lf 7674593206973476683784) (lf 16175128745) (lf 16175128745)) (node (lf 3375433) (lf 7305757431078695960632) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 9003002001051137835064) (lf 1335431)) (node (lf 1400875) (lf 1117010363385823248) (lf 1400875) (lf 1400875)) (node (lf 12249052440094292082700) (lf 8265123247394833252438) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 1126030764498567338) (lf 9002857859474782650376) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 3020136461) (lf 119857706909712) (lf 3020136461) (lf 3020136461)) (node (lf 1466419) (lf 9298167905236374257692) (lf 1466419) (lf 1466419)) (node (lf 51132995625029) (lf 860278798225293332) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130803) (lf 1098979471933243404) (lf 16712130803) (lf 16712130803))) (node (node (lf 1515657) (lf 1135014320695902262) (lf 1515657) (lf 1515657)) (node (lf 12416639145) (lf 8855220876281263800364) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029675210) (lf 1004410480989077554) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609204125884) (lf 9002893894868871446548) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 6509830173) (lf 1008898681950502928) (lf 6509830173) (lf 6509830173)) (node (lf 1630403) (lf 9150512897748741242926) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 120959097733212) (lf 843877) (lf 843877)) (node (lf 3227941) (lf 7674674288259443916838) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630683653) (lf 3342691) (lf 1098981670956924988) (lf 4630683653)) (node (lf 1417261) (lf 8043537106642709839900) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297806) (lf 882780300131205128) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943791) (lf 9002956938666584981512) (lf 16040943791) (lf 16040943791))) (node (node (lf 5435957257) (lf 963877533110681628) (lf 5435957257) (lf 5435957257)) (node (lf 4094058533) (lf 7600842277067709333544) (lf 4094058533) (lf 4094058533)) (node (lf 121510330785941) (lf 1099000914557960212) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130805) (lf 1098987168514752524) (lf 16712130805) (lf 16712130805))) (node (node (lf 8043618171440365453450) (lf 1008919579315667022) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001394393259) (lf 1080958476085690412) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510321749) (lf 122607895412792) (lf 6510321749) (lf 6510321749)) (node (lf 2056383) (lf 7231889378995314442276) (lf 2056383) (lf 2056383))) (node (node (lf 88255274378863047984037892) (lf 819750793317302288) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687883271) (lf 9150666020136072118318) (lf 56630687883271) (lf 56630687883271)) (node (lf 1990851) (lf 1098953083653816328) (lf 1990851) (lf 1990851)) (node (lf 3424565) (lf 7674728333653995716650) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355786375) (lf 3391869) (lf 990899677409542212) (lf 13355786375)) (node (lf 59927477723149) (lf 9297933718055750565916) (lf 59927477723149) (lf 59927477723149)) (node (lf 7584096337) (lf 105014500835340) (lf 7584096337) (lf 7584096337)) (node (lf 16443662547) (lf 765702099425329164) (lf 16443662547) (lf 16443662547))) (node (node (lf 7748434236364146507923) (lf 1080971124227833896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363464596172407341076) (lf 963862685005971496) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 12618104422856248573974) (lf 1004423674189283364) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599027) (lf 6789140490831622602772) (lf 16980599027) (lf 16980599027))) (node (node (lf 846764701413228692) (lf 1080983770423492698) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 4094124061) (lf 9150593961442522431532) (lf 4094124061) (lf 4094124061)) (node (lf 123709890928797) (lf 945863680263340100) (lf 123709890928797) (lf 123709890928797)) (node (lf 1056865) (lf 828752498637864996) (lf 1056865) (lf 1056865))) (node (node (lf 100616656707719) (lf 1080963973643681808) (lf 100616656707719) (lf 100616656707719)) (node (lf 1477224663142154248) (lf 9298113878533520130106) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1892455) (lf 6272631650169745866760) (lf 1892455) (lf 1892455)) (node (lf 3506497) (lf 7674728338052042227762) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11342520453) (lf 107213658325008) (lf 945870278205522000) (lf 11342520453)) (node (lf 1071961176664260750) (lf 954848888547246108) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 63227757764691) (lf 108858027065356) (lf 63227757764691) (lf 63227757764691)) (node (lf 139104933028069) (lf 1098969576328445964) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1761431) (lf 837765199141748782) (lf 1761431) (lf 1761431)) (node (lf 135801968418983) (lf 8855419032465845207080) (lf 135801968418983) (lf 135801968418983)) (node (lf 2040021) (lf 1004423674323501094) (lf 2040021) (lf 2040021)) (node (lf 114852675792889672658419804) (lf 9002812830075578630164) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319055) (lf 927827290380009488) (lf 1319055) (lf 1319055)) (node (lf 1135011022429847708) (lf 7896044228741662457902) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1843297) (lf 1099000917913403462) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 891802893421166628) (lf 3326217) (lf 3326217))) (node (node (lf 31338833174537) (lf 136347495497744) (lf 31338833174537) (lf 31338833174537)) (node (lf 6241738821) (lf 1117024657037197384) (lf 6241738821) (lf 6241738821)) (node (lf 16711983273) (lf 765686710691774472) (lf 16711983273) (lf 16711983273)) (node (lf 3375437) (lf 9002857885863061717048) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597579) (lf 3473755) (lf 8117450201319434911804) (lf 1597579)) (node (lf 102816082665643) (lf 1135026961187029008) (lf 102816082665643) (lf 102816082665643)) (node (lf 100949364644900102929465358) (lf 9298167939321234718810) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194605) (lf 882780301003620360) (lf 7584194605) (lf 7584194605))) (node (node (lf 5301739535) (lf 131952334995472) (lf 5301739535) (lf 5301739535)) (node (lf 133603213631667) (lf 774711499716657192) (lf 133603213631667) (lf 133603213631667)) (node (lf 46734814781461) (lf 1004403881905946644) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880247) (lf 936852081955274764) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107144219) (lf 113260637044808) (lf 6107144219) (lf 6107144219)) (node (lf 136351858475176) (lf 7600878308063751618604) (lf 136351858475176) (lf 136351858475176)) (node (lf 9224371956382669815962) (lf 122607492759602) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007735) (lf 909808495837659156) (lf 1007735) (lf 1007735))) (node (node (lf 1319069) (lf 783720896249823248) (lf 1319069) (lf 1319069)) (node (lf 5704851525) (lf 8855392014166615818286) (lf 5704851525) (lf 5704851525)) (node (lf 1892581) (lf 1099000919389798492) (lf 1892581) (lf 1892581)) (node (lf 3211559) (lf 7674728331454972461094) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 9002902928456405270596) (lf 13221568645)) (node (lf 7315234859) (lf 9297915703657241051164) (lf 7315234859) (lf 7315234859)) (node (lf 5436465225) (lf 1004423672310235144) (lf 5436465225) (lf 5436465225)) (node (lf 8855513644349823500462) (lf 738671705165299724) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570207763) (lf 1135014318951071772) (lf 5570207763) (lf 5570207763)) (node (lf 7852154917) (lf 8855220874082240544808) (lf 7852154917) (lf 7852154917)) (node (lf 14832803989) (lf 1004403882979688484) (lf 14832803989) (lf 14832803989)) (node (lf 17249018101) (lf 111057922768908) (lf 17249018101) (lf 17249018101))) (node (node (lf 51131384569877) (lf 981901280086278228) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001260109979) (lf 8265069181109560524844) (lf 138001260109979) (lf 138001260109979)) (node (lf 6510321693) (lf 882808887433527356) (lf 6510321693) (lf 6510321693)) (node (lf 1958111) (lf 7231925407792333471780) (lf 1958111) (lf 1958111))) (node (node (lf 8412490009117514285188) (lf 954858784151683088) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 118211393151111) (lf 1008906378532159542) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852630117) (lf 6567707497755597504520) (lf 7852630117) (lf 7852630117)) (node (lf 3424567) (lf 936842188229836842) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355901063) (lf 3539325) (lf 936857581392625734) (lf 13355901063)) (node (lf 11611226276) (lf 7895990175650529263644) (lf 11611226276) (lf 11611226276)) (node (lf 53331750363153) (lf 97862910623756) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846315731) (lf 882795691481792524) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537312403) (lf 783720904101576748) (lf 10537312403) (lf 10537312403)) (node (lf 1499191) (lf 1134999473396187176) (lf 1499191) (lf 1499191)) (node (lf 16577650887) (lf 1098983323445657636) (lf 16577650887) (lf 16577650887)) (node (lf 16846315739) (lf 7674584206371291693076) (lf 16846315739) (lf 16846315739))) (node (node (lf 990895282651873428) (lf 1117015863829921888) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 499741) (lf 9298276000423524368428) (lf 499741) (lf 499741)) (node (lf 1008927827197329564) (lf 107759388057668) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17249018097) (lf 8117414159328276348964) (lf 17249018097) (lf 17249018097))) (node (node (lf 127005875364007) (lf 927843783054671888) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410416439435) (lf 1008919572671742024) (lf 120410416439435) (lf 120410416439435)) (node (lf 1892551) (lf 7305649318299359805448) (lf 1892551) (lf 1892551)) (node (lf 3195205) (lf 9002893911361545863218) (lf 3195205) (lf 3195205)))) (node (node (node (lf 5033271307) (lf 107214061027344) (lf 9003002015344788996178) (lf 5033271307)) (node (lf 385065) (lf 1134992876326420508) (lf 385065) (lf 385065)) (node (lf 102158438002440724053245970) (lf 114355585286156) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9298276040563618513108) (lf 93465736462348) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14429642887) (lf 963877534318641198) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651925142) (lf 9150593959243499175976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398278219) (lf 860288695306485802) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245789) (lf 7748461254658811691028) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1269903) (lf 1080949679992307728) (lf 1269903) (lf 1269903)) (node (lf 1564855) (lf 9297996778346138517550) (lf 1564855) (lf 1564855)) (node (lf 12987084341976450695200) (lf 111063493083210) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490065) (lf 8117504231320823922724) (lf 3490065) (lf 3490065))) (node (node (lf 3825541129) (lf 1008919572671741968) (lf 3825541129) (lf 3825541129)) (node (lf 6241738765) (lf 8043744299713359953998) (lf 6241738765) (lf 6241738765)) (node (lf 131956832239784) (lf 801715507710803976) (lf 131956832239784) (lf 131956832239784)) (node (lf 3457359) (lf 7748515317645549535288) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 1106053) (lf 3293523) (lf 891813888537444408) (lf 1106053)) (node (lf 12416524455) (lf 1008922871206674448) (lf 12416524455) (lf 12416524455)) (node (lf 7315628113) (lf 8855419056655101018196) (lf 7315628113) (lf 7315628113)) (node (lf 7315742763) (lf 7674674271766769500168) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476885643) (lf 10939334672) (lf 11476885643) (lf 11476885643)) (node (lf 368657) (lf 8043744272225569259548) (lf 368657) (lf 368657)) (node (lf 133605092909203) (lf 12818677772) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135043461982748884) (lf 846777889042399244) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1515671) (lf 1135014320159031342) (lf 1515671) (lf 1515671)) (node (lf 8120639543) (lf 6715398563727063498796) (lf 8120639543) (lf 8120639543)) (node (lf 121510733439131) (lf 1004423674591936554) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224522429) (lf 9002857866071852417044) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1826967) (lf 819747494782369808) (lf 1826967) (lf 1826967)) (node (lf 1441222253529727008) (lf 1008901980485648430) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 15101304993) (lf 1004423677142073424) (lf 15101304993) (lf 15101304993)) (node (lf 3440925) (lf 990882085223497764) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3473761) (lf 7674755365147364638780) (lf 1409359877)) (node (lf 102816082649227) (lf 1135039055815114768) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405666967751) (lf 860285394489851912) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449960495) (lf 9002920909869565952008) (lf 7449960495) (lf 7449960495))) (node (node (lf 13892706439) (lf 138551552344080) (lf 13892706439) (lf 13892706439)) (node (lf 1089971177395601554) (lf 8264916056523206393896) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327135043605) (lf 1004411578487455764) (lf 64327135043605) (lf 64327135043605)) (node (lf 2039929) (lf 945863679390810124) (lf 2039929) (lf 2039929))) (node (node (lf 12550643867) (lf 131954482479176) (lf 12550643867) (lf 12550643867)) (node (lf 11585104750433446281258) (lf 8855256905078282829868) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 53332555816989) (lf 1004410481391730744) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105591) (lf 9002956945263654748180) (lf 2105591) (lf 2105591))) (node (node (lf 352291) (lf 954857684640038928) (lf 352291) (lf 352291)) (node (lf 125357547602052) (lf 9298122879135705120814) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925351) (lf 738665108095467528) (lf 1925351) (lf 1925351)) (node (lf 3195179) (lf 990883184735125542) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1105927) (lf 3424633) (lf 7748569367438147846212) (lf 1105927)) (node (lf 7315234853) (lf 7600833263271384809500) (lf 7315234853) (lf 7315234853)) (node (lf 62127843434569) (lf 1099000913752653832) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194321) (lf 891794094777597964) (lf 16175194321) (lf 16175194321))) (node (node (lf 12013707411) (lf 107213658587176) (lf 12013707411) (lf 12013707411)) (node (lf 3825508373) (lf 7896026211044618059816) (lf 3825508373) (lf 3825508373)) (node (lf 121510330671253) (lf 891817740586237988) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249018041) (lf 1098992666072973324) (lf 17249018041) (lf 17249018041))) (node (node (lf 103914386186389) (lf 1135023667417153620) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227824150619963546) (lf 8855392013067104190508) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389369885) (lf 891820484734795844) (lf 8389369885) (lf 8389369885)) (node (lf 8658067553) (lf 9002812838871671652388) (lf 8658067553) (lf 8658067553))) (node (node (lf 56627600613383) (lf 1116988373152940048) (lf 56627600613383) (lf 56627600613383)) (node (lf 8486466157489704943750) (lf 8855401025763917086774) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6778560549) (lf 7453151213295266594824) (lf 6778560549) (lf 6778560549)) (node (lf 3440955) (lf 7305739413381651562546) (lf 3440955) (lf 3440955)))) (node (node (node (lf 40133315338245) (lf 3473791) (lf 8117504252211544850506) (lf 40133315338245)) (node (lf 3154468903) (lf 819740898920677404) (lf 3154468903) (lf 3154468903)) (node (lf 15034097870) (lf 105015977410572) (lf 15034097870) (lf 15034097870)) (node (lf 68727597867093) (lf 90167201529868) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 954848892909928580) (lf 1008900885470511148) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437512781245968597014) (lf 8265096200508301541416) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 16711868629) (lf 860288695038050342) (lf 16711868629) (lf 16711868629)) (node (lf 9298289549712696230074) (lf 6789203541226405904404) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 221199) (lf 1135043458626453624) (lf 221199) (lf 221199)) (node (lf 103916399599773) (lf 8264961095818015064110) (lf 103916399599773) (lf 103916399599773)) (node (lf 778331) (lf 1004417079401119814) (lf 778331) (lf 778331)) (node (lf 3195139) (lf 7674728330355460833316) (lf 3195139) (lf 3195139))) (node (node (lf 8486322024707295297670) (lf 1135009369000722448) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053955576127045770) (lf 1135023662652096584) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577781927) (lf 738665112927502344) (lf 16577781927) (lf 16577781927)) (node (lf 3211591) (lf 9003001997752602951730) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 9002947957855609290808) (lf 1597573)) (node (lf 11342749833) (lf 981902372551442448) (lf 11342749833) (lf 11342749833)) (node (lf 6241689613) (lf 9150666041026793046100) (lf 6241689613) (lf 6241689613)) (node (lf 16846250187) (lf 7305757404690416893960) (lf 16846250187) (lf 16846250187))) (node (node (lf 24740152582155) (lf 116561319460880) (lf 24740152582155) (lf 24740152582155)) (node (lf 925737) (lf 8265123215508996046876) (lf 925737) (lf 925737)) (node (lf 8929206032956583854226) (lf 134148203995148) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147479) (lf 936849882931986444) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416458889) (lf 1080971125167358006) (lf 12416458889) (lf 12416458889)) (node (lf 991289) (lf 7822203208151649861676) (lf 991289) (lf 991289)) (node (lf 138003407855819) (lf 1004403883919212594) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872513900345000124) (lf 7748515297854340235284) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1318945) (lf 954855485616750608) (lf 1318945) (lf 1318945)) (node (lf 614467) (lf 7822347324439237607470) (lf 614467) (lf 614467)) (node (lf 15101206689) (lf 115455969452114) (lf 15101206689) (lf 15101206689)) (node (lf 3490079) (lf 7231925408891845099558) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483134469) (lf 3162467) (lf 9002947960054632546364) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 6862945485923151052828) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 113813078204559) (lf 860290892048072712) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194319) (lf 9002947931467330224136) (lf 16175194319) (lf 16175194319))) (node (node (lf 1140973577) (lf 878301993364799516) (lf 1140973577) (lf 1140973577)) (node (lf 3825623077) (lf 6715398561528040243240) (lf 3825623077) (lf 3825623077)) (node (lf 16443416787) (lf 1004423673115541524) (lf 16443416787) (lf 16443416787)) (node (lf 1693419988264583224) (lf 936857579513495564) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 12550627467) (lf 954876383787122766) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648923) (lf 9297996777246626889772) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389369947) (lf 1004418177973239864) (lf 8389369947) (lf 8389369947)) (node (lf 2056439) (lf 6789149506826970382372) (lf 2056439) (lf 2056439))) (node (node (lf 1400995) (lf 1080958476085461008) (lf 1400995) (lf 1400995)) (node (lf 56630151028807) (lf 8855446057362144362542) (lf 56630151028807) (lf 56630151028807)) (node (lf 1990891) (lf 936823494652559368) (lf 1990891) (lf 1990891)) (node (lf 3244337) (lf 7231952432688632627242) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9597689991) (lf 3539321) (lf 8117513256112264724548) (lf 9597689991)) (node (lf 33538124849165) (lf 8264916049926136627228) (lf 33538124849165) (lf 33538124849165)) (node (lf 6510223433) (lf 105014366601228) (lf 6510223433) (lf 6510223433)) (node (lf 7852679251) (lf 990873288056143884) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013756563) (lf 981891932425502760) (lf 12013756563) (lf 12013756563)) (node (lf 7852236837) (lf 8855274917277769089064) (lf 7852236837) (lf 7852236837)) (node (lf 1761367) (lf 1004418176631062564) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 1098999263142838284) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506840682645) (lf 1135024766928781398) (lf 121506840682645) (lf 121506840682645)) (node (lf 4094124077) (lf 8265123224305089069100) (lf 4094124077) (lf 4094124077)) (node (lf 121510733455517) (lf 936856481008582724) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056889) (lf 7453313358275015016484) (lf 1056889) (lf 1056889))) (node (node (lf 100617059377319) (lf 963870381587218448) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120437257) (lf 1008908577555415098) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 666607518889443336) (lf 16443547845) (lf 16443547845)) (node (lf 3375425) (lf 9002857882564526833714) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205152082650513412) (lf 89620666875920) (lf 990902975944425546) (lf 9740205152082650513412)) (node (lf 131403384971407) (lf 837755297430192156) (lf 131403384971407) (lf 131403384971407)) (node (lf 16107962577) (lf 107758515421196) (lf 16107962577) (lf 16107962577)) (node (lf 139104933028083) (lf 882796790993436684) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237139) (lf 1116987276527599660) (lf 1237139) (lf 1237139)) (node (lf 101717107859607) (lf 8855401018067335692328) (lf 101717107859607) (lf 101717107859607)) (node (lf 2040023) (lf 882810541465698342) (lf 2040023) (lf 2040023)) (node (lf 68727329366077) (lf 7674647256766074994708) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10551960966120767406094) (lf 819740897712504848) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 103916332482716) (lf 837765193034842158) (lf 103916332482716) (lf 103916332482716)) (node (lf 1827035) (lf 108858899685446) (lf 1827035) (lf 1827035)) (node (lf 3178761) (lf 9002893903664964468772) (lf 3178761) (lf 3178761))) (node (node (lf 22542605918217) (lf 119852807815184) (lf 22542605918217) (lf 22542605918217)) (node (lf 6241787979) (lf 1080987063388209224) (lf 6241787979) (lf 6241787979)) (node (lf 16711999657) (lf 747672312182259720) (lf 16711999657) (lf 16711999657)) (node (lf 3424585) (lf 7674692312553558081592) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1597575) (lf 3539287) (lf 1098979471933669432) (lf 1597575)) (node (lf 90068884532267570048622626) (lf 1135024762163740688) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1695823) (lf 8855419057754612645974) (lf 1695823) (lf 1695823)) (node (lf 7584194667) (lf 7674728314962298044424) (lf 7584194667) (lf 7584194667))) (node (node (lf 80999653353768227677749252) (lf 119859854393360) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3959873587) (lf 6420241649148895789096) (lf 3959873587) (lf 3959873587)) (node (lf 64327672045651) (lf 1004393986301149204) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130791) (lf 882808885621522444) (lf 16712130791) (lf 16712130791))) (node (node (lf 828750302433935496) (lf 927848738104918074) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 136901614297257) (lf 9150368781461153497132) (lf 136901614297257) (lf 136901614297257)) (node (lf 8191345281055680184474) (lf 891817741525762098) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056891) (lf 891794097328144404) (lf 1056891) (lf 1056891))) (node (node (lf 270353) (lf 1080956277062172688) (lf 270353) (lf 270353)) (node (lf 1663171) (lf 9298086850338686091310) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 120953527591004) (lf 876645) (lf 876645)) (node (lf 3309861) (lf 828753598149492774) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3244397) (lf 7674737355146901635140) (lf 4630814725)) (node (lf 3020251173) (lf 8264898035527627112476) (lf 3020251173) (lf 3020251173)) (node (lf 8781650092566125265038) (lf 1004410478170505224) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911055) (lf 990866692060708872) (lf 16040911055) (lf 16040911055))) (node (node (lf 82209907356971112272592904) (lf 981891931620196380) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4094058517) (lf 7822203205952626606120) (lf 4094058517) (lf 4094058517)) (node (lf 134704470319253) (lf 860278799299035172) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130805) (lf 936859778536783884) (lf 16712130805) (lf 16712130805))) (node (node (lf 1286173) (lf 1080977173353726030) (lf 1286173) (lf 1286173)) (node (lf 138001394393243) (lf 1116987273641525292) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725987057749) (lf 1098983324787834936) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023663) (lf 765702103854563364) (lf 2023663) (lf 2023663))) (node (node (lf 95119098552453) (lf 837765192095219728) (lf 95119098552453) (lf 95119098552453)) (node (lf 98530627489893313900199942) (lf 9298239972726016966702) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990819) (lf 6051198663690790535176) (lf 1990819) (lf 1990819)) (node (lf 3506485) (lf 8117450191423830261802) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11208351879) (lf 3416479) (lf 9003002007648207601732) (lf 11208351879)) (node (lf 103915460059301) (lf 6862972507520915324956) (lf 103915460059301) (lf 103915460059301)) (node (lf 6510223377) (lf 91265840758796) (lf 6510223377) (lf 6510223377)) (node (lf 16443662515) (lf 801730896981164044) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 1116985077504344104) (lf 1220629) (lf 1220629)) (node (lf 11363716799950966112292) (lf 1008898681950765096) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 14430134471) (lf 105014367191076) (lf 14430134471) (lf 14430134471)) (node (lf 16980599019) (lf 6936714443421567451156) (lf 16980599019) (lf 16980599019))) (node (node (lf 990879889489084564) (lf 1117012567442522202) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8389107771) (lf 9298167914032467279916) (lf 8389107771) (lf 8389107771)) (node (lf 139103322218653) (lf 990899676537126980) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050873) (lf 9002839860469435924516) (lf 17249050873) (lf 17249050873))) (node (node (lf 127005875314855) (lf 1116992771199516688) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 8265123232001670463546) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 6567779555349635563528) (lf 6912794663) (lf 6912794663)) (node (lf 3522881) (lf 7748515314347014651954) (lf 3522881) (lf 3522881)))) (node (node (node (lf 92368171745412) (lf 94560953065488) (lf 990906274479308880) (lf 92368171745412)) (node (lf 1071961176664227982) (lf 1008892084880998428) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 50033618214931) (lf 111063492804620) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104933028053) (lf 846770192460890124) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12282159251) (lf 878304193596047406) (lf 12282159251) (lf 12282159251)) (node (lf 135801968320663) (lf 9150566937645734903848) (lf 135801968320663) (lf 135801968320663)) (node (lf 2040033) (lf 105014501408806) (lf 2040033) (lf 2040033)) (node (lf 114852675792889672658288700) (lf 6936804515414115024916) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1564833) (lf 954848888546885648) (lf 1564833) (lf 1564833)) (node (lf 1135011022429847708) (lf 8264979110216524578862) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 53332555735073) (lf 990902981514461258) (lf 53332555735073) (lf 53332555735073)) (node (lf 3178765) (lf 9002902910864219226148) (lf 3178765) (lf 3178765))) (node (node (lf 3825541157) (lf 138546787188752) (lf 3825541157) (lf 3825541157)) (node (lf 7315480645) (lf 1135039055815114824) (lf 7315480645) (lf 7315480645)) (node (lf 16712081577) (lf 9002776794681489833992) (lf 16712081577) (lf 16712081577)) (node (lf 3359055) (lf 7305793459875714990136) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597587) (lf 3318163) (lf 882808888305942588) (lf 1597587)) (node (lf 96218878664843) (lf 1080987063388209168) (lf 96218878664843) (lf 96218878664843)) (node (lf 100949364644900102929432590) (lf 9298276037806919712880) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389500973) (lf 9002893888271801679880) (lf 8389500973) (lf 8389500973))) (node (node (lf 5301985295) (lf 131954482479120) (lf 5301985295) (lf 5301985295)) (node (lf 133602945163411) (lf 7600833269868454576168) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327135158293) (lf 1004406080929234964) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781975) (lf 990895278289027084) (lf 16577781975) (lf 16577781975))) (node (node (lf 3959644171) (lf 113262784528456) (lf 3959644171) (lf 3959644171)) (node (lf 1531963) (lf 7822239236948668891180) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 1099000916571226162) (lf 1810525) (lf 1810525)) (node (lf 1007727) (lf 8117504222524730900500) (lf 1007727) (lf 1007727))) (node (node (lf 15100813469) (lf 819749693805658128) (lf 15100813469) (lf 15100813469)) (node (lf 55531042054213) (lf 9150539919346505515054) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925349) (lf 134153237332076) (lf 1925349) (lf 1925349)) (node (lf 3227943) (lf 882796793678037030) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074183301) (lf 3506545) (lf 7674755369545411149892) (lf 11074183301)) (node (lf 24741897609229) (lf 6420241642551826022428) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223439) (lf 105012488142856) (lf 6510223439) (lf 6510223439)) (node (lf 1974385) (lf 801722100888010764) (lf 1974385) (lf 1974385))) (node (node (lf 5570256915) (lf 783718705078321192) (lf 5570256915) (lf 5570256915)) (node (lf 7852154901) (lf 9150368779262130241576) (lf 7852154901) (lf 7852154901)) (node (lf 16443416773) (lf 860290893927120932) (lf 16443416773) (lf 16443416773)) (node (lf 2040053) (lf 1098989367538040844) (lf 2040053) (lf 2040053))) (node (node (lf 51131384569869) (lf 1008922871206674467) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001260044443) (lf 8855364991469339918380) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725987057693) (lf 990896933999181884) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958079) (lf 7305712384087305895972) (lf 1958079) (lf 1958079))) (node (node (lf 1026913085091496068) (lf 963865983540641808) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1035945575865442498) (lf 1080963973643829302) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7315693637) (lf 6789068426640514777096) (lf 7315693637) (lf 7315693637)) (node (lf 3506487) (lf 990885383758381098) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13356032135) (lf 3359103) (lf 9002947965552190685254) (lf 13356032135)) (node (lf 12617883818) (lf 8264925057125391384604) (lf 12617883818) (lf 12617883818)) (node (lf 62127843385361) (lf 122607492284428) (lf 62127843385361) (lf 62127843385361)) (node (lf 16846315699) (lf 891802890870751244) (lf 16846315699) (lf 16846315699))) (node (node (lf 14295408787) (lf 878297596391964716) (lf 14295408787) (lf 14295408787)) (node (lf 31339772796967) (lf 8265069178910537269288) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430036119) (lf 1098968476817285156) (lf 14430036119) (lf 14430036119)) (node (lf 16846315707) (lf 7748371182666264117268) (lf 16846315707) (lf 16846315707))) (node (node (lf 990895282853224596) (lf 1117015865977405536) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1024061) (lf 6863008546213539004462) (lf 1024061) (lf 1024061)) (node (lf 9298167940976811344028) (lf 122608700719172) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17248952545) (lf 846766897147379748) (lf 17248952545) (lf 17248952545))) (node (node (lf 6715398561535624495238) (lf 963872580610506768) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129206509461643) (lf 1080977167783411784) (lf 129206509461643) (lf 129206509461643)) (node (lf 1892519) (lf 7453223270889304653832) (lf 1892519) (lf 1892519)) (node (lf 3260741) (lf 9002902918560800620594) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2885804043) (lf 100066497314832) (lf 1098999263142969436) (lf 2885804043)) (node (lf 385041) (lf 8043735265026314502172) (lf 385041) (lf 385041)) (node (lf 102158438020455122562727954) (lf 115455096930316) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982863588) (lf 1098971775351734284) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14429905047) (lf 981891932828155950) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651826838) (lf 9298167911833444024360) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961242) (lf 1004403883382341674) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245757) (lf 8117396136133673811988) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1564827) (lf 1116978477548142608) (lf 1564827) (lf 1564827)) (node (lf 1564847) (lf 927837185985019950) (lf 1564847) (lf 1564847)) (node (lf 106390194929471084095471648) (lf 111057922941002) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3277077) (lf 936838889694953508) (lf 3277077) (lf 3277077))) (node (node (lf 10920724715757726105608) (lf 1080977167783411728) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7315480589) (lf 9298122896727891165262) (lf 7315480589) (lf 7315480589)) (node (lf 136354878750888) (lf 9002812823478508863496) (lf 136354878750888) (lf 136354878750888)) (node (lf 3490127) (lf 8117450199120411656248) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 1138821) (lf 3342675) (lf 9002902921859335503928) (lf 1138821)) (node (lf 11342766217) (lf 1080980466318344208) (lf 11342766217) (lf 11342766217)) (node (lf 6241787917) (lf 8855446078252865290324) (lf 6241787917) (lf 6241787917)) (node (lf 7181262891) (lf 828737105475076104) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624369291) (lf 13086818320) (lf 13624369291) (lf 13624369291)) (node (lf 925741) (lf 8265105201110486532124) (lf 925741) (lf 925741)) (node (lf 8929206034056162730178) (lf 7248535564) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2023543) (lf 882806686598234124) (lf 2023543) (lf 2023543))) (node (node (lf 1319061) (lf 927848737836482614) (lf 1319061) (lf 1319061)) (node (lf 3825655849) (lf 6862972516317008347180) (lf 3825655849) (lf 3825655849)) (node (lf 138003542139083) (lf 105014769844266) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104664395965) (lf 7305793440084505690132) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1564815) (lf 837761893560287248) (lf 1564815) (lf 1564815)) (node (lf 1597507) (lf 1080959575597318190) (lf 1597507) (lf 1597507)) (node (lf 141302345474257) (lf 114356457824336) (lf 141302345474257) (lf 141302345474257)) (node (lf 3490077) (lf 9003001990056021557284) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 909830486070214716) (lf 2483101701)) (node (lf 129205167022219) (lf 1135043453861691408) (lf 129205167022219) (lf 129205167022219)) (node (lf 114912858267791) (lf 1004400582565707784) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449731119) (lf 7748569334452799012872) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892968591) (lf 878296495806578716) (lf 13892968591) (lf 13892968591)) (node (lf 1089973376418857106) (lf 8855211866882985787432) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12544308438262509879316) (lf 909808494965243924) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1693423836756623476) (lf 990899676335603724) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 14698127515) (lf 136350381572168) (lf 14698127515) (lf 14698127515)) (node (lf 11585104750433446281242) (lf 9150404810258172526636) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 6241869909) (lf 891817741928415288) (lf 6241869909) (lf 6241869909)) (node (lf 2105583) (lf 990873289130475540) (lf 2105583) (lf 2105583))) (node (node (lf 417827) (lf 963864884028997648) (lf 417827) (lf 417827)) (node (lf 1026937276495052932) (lf 8265123225404600696878) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990887) (lf 828737101985054728) (lf 1990887) (lf 1990887)) (node (lf 3309867) (lf 1098969576329019430) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2617319431) (lf 3449251) (lf 8117504248913009967172) (lf 2617319431)) (node (lf 4094009357) (lf 7822194192156302082076) (lf 4094009357) (lf 4094009357)) (node (lf 44535523123217) (lf 105013292728332) (lf 44535523123217) (lf 44535523123217)) (node (lf 17248952529) (lf 909808493555515404) (lf 17248952529) (lf 17248952529))) (node (node (lf 14161191059) (lf 927848736896958504) (lf 14161191059) (lf 14161191059)) (node (lf 7852204069) (lf 8264961092519480180776) (lf 7852204069) (lf 7852204069)) (node (lf 134705007206549) (lf 1004411579561197604) (lf 134705007206549) (lf 134705007206549)) (node (lf 17249018041) (lf 990907372917112844) (lf 17249018041) (lf 17249018041))) (node (node (lf 121506572230805) (lf 981902379597906006) (lf 121506572230805) (lf 121506572230805)) (node (lf 9224227823600260169882) (lf 9150539918246993887276) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103322218715) (lf 909834889686761540) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056893) (lf 6936804524210208047140) (lf 1056893) (lf 1056893))) (node (node (lf 88858040197222780681601030) (lf 1135002771930857488) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120453701) (lf 8855446061760190873654) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007269) (lf 7674512142180183867400) (lf 2007269) (lf 2007269)) (node (lf 3506491) (lf 7674674294856513683506) (lf 3506491) (lf 3506491)))) (node (node (node (lf 40134926016521) (lf 3506559) (lf 936859780415881290) (lf 40134926016521)) (node (lf 7449468971) (lf 7600878299267658596380) (lf 7449468971) (lf 7449468971)) (node (lf 16107839694) (lf 103360468844556) (lf 16107839694) (lf 16107839694)) (node (lf 8389599349) (lf 1098968476816801804) (lf 8389599349) (lf 8389599349))) (node (node (lf 1237015) (lf 1008913530458210348) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 8855392010868080934952) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761493) (lf 1004403883113906214) (lf 1761493) (lf 1761493)) (node (lf 2072701) (lf 6936777493816350752788) (lf 2072701) (lf 2072701))) (node (node (lf 778267) (lf 756690501989793808) (lf 778267) (lf 778267)) (node (lf 139100906021037) (lf 8855256906177794457646) (lf 139100906021037) (lf 139100906021037)) (node (lf 778327) (lf 990900782491205702) (lf 778327) (lf 778327)) (node (lf 3219847) (lf 7748515306650433257508) (lf 3219847) (lf 3219847))) (node (node (lf 1384489) (lf 113254932742160) (lf 1384489) (lf 1384489)) (node (lf 1053962173196812426) (lf 1080981565829988424) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15503777959) (lf 9002749773083725561864) (lf 15503777959) (lf 15503777959)) (node (lf 3293511) (lf 1098976173398786098) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 9002956965054864048184) (lf 1138823)) (node (lf 12416524425) (lf 1008923970718318608) (lf 12416524425) (lf 12416524425)) (node (lf 7315431437) (lf 9298239993616737894484) (lf 7315431437) (lf 7315431437)) (node (lf 16846250155) (lf 7674692286165279014920) (lf 16846250155) (lf 16846250155))) (node (node (lf 1946296333) (lf 117658683621392) (lf 1946296333) (lf 1946296333)) (node (lf 925713) (lf 9298140883638609985564) (lf 925713) (lf 925713)) (node (lf 8929206034056095482002) (lf 134155384815628) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 990893079265738764) (lf 8121147447) (lf 8121147447))) (node (node (lf 1319049) (lf 1116992774085738550) (lf 1319049) (lf 1319049)) (node (lf 8120639529) (lf 7895990184446622285868) (lf 8120639529) (lf 8120639529)) (node (lf 120410684874907) (lf 1004406082942500914) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606779068) (lf 8117450179329202356244) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 2214830097) (lf 963862685005709328) (lf 2214830097) (lf 2214830097)) (node (lf 680003) (lf 7896134300734210031662) (lf 680003) (lf 680003)) (node (lf 17248821409) (lf 1098993765584724050) (lf 17248821409) (lf 17248821409)) (node (lf 3178789) (lf 7231952430489609371686) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630618117) (lf 3260771) (lf 990895279363031100) (lf 4630618117)) (node (lf 8633913990596238000266) (lf 756690504137375772) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092566125297862) (lf 1004406080123928584) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194287) (lf 8117513223126915891208) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140957193) (lf 878304192388087836) (lf 1140957193) (lf 1140957193)) (node (lf 3825623061) (lf 6862972514117985091624) (lf 3825623061) (lf 3825623061)) (node (lf 14295916693) (lf 105013293449236) (lf 14295916693) (lf 14295916693)) (node (lf 1693423836756623416) (lf 990900775847247884) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 14698111115) (lf 963883583041880142) (lf 14698111115) (lf 14698111115)) (node (lf 138001394393267) (lf 927836086473392172) (lf 138001394393267) (lf 138001394393267)) (node (lf 6241869853) (lf 105015709368376) (lf 6241869853) (lf 6241869853)) (node (lf 2056431) (lf 7674593222366639472676) (lf 2056431) (lf 2056431))) (node (node (lf 1466531) (lf 1116987273641295888) (lf 1466531) (lf 1466531)) (node (lf 43435608825863) (lf 9150593962542034059310) (lf 43435608825863) (lf 43435608825863)) (node (lf 1925315) (lf 990866690986311688) (lf 1925315) (lf 1925315)) (node (lf 3375413) (lf 9002839863767970807850) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 945863681135755332) (lf 10134560903)) (node (lf 59927477723173) (lf 8855211860285916020764) (lf 59927477723173) (lf 59927477723173)) (node (lf 7583965257) (lf 90166329114636) (lf 7583965257) (lf 7583965257)) (node (lf 16577896691) (lf 81371108376588) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161240211) (lf 1008898686447255592) (lf 14161240211) (lf 14161240211)) (node (lf 7852236821) (lf 9150422822457658785832) (lf 7852236821) (lf 7852236821)) (node (lf 12618104422856248672326) (lf 990896932388569124) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389615675) (lf 134148204101644) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719763613) (lf 1008926169741606947) (lf 121508719763613) (lf 121508719763613)) (node (lf 4094124061) (lf 9298140892434703007788) (lf 4094124061) (lf 4094124061)) (node (lf 139103053766813) (lf 1004417079266902084) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657969249) (lf 7674674287159932289060) (lf 8657969249) (lf 8657969249))) (node (node (lf 96218610196615) (lf 981884780365135888) (lf 96218610196615) (lf 96218610196615)) (node (lf 1477224663142154308) (lf 1080966172667084858) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16443547813) (lf 9002677715489687502856) (lf 16443547813) (lf 16443547813)) (node (lf 3408193) (lf 7305793456577180106802) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205152083120300036) (lf 107212852920336) (lf 9003002010946742485066) (lf 9740205152083120300036)) (node (lf 855780147877691534) (lf 8855274910680699322396) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1728595) (lf 122608700391436) (lf 1728595) (lf 1728595)) (node (lf 136905641320661) (lf 936839987327189004) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1237127) (lf 1116999921515298860) (lf 1237127) (lf 1237127)) (node (lf 135802102669479) (lf 9150548923247225389096) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711950549) (lf 882796792805621798) (lf 16711950549) (lf 16711950549)) (node (lf 68727329235005) (lf 8117369114535909539860) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1319067) (lf 837755296490422288) (lf 1319067) (lf 1319067)) (node (lf 138551150198956) (lf 7600896323561772761134) (lf 138551150198956) (lf 138551150198956)) (node (lf 1827031) (lf 1098987173548294214) (lf 1827031) (lf 1827031)) (node (lf 3211529) (lf 7674737337554715590692) (lf 3211529) (lf 3211529))) (node (node (lf 3825541159) (lf 123151745351696) (lf 3825541159) (lf 3825541159)) (node (lf 7315529803) (lf 1117015860944044104) (lf 7315529803) (lf 7315529803)) (node (lf 16712081637) (lf 9002758780282980319240) (lf 16712081637) (lf 16712081637)) (node (lf 3457353) (lf 8117414170323392626744) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 7305793462074738245692) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 1008926169741606928) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100949364644900102929465414) (lf 9298140915524447191126) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389501035) (lf 7748515291257270468616) (lf 8389501035) (lf 8389501035))) (node (node (lf 1171471) (lf 123156241842192) (lf 1171471) (lf 1171471)) (node (lf 3691405331) (lf 6715389554328785485864) (lf 3691405331) (lf 3691405331)) (node (lf 51132995624981) (lf 1004396185324437524) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130743) (lf 891816085010481164) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 954870335869190202) (lf 1269787) (lf 1269787)) (node (lf 16711622839) (lf 9297942734051098345516) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675162) (lf 1004423675128807474) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056887) (lf 9002902902068126203924) (lf 1056887) (lf 1056887))) (node (node (lf 6509830161) (lf 1116985074618007568) (lf 6509830161) (lf 6509830161)) (node (lf 1728707) (lf 7896161322331974303790) (lf 1728707) (lf 1728707)) (node (lf 876647) (lf 122610311331932) (lf 876647) (lf 876647)) (node (lf 3326245) (lf 9002839861568947552294) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 7748524331441874059332) (lf 10000343173)) (node (lf 4094009387) (lf 8855193845887406506012) (lf 4094009387) (lf 4094009387)) (node (lf 8781650092016033906830) (lf 1004417075240370184) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 9003001974662858768392) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 1008913529384468508) (lf 1204243) (lf 1204243)) (node (lf 7852236851) (lf 7895990182247599030312) (lf 7852236851) (lf 7852236851)) (node (lf 14832804037) (lf 1004400584444756004) (lf 14832804037) (lf 14832804037)) (node (lf 2040055) (lf 945866977925742604) (lf 2040055) (lf 2040055))) (node (node (lf 33537050976269) (lf 1117005970372755534) (lf 33537050976269) (lf 33537050976269)) (node (lf 102816351084699) (lf 1135001672419442732) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555767837) (lf 1099000916973879352) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023647) (lf 6789203550022498926628) (lf 2023647) (lf 2023647))) (node (node (lf 125905692598437) (lf 95662343831568) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821732469624815622) (lf 9298276001523035996206) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8929278100447367282850) (lf 6124985639985762959368) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359031) (lf 882798992701292586) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355835527) (lf 3441021) (lf 1098986069003436100) (lf 13355835527)) (node (lf 103365704237220) (lf 783712101901647900) (lf 103365704237220) (lf 103365704237220)) (node (lf 7583965201) (lf 93464864047116) (lf 7583965201) (lf 7583965201)) (node (lf 16577880275) (lf 828752495148040204) (lf 16577880275) (lf 16577880275))) (node (node (lf 5704491029) (lf 1116999921246863400) (lf 5704491029) (lf 5704491029)) (node (lf 11363716799950966112276) (lf 1080956277062434856) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 16577650899) (lf 90167202013220) (lf 16577650899) (lf 16577650899)) (node (lf 16980599003) (lf 7231862348601457147924) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117414157133615939732) (lf 1135026965952036954) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723570860061) (lf 9150666019036560490540) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053717661) (lf 1004423676336767044) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249050865) (lf 7231970443788607258660) (lf 17249050865) (lf 17249050865))) (node (node (lf 127004935774343) (lf 1135007169977434128) (lf 127004935774343) (lf 127004935774343)) (node (lf 6107553867) (lf 9298140900131284402234) (lf 6107553867) (lf 6107553867)) (node (lf 1958119) (lf 6789140484234552836104) (lf 1958119) (lf 1958119)) (node (lf 3547567) (lf 8117450195821876772914) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1138699) (lf 94568939094032) (lf 9003002014245277368400) (lf 1138699)) (node (lf 8781505959233624260750) (lf 1080949679992668188) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020456222141603906) (lf 111057050353676) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905641205973) (lf 882798990016725004) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14429642899) (lf 107214061240366) (lf 14429642899) (lf 14429642899)) (node (lf 7010591510958326464662) (lf 9298140890235679752232) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354475983060) (lf 1098983323579875366) (lf 136354475983060) (lf 136354475983060)) (node (lf 114852675792889672121417788) (lf 7231952420594004721684) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1826977) (lf 963856087935844368) (lf 1826977) (lf 1826977)) (node (lf 138551150084252) (lf 8855274920576303972398) (lf 138551150084252) (lf 138551150084252)) (node (lf 12987084341976450695248) (lf 990902975072010314) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3260685) (lf 8117477209723059650596) (lf 3260685) (lf 3260685))) (node (node (lf 2751766537) (lf 963883575726948368) (lf 2751766537) (lf 2751766537)) (node (lf 5033730061) (lf 1135043453861691464) (lf 5033730061) (lf 5033730061)) (node (lf 136355549855972) (lf 6789203534629336137736) (lf 136355549855972) (lf 136355549855972)) (node (lf 3408207) (lf 7453367412465659838520) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 7674737350748855124028) (lf 7158066364012550996100)) (node (lf 129204361732267) (lf 1117015860944044048) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912858300615) (lf 74773166129160) (lf 114912858300615) (lf 114912858300615)) (node (lf 110016824881924623630630956) (lf 891787500258377736) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11745222795) (lf 136350381572112) (lf 11745222795) (lf 11745222795)) (node (lf 133603213598867) (lf 7822194198753371848744) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327672045637) (lf 882810540257738772) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781943) (lf 103361341259788) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107389979) (lf 117660831105096) (lf 6107389979) (lf 6107389979)) (node (lf 33539064487979) (lf 7896026213243641315372) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555817045) (lf 1004406083345154104) (lf 53332555817045) (lf 53332555817045)) (node (lf 974959) (lf 936830093601931284) (lf 974959) (lf 974959))) (node (node (lf 1843361) (lf 837764092583575568) (lf 1843361) (lf 1843361)) (node (lf 97926681115941660810297348) (lf 9298113871936450363438) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 134148204101727) (lf 1990885) (lf 1990885)) (node (lf 3309863) (lf 8117459196424061763622) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 8117477227315245695044) (lf 13221666949)) (node (lf 59926403964941) (lf 6715389547731715719196) (lf 59926403964941) (lf 59926403964941)) (node (lf 7583965263) (lf 74774039224328) (lf 7583965263) (lf 7583965263)) (node (lf 8657969261) (lf 828743699054886924) (lf 8657969261) (lf 8657969261))) (node (node (lf 5570453523) (lf 878297596123529256) (lf 5570453523) (lf 5570453523)) (node (lf 4094107685) (lf 9297942731852075089960) (lf 4094107685) (lf 4094107685)) (node (lf 14295802005) (lf 882810541331480612) (lf 14295802005) (lf 14295802005)) (node (lf 16712114361) (lf 945870276460675084) (lf 16712114361) (lf 16712114361))) (node (node (lf 85835946946058649289785356) (lf 1008922877850550356) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 7010609527555859234970) (lf 9150512896649229615148) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8389369941) (lf 105015977803836) (lf 8389369941) (lf 8389369941)) (node (lf 9445859000902036996286) (lf 7674647265562168016932) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1026915284114751620) (lf 981880382318559248) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 963883583311200390) (lf 1116992771199664182) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315693605) (lf 6936642379230459625480) (lf 7315693605) (lf 7315693605)) (node (lf 3522871) (lf 1098971775352274986) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 990900776921169990) (lf 7305658333200028598407)) (node (lf 103365704237220) (lf 8855220867485170778140) (lf 103365704237220) (lf 103365704237220)) (node (lf 62128917192721) (lf 105015708942348) (lf 62128917192721) (lf 62128917192721)) (node (lf 16309182643) (lf 909817289648668684) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537312389) (lf 819749701120606252) (lf 10537312389) (lf 10537312389)) (node (lf 11437233557518980268054) (lf 9150512894450206359592) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 135804116066455) (lf 1099000915631702052) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250203) (lf 738671709997269012) (lf 16846250203) (lf 16846250203))) (node (node (lf 270359) (lf 1135030264486920288) (lf 270359) (lf 270359)) (node (lf 4094009373) (lf 7600878309163263246382) (lf 4094009373) (lf 4094009373)) (node (lf 1135030266232520860) (lf 1098986074036666436) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1157563659344281824) (lf 9002857874867945439268) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 8486322024707362447522) (lf 1008908577555300368) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 129207314768011) (lf 1008922871206674504) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911047) (lf 7674584199774221926408) (lf 16040911047) (lf 16040911047)) (node (lf 3293509) (lf 8117477217419641045042) (lf 3293509) (lf 3293509)))) (node (node (node (lf 5033517067) (lf 107214597963792) (lf 5033517067) (lf 5033517067)) (node (lf 925743) (lf 8265096193911231774748) (lf 925743) (lf 925743)) (node (lf 120410953392339) (lf 120959097602060) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135043461982863572) (lf 828760191729549324) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12416376981) (lf 1008913530592428078) (lf 12416376981) (lf 12416376981)) (node (lf 9076653868811560468630) (lf 9150666016837537234984) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357895706) (lf 882810541734133802) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067049149) (lf 828743702544842772) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1826971) (lf 1134992876326060048) (lf 1826971) (lf 1826971)) (node (lf 499769) (lf 954858784151896110) (lf 499769) (lf 499769)) (node (lf 12987084341976450596896) (lf 122609103372362) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3326229) (lf 9002947946860493013028) (lf 3326229) (lf 3326229))) (node (node (lf 101716168335525) (lf 1117005965339246608) (lf 101716168335525) (lf 101716168335525)) (node (lf 6241787973) (lf 8265105231896812109908) (lf 6241787973) (lf 6241787973)) (node (lf 136355549855912) (lf 6936804508817045258248) (lf 136355549855912) (lf 136355549855912)) (node (lf 3162451) (lf 882806689282687032) (lf 3162451) (lf 3162451)))))))
set_option maxRecDepth 524288 in
private def p33077 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf121e0c39307810ef61c983bc877f0e4c1df43e5872a0f921f3c39507cd12361cb848c8a3715b428d45178ada145a28ac56d0a2914662b68518a0130e5480445918ad616428cfc393233d466e18b919aa2c30e5c8b05149835a45228d7c5cf223544de0d49136a1db06bc87650dd86f64372862c1ab2189132601f84c8a35b171c33e51ab9e9212947aa51a9828a062a8d3c5a70cf9204e41488128f77211c3dd51a584360cfa8d1c12502a5468609b8db0a33f01742f383c4a33b028c04f801e873f0e241cf519b86f61a5c07882faa333158c3a9857a89170e5c245519783521774888800503c546560c8834f02320502826c49d2099464e3a58567231e11c440b881910be215440f880d0af6057c268517b8e9614dc8bd9191832620ac0a087898fae1e228c7c11f0da211c427e518d8db20d022bfc5630afd0e9e01d83a6a31715bc2b584f6a31317742fe51878c5618a42db518586f603c417b5183832614dc8c0c5630e9615ec8bfc6a722fb208c422c847108945ee2b181930a6e15ea8bcc5dd0bf145de1fa840f1d7944be2e8912ea0f73ca482a849b20f545d6392872d0e11122e32f848aa2e7048c0a951718eae1c2a8b7ccb31b22126c6b1448b81a2122a8b6c75721e2457c2db516b872a18442db434386f20d0a8b4c16f02f204523d4c7cb0f51459e8ad9165833605e40ab5163818e12328b0c56d0ade121a8afc5e50bc21cfa8aec21b0681456e0cd8114a2b30e5c063848aa2af1b641a150f18eae43c28aac39709151dc640e8770a2a703c417e51518726176c1e0514f835617740ef434586f20d128a6c3790db20d128a5c12502b145263088089045d451e2aa846c9ceb1d0c33386f484eb0df413a41bf8352173c0df4237846e39d411d8e9e846f092411b8e7a9f63091c7d8514584e2450e31b86330b6d08660d28079043145068a091431d4e0fd47655143a282450c1f98ea8a2870fe48a0cebb1d72102c750513f880e100c1f8903ea27b2e2413e89f2a27702c40598da6a2730fec1fb905280ff069403f82188fbf20743ef51378ba201040de51358b9e19f2899c707226312e433f477f8f961dfa897c041037544b67178e3709323862895c40b081a36c2894c5a50b4e1b92853c5e7214d449e06b8140a24b1d1c1c251238b963daa890c6411ec9447e88587550e7d1ae635c86c50e7d447603f8216a23706a401e81bca23344642e185bf20ad44667b585bb1ed9445e88b90490b8241e288bc5bb0b7a412a88ac0d1091d1f6e3b787daa22700a40118ea2a223172c0dd429d803e42ac14e82faa21f049c09183e2a21b20843c1c8550f05442e36a86d30b6d4426304863a837706a40dd41e183560782853c1ab214d44068339049220240f2833d06707ee0fd47615067a0ce103c75a51078c1a0f941f080190db616da882c5c70d7e17e2881c6d70a9e1c3a880c3fd07ea3a8a219c571014e10ca240c6db0902145a87fc54f06d61c4287ece151c56103c6d650fba1f641242068ec2a1f7102c2088ea2a1f33e8c2078e6ea0eb3b0483a840f208d43de3e988279052209a87ac6d1023e0c9a879c3790dc243c6314873ea1df15b41bc86e30e7d0e9601f83a4a1db197c06882a482bb193c2db86950d01056e0ad816f02b90ede2ea804b076d43ae0d9806b0f231e443b7c8510edd43a63178648a1cf012403650e58db21cfa871c7570e1143862d0859b0781437e198818a906b20fc41a50dd8d4203f417d50db8c7a119a86cc01b000e0e9241bc65d0dc60a9a3bec8370ef9435e35986bb0e7d43563168648a1a705cc0b882750e6a0bf2868c62f04e9433e36b8516a19b172c0dc50cba19609141218db0a19736941258de4a19317dc863c6b70d861cfa850c395214143162ee820505da01640f150a18c2202241f240c1818603040c544338c7210ca139c37d04e51c4e2b88639086d1c4638887230e25200e0d790a08fcf15c421947e3903a1f9a3b1c7630fc513261c884c88f47213c3d147e581e6062a3b4c76910051d9e3b387e4a1870e4425f83a2a1830e442e883a48f3721443cd50bf8b8e17247b644c98b9a132285ec3910b920e92264c4c9074d09be1be826ea1771e6c42887a4a1730e441d350b78b96172472d4799909e1e6285ac391074942ce0d481bea163031c25780e4a15f20943bcc83b0ef142b607b80fb003d42ae07c80f5003d03be07780ed003d42a636b81270a2d429e02e81e28d0b0314152467f8d0a167c33f4ac9861a0c0c1858ac8a14b091412182351cf5428e7c4824b1ccd3ec612582391f614286062865505494026091812707cd3fde8509009081e3fda850c3fd07ee3ffa84fc17302f6056284cd013059a3d4274ece9d1d3e10348174e9d881e102c74e41b3834206ca849c1ab0b4e0a6c0f2508ba132424c8458f5f055a3f3284cd09905860aac15f8f44a13b1cac39181250685422e15882c71e712406845890104fa2272849d0992125426e062801f0b660a9a84cd099056e0b3479b50999eaa0acc7e4509784fe425614789b4a1273d1c7e082bb1fe54236846908f21232fb422a89f0a11f1134228843b13f542362278453087e2f6a845c27f051e21ea844c05500b2062a843c27f210b0a3c4e2508383fe0982840d0812106008c0138e3aa10742046da802d1b454206012802b0062369283fc1990709) (ReplayFast.packedGroup 6 0xd1294fc4f121714a763918648a53718e40538434a4c703ac9315299a4e6422a94bc7c30f9d48be1b4922ea3b71b448ed5295a526287c2288beea52710f422a844d13cd4a460929156a51f0c0c4ea528da2ae4a2e32a8680a513046c29591268bff17fc2cd8600a50f03ac348816d0f7a0b8a942c0a303b209d2941c0dd01c6007a93ed27d02560a82932c63924c94a068d28466a4fb43b493e82a2a4ff183c117527d8cba145a93dc41b24f31fec412527785ee1a6c1535275852a43d2937c0eb24dd49ce06282a0a4e346c48a9d1530de949be2b38691052a0b8c3df8860a4db026c04c8b92a4d7123c265515d8e8a4572934d19d04e9499e1cb83950a2949960538274a4c71a4417151fb886645248d247f9a3f61fe2930c7250e4e49623e3c7870f8d497e10e8272a4bb1f043b5832701ce0a4c17d525b839a09c4137873524ad49660e6827524af060417e52558436469605391a4a40f0674903522386f2488a929c037009e007a928c03b0745493e02d84dd0bc60f0a926c1310685492e2ce85ad0d0148de1109236a493203c411524790322082922c14324871e1c3e951d18eb24742920c19b02a548fe3ab90e8a47b1cbc42d523ba3c6202c40f857ea47303cc27052378532007a91ac2612467172c2fe432982320ca2918c1210246007a194c35706511fde40c87f6a45f04948a6522d8eb21b64387522b840646ba914c6990e7d489e0708152a44b0f5c313841aa4471b741a192218cb21cfa90fc03d216548768048436a4170494905521b8c1e08c290cc6e10689485e36b85470e1d485610d885b02f64532909c119069e050a908c03d0229483e29e87450af9483610d87230e4e0d140bd885aa417086c42d92098e5e0d12194c6cf0651481e3ae8590a40b173485c520383321d4c2bf47e58ade1f92900c83f0f9d47fe3f78824a3fb037c06d801ea3f7203c26951f9812e05948e351f7904e15da8fac26f04ea18cc11751f38f2e1f828f8c181022947be2788680a3db1b441eb84fea3d742ac17e51e9813a10728f3c19f0b214796371851aa3c70eac34880eb09a5478607882faa3bf167c15251dd8406096a14fc6dd02520a7c1a3485b843609ca3c0c8170f011e263c4885aa3b7047c27f51d985320bda8ebc23104b5475602881e0a2bb45742be51d38bba07828e8c19d0aaa16428e7c6230835473624e9044a397179c1e151c9833603840aa51c78652084c13951c58a7215da8e1c7d3104e15fa8e0c039037946fe87b857ca37b171c2fe51bb828644342be51b98c460eac20e51b78072447227ec11b0d9a11c427e51b58c5e09ca8d2c63904e5464e2ed85fca31f17241d0516d8ed21f728aec6f722a720fc4105145904e46623c6c7a90f1944e601e911d8b9606f2027c04d009e062a883c0030f1543ee3a2853d236143c63178270a1a7034432f82a68f43209c3d0509b800a00440725075907e1be2434c6f50b761bda433c1ab22d90a761bd829c90cb1a348c9486386f6454a42fc37d228915ee3a5857a90ab43ec83a4853835e426a428c3792349213e2b2918e908f0ff489c483b8daa43c2414c37d22b92076303911c8ffb05d486947d7872a441a10ac1a50429085e0d282168afb158c2be41cb8346072a0e4c1a30391071e0d181c688f70e3c23d43b587160ed21dcc38b077111de1c7847688f30e3c23c44ff8aca13fa20dc56908351f563eb87d48f931f5c3e447bf8fae1efa0b6c82902d91e1e41487868f9720a43fe477b90521dea3cbc7cb0f2d1dce3e58772800720740014805903a20123fdc83b0ff51fbe41d87ee8f67211c3d9480f908e203a3f6c8470fd920fe42a88529033215440c480990aa20223e1c8550f851ec642a87b0905f217c417476b90be1daa40bc85f102d202e42f880a8feb217c3fa47c190be1f023dbc85f0f6d1eb641f87ac8f5721443d5482d909e20b23b0c84f0ec11ffe42787fe8e432194390486190d21c8242ec8610e4120ce43387209063218c390482f90ba1c822ccc82f0b3120b641685988f1b20cc2cc478b906216620b6c78d02d91dae3c5816c80071dac00147658eca000a3b0c761000546ce01f84c5217113f62b284fc899f159c26744d18ace1342269c56709a510662b48418882f15a420b441d8ad2107223ec38f08f946c62b1857a8aef158c2bb45798ac615e28ccc1992331465e1019196a31b0de48c643a787220e9a867c56d219d45ae0d6916aa2af0de48ab5163872e458a891c5c9224501fe303807ea21f0e5488751158cbe445241bc1af106d43360d490cc876f0e2c1db43a587220e92240c56d090143461be90d0a153153c85450bf8b9642fa861c03f218509c61be827084ef0df413b41bd835206f20dcc1a9037110de2b88436845306b4114422d835a08b2115c1ad0455144e2b6851287470e441d143a187220e821f4c39507d10f8e1ca83e287c30e541f04685835e1a12218c571086110be2b8842e886b15c421a42f986f60be217ec37b05f90bfe1bd82fe890f0e5c243434786f20d1a1a0c37906810cfe1bc833e83c706ac0f141df8356077a0f2c1ab03c908be0d6822e854306bc15042a5835e0a92247c397091d12261cb848883bb06ac0ee43c387260f0a270c56f09c10bde1bd82f685f70dec17d42a9835e0aa2151c1af05450a9e0d782a6846306b411843c58726)) (q (ReplayFast.packedGroup 6 0x201630885ad0b4a19341c782a7054a0c741bc88371b6a37946e980bb0592069403c93311bae1e9c17388050006374423d804b099a0f0c6ed48378c22183430485a505a2170c1638c211b9a36e46de825126621e8c3c781b303ce4d22300c5c90076010401f80210012001c6e78de7188a31049a38e251c7209442df82cb1c2637d43c781b305720b140f38dfd1c12180441b85a50c1218349a4483783ce310462283e507ce18b441b86b9231207a46f74df5807600fc6e780bb0082379c8c784911c720b2c70993471c4a002400387a30ffe0ae46fe8df507ce13e423e864b268937d62d68611054e37d418e9330a6931ae42fe534780760ff471c46018bf618042d385d7054e0cbc35c5345854e0c7419593311be9370e1e18dc2a6870cac11753418dae144a99fc5a503c14cf630883e6a6770dac1305339809201a299bc111020a062a99ac559024e1582999c5590ac2049c28d53318c0a08fc10c532f85ce078a996c6d90e154cae17382a4a65316042ac52a98d424aa2993c59d0b36107c1e09325801e0f92991c02d004e36aa3cec1c905221eb43ce531f98b20ab498f532183d206ca988c37902a24c4298fc10b18bd4c762809162a6370b7462f53198e9a0e1498bd2f30d55311e6268c3918b20ae462353158d8244ca989c2dd1a5d4c463838370a61f0fd464253038d821a02979c7d510994bbe02f801e987330e46268c711916314c97782c9188d4bbe96c820b18bd34563cc81c8987330e462982d1188d338632485fe99b706cc65fd30f0f2931c61bc837b19c1314e1bc837b24e530e61bc837b19c2322a612c2510365308e3299154846b314c1bd837d25de453c1018207046a30e43038cbf184a00d40148c22984b0dec1be85dd03ca0044002914f0406309466d8c7126220544626840d199d30961bd837d0bba0794022914f03ce081c97485c5055a4c0c68a8c2507924bcc62c53118982039265fc607187208d41bd837d229e080c65f8d5f10060ab468853078b5a08c26b3c6bd0bed30e61bd837d229e08141038c3919d91f6e87387db073d30e611a837b06fa453c1018c39058e32fa65ec0af00d130e61bd837d0bba0794022914f03ce081c10192e9197a30e424f82c7199d30e62e08c391ace348416380af1899359e1e48d67081635aa61ccc39081630f265ec37b06fa17740f28011008a00148a781e7040a081c10192e9197a4c1a987c77100d134860148d20a60f17041638cc51846313401483c9015e34861cf87db00d532f6331837906f612440728151253131c61bf8cbc8f1b0f24638423586f60df48a781e7040a081c10192e9197234846148d270b8a00d41e4823503661e543b89306846b08cc11a92e519f5181e1bd837d229e08141038cec80ff181c3c6807e98e302bc63853079a4e317c0249306a423484485952e586f20dec1be822b25ca08a2986c27d15294c2e2c08468a61314042435307815e01aa982c775012912d632980c7096a4552981c37906f60df46b7c2a30542169c00881e49a2b0de41bd8d1519c235ba980c58108d94bee02492faa5ff0de41be92fd8c22022411852fb8ee201b2977c5c925dd4be62d283e4a5ef204c26952ef98a64bbc85a52f58176193423d52f3815e090c87547918f2206ca978c569013a05b2977c37b06fa0014976c5dd03c92f6e949908f17b611044f752eb8e6605f425584b70a2d4ba61bd837d25cf179c02e81e4a5cb169400781e4a5bb00fc26283a2a5b7107c85051b380a60f0a67bc5cd074133d6003823099e3130c1d04ce981a2197c1544ce58b924b5a65ac8350c3d324e02085d12171314e6298c93196a33941068ce919db060c0ba811499d3324c65a820b19c9338632a82a298a733d496d8cf706f60de49398ce119d24b6c6788379192632d467287330e560dc41b68709036e314c20791b319d933c667a837b06f249cc67092db25ba0544629841119e14b7667b8ce9856e33a296dccf5099233b42078c5299274b7467082b919260ab496d52d38b92060c0ba92d2a5c7171c34052e189aa4b7e2ed83c2874f173425e83a6a5bb0de41bd82a324e6195464982d119ed4b661bc837b05460a842cf800903794b5e01d90b4a5a742e4928803f022933969698ce106f64b6465a82ad0576339496b8cf6a5b34b4c67092d919ee0af41588c9325b7042c67252d9a5a633841bd91af19260abc67292d78d820c6a96ac5cf03794b4e1bc837b05460a84939859f0caa002464981bd19ee0b4465a52d180a20772967c35d22494b36367882ea5970d440758691052a0c0c171912525931edc3e651f3a3e606ca963c5a707821212962c1ad035609c2242c48509c1488632e9220a5871a3c14a830505c11bde36786f69df33be480682d11e9d4b062c08464a4bf007c8ce925ea57f023c0c78142a57b1a3435351538a461b343a28193241e0d8c8a948118136204440587fb103e107438c92b0a57704c43718516a4e31d1493852b982321b3c19352b786ce453295ac69f05fd4ace3a992b1832e116c2bf47c58f761f12957c7c310b94ab612582451cad4aae74882431ea52d3e9558b4f0a4a294a955c5230a7a292a954c0fd09c14a9e34686aaa0db04840a940cfa282211c81f840f20d9032e06780cb03152a3e29c853b0a422a3a952c1592296048c11752a386f204940c552a1824a) (q (ReplayFast.packedGroup 6 0x15fa594c7270dd21cbc39a8f470b8e1c2c30c93d70be609fc5ad8b1706122ca459bc1cd03891bc621090a08dd3171c180872f0e4e1c2c2e58f5704924f7459b8b590dd21bc43768f87217e083c2f98de716ae2ccc1e68f7f0d62160442591f716a12cde39787270e16172c7ab8249166e1bb49ecc28f13613d8e34786ae96832d047b483f91ec52d061fa840b1eed2cde31f864127ba09241808621217e083c2f98de727b22d6c59b827f07922c5c358863910962d043e583f5082d4f663208f7f04921bc47c3827f051e4f644cd53dd84924ed4124861927ad3d5e2e58f56a7b7014c8a853d98c724c2a9ebc28d15553d5e2e48f56a7ab112459e53cb851e0a344c04f5da2fa15fa377c1250685154e7ae85c70aa6172c9e545538b964ecc7ae93d10b96083c6f285c91ed63e2439787270e16154c5ac8b330dde0f341e48f851efa3dcc2c0842508c5154e7ae872f0e4e1c2c9e885cb1f1217247b585f3041e379413f828f133618e44d889af13421bbc1b08665079a3e144b489a51efa154c23553d38b964eca9e8c6c90bfd3d762e58f5ca79f26b413e8b12a79b199c1868ff2a7970dfc7a953c984d618ea596c35d06962cb274cce9907ea3a529e3d3c51ec60ff472d53c5881e0fd472f4f579eae103c72c5027a04e40729e1c34b16554f0682b907107ee3b3a9dfc0c90549409e74f83f7204d4ef620084091cb54d869b0806aa7773de41fb8e64a77310042048e94a76f014c1e053b586ba2d629d9d3b30492091c73253b39cb2092c7ae53b1807a44429d7c6ed16b14ea6042822ca707048406941ed804e07b292fd2c524bd4a1e2b39286a53b1cbc94e429d8b660a7298fcc39263d4dd628f937480df07dc03746018e861802408c447102148960669382828714940a14c25805a30921d9c3790765482e04e9224a3db0d9490551b9823e47b2295c445237113f629584fc8af7158c2bd423f847e4ea29d0c20727413f7607c8fdc838b03c40e25323806a4c8a242c69909094ae61ab92b8a41f064c907481d834a207283fc75320fd4e4e01c9392a15315b485453ad86de0ddc0928346a757002c0069186a75301e43028216a74f47d411453a5807a054407253a3818203929d0c5c70d7a46229cfc5d70bb21cfa23fc54d08fd4e7634782e2a737172c108539986ca086c62053978a92481a9cac57d24f2107223fc47f27214e4e1069110a723049c28b538f858a0b246f3538d8b5216842fb538b82f205c40aa52c7802203dc96353898c120fa29c3c5df07814e1602b818aa36f1134228844f14393f760e982fc9e2f3c5c15c82d11fc13c5e79082bb1dd93bae77582bb05723c5a775ceeb05a23f7266dc20d236d07b60f68cdaa70705fc0be9381a4420a9a16bc29505ad4dfe30880890a9e0f9a9becf1d1ef60b4483b537b8c6216da9bcc0870a120f9a9bbc7270e5e1c228e3c11702f6471a0a1c11b02854dd642792470af1050e0c98142a42706449095373850e0a3c4d553718e964a9a65bc2d1057a32da9b7c6550cf94db612a8272a6d7080403a52b784364ada981c5cf26054da63f18794a6cf00948735365818a03929b1c67506ed4d863cc876ca6bf12ec2ad51df818a477c90f4ddd896237729aec669181d4d6e00b80e4a6b305442ad534582a215ac2b684c72689378e2598de2a33f12dc2ad4cf399e6467c6b453578caa4d5606282a6a6a708248e05351a2fa1aba9a7c6c123154d362b785711b7d4d2625c9348a69712dc1d053498ad615b42ac53478ada15c4044861107d14d16383855ca687195415352af897a4aba860c04121814abe2b6857107c60f84003859d217149d642286aea39715bc2b68dc4a2c30cac1b6511585fa0a8a0dfc03d037d43961b5870e9c4b1b4495792748f2306643a986cd0a460d7496792010de901be01180af04861e440374e13877e0ef4002859b216937d613281c89bc715bc2b68dd29bbb194c8b04dd3818e12226e2c397222936fe02983be98831b8c09883448eff01748e546018ac614d4332857b09f745f435543b38eae43920e2c31305f901fe01d8041007e0084003918f09221804326807f038a36d405d84b71bc604e427d8ddd07ce13e41d9847c89f7010401d803f1b6a12dc6f1813901761934248802118820ece403877f01b1071630082d103890b9e02581c8838b180401d8041007e20dc300803b007e07141638dbc838b001c01f803b00fe0ecc6df86010b8619348c784910042002400282e703661e3c3ff847d09f20f9c6e284fb03890b9e0f382e7265e374a173c5a7054a0b9c6e9c1e91b6d370e2fd85fd0c5a1ae26dfc03f007602ec8c78dcd007600fc25b84111b9536e695d8517024e0dc2402c46107c90ece119824d047a36fc9a18db880ff18048c7803b007e201403f80bb1b8a0fec0e2c4b71b9501fe8c78601100a16b4301864d092200ec020803f00420024002838f1ba636d46e281a10b8601ec1d9878f106e0b3416382a7054a36fc6de831d06560b9c6dc8db7047a08640d9807f0f4e071400143b38b4a180c1c787ff105a1d8423d84cd0766370a6e9d18f0c02201401d80411ba60b443004c41892200ec020847d09f631026e9cddd07f631026ddc7c3064d201624880050012008401f8041007617244024c41896e378a402c805106f20dc15d82bd1b6920de6dd82d11ba9) (ReplayFast.packedGroup 6 0x2cdc59243ad861a3a3210ad079058e402a000c553216e01f44d68b33088e098c0f381a10b7218847ab932303661e3c3c988350e9a00046f891212735000630280010c3d07261e48eb080fb0a1c59486392826098c03e81e70b72166c9fe844b276e18542e4820f0be6081c8fb81c9184a1e3c3cc83ad042a119c87c8f9a875b2ca431c844b08ce103c81a41c9965218e422593fd2826098c32183af075a1a240e487990f1e06cc18680351d0d1a262338e6e8c872ca431c844b08ce3ab230ac07d165218e422593fd00c2079c2dc8621041e17cc10391f70e92190c41c87ed07a618543cc878f03660c340168e908c2b2ca431c844b27fa504c131821508ce3e8a20bcd150f1d08561d783ad039101f60d8807d048a429412193d72796432c13586390b923aa49f783cd07923b0c758846b0b1a437a03ecb290c72098c0f3859d0b724ff422585c9264606cc3c787a3082e119c30a910121420f9403b809f042e37c413740018f4615a440e8217042a000403e86cf08361fec39086890d1620b220bc5f323ee1d242e48b290c72112c9fe94130c42190c41e87cb08ce3b0c715904907ee0f2420b5413851e268a6f8c63904d6073c9c38df08897504c597844b134132d665a8792a82f4124a0ac3c920b542be85780b49f273e4c80182e78baa0b9a890c3010c722cf4397872706260c645928b570d1e171c890834906ba1c2c5ac541388ba11144d14fb99ff238141e490029be33ecc7dc83c91be15046147899ca7ef03349fb540f83220d848924837836220dc6e782b91bf9501e01881b2a7bf13ac4d3517b81ae45ea9e5c241224709141218e9ea16f3d2c9e593de8c7f0f04051826e8aa718fc2a985cb27ae18e49ed93ef280e42dc1e38467281142de85b91228aa7154c31f8f4b27ae4e6c13585cb1ca54f5e14393d69e6b01640f14dd183f607bc6e84e539ca63cd285bc24b216d503625b83a29e7b3dd476c82bd1e794fbe14393eea817502c7b553bba7763daaa05c24b1cb5501e72e940184963dca7a5c2871e95154e0898552a77b4ef47b584031cc94ffe098834696832d047bc8f6b07e63e124fec05d03c1154e2e5863f0aa60a1c4fe940127ad3cd679a82391cc9394e125823b1ca54fe641b8de693fb0a1c9eb86391e964fbc2e385c9040a4fe49ff90df1ede0a1421d89fca7f318e4846940727f13dbe6ef8f6f1ec950267be9407849639829aec66726b94ffe0ce858527fd4fce0bd93f304dd501602d84dd07854fde19682a6a7df0a144f847858f661e129ebc28504f2270a7a5c28505062652589c6cf24dd18fe2a985cb0c7e3d2c58993d706921cd42f98b570e9a081c0e289ad164a0654184868f24e92c4e55393d704f62c4c31c85ff0b3e171c2e48b3d16664f6c27684f327de2d2a9ebc59b27ee08442f985c916ae2ccc1868dd71e924fec1e693d71e9d4fde55385ff04f62c4c31c85c70b922cf42cf859b166613b42798b4b077a4fbe5a283ab1ec24fdc7ba53e38e86199c35553dda18a062a9e9ce61015e377a7a5c63f0aa63d2c9e785f316ae0d2418085c716660c4c592868f0c722cf44d691218e9a0654223838516b61f445a8884527a61aa27a5c63f27bd190627a84628c7f172c2a986411e9618fa7a6cf7f05623cfa7a5c59f0e6a3d2c2f982071e9a2ca4a01925b05fa0be419580f5054d3d2e2e393e30c7217fc9ed84ed02124fbc76c8f4b05923dd231fc5530b9619041a491210be64f7431f5403861a0c0c593463f8be618fc7a951218b9619049f186390b92171c2cf859b224217fc27984ed077a4fbc9fd8ddb1ec23dd49fb81fb153d4fee7a493fb1bad47d63e5884aa1bf1cf439d863922a2003c051805b23ea437c13750bba17607221dbc79f0fc60edaa00c63908cd4ffe9bb83768c83172c32053d7884a01741e05121851a2a6a320c641041e4f2a320cb290c724f2c2cd85c70b9217cc8fb93fd27fe19049eb8467224213ac1de53d78c824ff4594863908d644847bf83bd0cd2139c9eb53ffa7964ff42f991f70b8e166c8918de527f23e241e486691ee64f5c27183bca7fb0a3c4d053f9a11a11ac7be53c59bce0f247ba51219bbe44847b7c3c91edd3d362e485c71ea63d243208f4f278a18e49ff463f8c7e17247a482111bae4fe49fe86411e9e16742cd863b08420fd47a653fd83824ff434793f50d5d4fe66eb8211166a4fe41e48639039e45447a553c58b3a166c31d842127894ffe7a986411e9e3d549858f5126ee1bac9ec53fd8c7207340e7915116324fee1e48f4aa7f309fc58a53f7894a126476c91591ee14fbe1468a9d27de2a6a8ffd1ff0afd4fd6420884d0f6e1f54172815f07094fce198808523e94fc6198822ea7df0eac55053ed8e962d6a93ac38524ea1f429e9c72f0e4e4f4a9f5c7d507094fa639e873b054a0a8c19680c903154f9e0cc8b5aa7cb0eac26953e384fe0a3454a53d38cd2199c5a293d316b14f860cc91c2a7bf2a9c14589aca7bb0c348fb53d7851e269287bd19921ee41fa8e1c753238641fa9e9c5510e114ebe31c8468a3ef0a3c4d750bf861a26ba7abcec3015e38aa594c27f0dd30a3c4cd4553a7a61c9c2a986e90e5e172c5948f5706fe171c38593af1ea93d5e393872f0b8e1c2c5ac8f57154e17cc9e68b569eaf0c2c7a34b298dd22ca42e4837f1e92103c72b4b5ba6a2)))) (q (q (ReplayFast.packedGroup 6 0x229c3a5862d088a00040cc8b3b16161e24470857f1046207c42287f50d564dc434788df163e519c5904b2f960a09f44ce4789888a1e22585d28d0c5a000439a80f106260bec9458645165e403254ac197089215fa358d28d289a19a43a5862d088a0c340cc8b0b0afe208c42286b0914f4a34a26844500022a5418686690e96229ca0d8a3f0d1e1aac42588270a664662453cb3b0cd218ac314873501e20c4c0e282fb28ae3f74a15941b114e16dc9d48655212651a61b68ff2a8570ddc33f8a5306b63fca54ac445061a2a54a0d827b14792a565148a950a6e0d6ca15544d888a39d2946cb3d00022d5c5a88b452836293c5ab8b450e5e1c9c1868b3b251a2d6259dc5351675506e29b83af861a0eba892c19106c244949799452a41710ec905463b8b4e16b431d54118ad246e43689410a78718ac3148445000251349e1827d11b54f0e3158629088a0004a26918711bb09f446e4e75961a09f44d24789a83626c20a0c1410f1239d2946cb450a6643dc1a493c30e1604949465467890642a2590cb0516362c8421e920aa75329041a486290e5e4ea4a2d835b114d516e39e872f0e761cd48c38867035a06bca2d4a4186b60d2c520546586de2cb47f9546385f60be407c81e0a7530a6c1a093a9068523863168b2e91bf238446f9186a8b7516c17f546184fa28f2a14c543285150ce3a19432a8bf03cc27b5433832650caa2ec11906a6449aa2dc179068d51663388708a8af06ac0d782f8a8ab45f4356543386c614f433394332361504640c885ca6f709fc58350758bae17da59ec63d088a2ca2475c63526f523a60cc9410888b18e43178445000223a4475914328aa1cd459e8b37164a139c5a584f316ae41d42788b50a0eb26b40ca907528231d4c184857f0e2e208a59ec62f088a26b459e9410a8a71d0c33286aa967b1114a2a86390c5e2cf404d86210e6a2cdc2758b2516662d2ca09c4470ff15046a2a8445282218bc31c8b5120ea2cf44d6809b0c421cd459b84ed164a514c59954118c7218bc5a89075135a2d145ab81970e9615fc41587d51046211439787270e6a2cdc592830920fe1a3c30086ab06922d649b9c6630e1511169b984f508894ff633480d7011e39429b9c44528aa18e439a93fd23ee2cdca08868f0e92504c1868f631096204c14793df133f03ac9f24717908a1c5c33192a6888b11149b948ed86061c82222c0010c6e18cca2b86390c5e4ff42358263088a515439a828f033220e4411881f101e1f043fa945b133e13b4476499fa826073418a945905f2496c1de89a70526195414d8213075614ac82e899f200605941618322a8b7098c22281991072208c422874f28aa1cd48fb8eeb166e5042a2cc1cd062a0852a2bc28f289923be149834291db268c4ce91e3134d239e47688ef0b6d239647288e70b6d515631780010c6e17ea38bc69101d61cbc39a880f0f761c5aa29c7f916955146223809b0ff11c5e268926308de0a4c33046ad8d621c5c356544f8e0e19faa26c87910ee16daa25c2790f610006000862f0be24c32a24c9af04fa2c52584cb0904fa2682a0cd4191355511e18592cea38b1d148e25445824e0552a21c3510d9e199437a544181e2478408a943f818a50f625d93a489f71d2c334853309f550ee1ae93e0a8730d2c9f051bf8a720d748df91248f630a144db4715852a1a3c16a87150f5e058ca1c471585aa1ebc3d887c110860c9c38a86a8a5ef212c1d580eb25ed129e33580d7094d50e63db939ca86f19a43338aeaa86b268c22189a0a867208c4108845107e1aaca18c71b1ce9050e0c985791042024c3c18142a85f0da4385542d810208b2a15c27b21ee2a925fbcbf70cd22f923fbd1b90fee482a3fcc0eb0ff150a637a8789028140961eb9024a84f199c3358b9c8ff30eac34887f8a84b12a428d4b3b86ba43da597cb2f089a10ec59d50a586ba190a597cb31087a2cba27dc4fb0aed2c4620484011d552c2e588827b16152c46552843d15392c2e585843d1621394e8528e52a84709049d9542184f22702a0fc34927c1507613e8b0aa83709f458b541984fa2c42a0bc9ff087627ca9fcc62d08c94f563a5857ea797023c52142df8f6e0b7a991c017002202a216fc7c105be0994192530da61a4c8c141827b13354c8e986898104f2260a986c28b050a4c328c8c0fd05fd448628d84a90ac143e607584d0a1bf46442be5075a7aa26b279fc74b15fd3c5e78b8f7f1db60af479f4837906e4fe21dbc3b705cd3e4e3a2853523611fe63fc841c9e7b14f41b090f69dd70c247b14b29a7ae2ca2745c39b0a823a9a222c45316222cc431c8445167537c627a8b568edf01ac3b2c76f0ec934563a991bf20fd20f61d5868d09a520e63a7857e905b3bac79e481d8cd21aaa390c35b27c11a2e0b4841c8d134f5c59493ce8c87110c9f04615a82e38aa2dcc3370315154e83a87ce88973fdc7488e8707ea3a2a1d7c35b21ed07b602381ec875b17541dc407d826204a424640018aa642dc000863927ae18e403e93ce8003154c85b807d0362000412282430b36172475483ad08ce3b0a1d6c3ad21964edc75883c727dd0eb61e680b313e100062338000842b03f417e40018aa642dc03e85f316ae17242e389ad16662cf4223859d0b3618ec13181e70b721cd4000820f040e4edc10a83ad184a1e3c3cc8f930612) (ReplayFast.packedGroup 6 0x198c9d486aa93cb1d2c0cc857f10561f544f254f1833253ba4f2d1c3259e0d2c4f254efa9a6470a379c83f0de5533614794cca9db09f49f0834b16f153aea1c89e2a9d315cc51392952875539e3a991bea9ab535445054e584fa2982857d0af0af92ede13e8bb68d631d2c35854e384fe25aaa70c0d10919537e2a38708a9bb38241e49000a9b73dbc163905da09641741e48e2ca9b309f41818b68a51f0c3494754d7a89a1382a28cb6b172a2e2ca288ba4939f09f447b88f1139e23faa65cb6b17622e2c4e7c68f0612273a58fc74d12e225cc4b68b1f12ed530e3a689f513ae280458f8a14a7cf27d451089d71402110c347830927cd51d6347830924e90eb602583ac93a7532c4e953c38cce19a450549cf832e4f0a418c74d2966212c42088450f961edc90585670d1a498c41889d70d9a273a905c9eb137a27dc9058a0ca7cf1d349f353c38e96116c5ad528d8e9a533ca598191109625c44bb897312da204c9465293a52651d49e189d1298625e2a69c35d06b625faa3ad47529a6535c4b889790c8625caa6bc1911e7a49d434789d0a9a72804a6b8a20a8eb51d4a69835d29af27d44eb897f088623b2949c97d13aa287c94988eca9ab09f448154d392e60d8450054d18d1e2d8aa09c27d24da2da45c48b9328262e8aa67c74d29424bcca5948f784fa23da44dc27f1135533613e8b66a99709fc4d954c9814a42b4a63c3bb00bd4af62b392bca98b271c13f8a24970f0a3c5c354ad832252b2a61c1910d1e52b2a60c36124e952dea5b89f0a97f5274a5cd4bf13792876a5c8a1ca93b09f4a4e54b9851e52e2a4ec28f17412876a4e8a1ca97f09fc50854bd84fa2e22a5dc27d175d52e613e8baca96f09fc4db5087a96e421c13e8bb2a96f421c51154b591c225eaa59c6af1ec61a344e654b193f627bc1d58a0ea8eb52bc13e9474a95f0d6c4bc54ad86b649d2a4ec27f13810a7639a829d05f652748c354ab970a09f44f74b8784fa2e1aa2cc72f0e4e5162a3dd47b087a113448e479d80961e72a54c72f0e4e0dac387870b0aae1a0295ec68d0cce4b3442092bca1cb1cbc393855521c9529e39787270e161c3c2a88680a94b1d441c242018412080417e54a3810a524a8ffd1ff07a552863a68384a93f1a04384549d803a0a9a981c70b0caa4c0aa36d46d0d01526e2ef83c4a9330fdc78854818e5e1c9c38594810d01457630c915c9e873b7c15e8f42a91f48dca479492a6071cbc393870b0e1e12e498154978caa0a92778c2bb1de149d63a69274a1d7012401390eaa92b01644534bc58d1a1a3c5e254938c1608c2a48c007036a475aa47c017054d52362ef83bca917004c007800503a642ac02f4fc9856a3f227e0cff31dea0af47e0548980ba4e1aa43c72f0e4e19c438548158d1e205214ecfdd053929c61a5835b06ba29c2a42c25b04c20d941185483835a06a412d54818e5e1c9c2a5870e977f0c345df547f8e9a1d445f9547d87923482977c12925dd51ee499843b12454f0e87b907f0a3a1f449bb8845278551e633c9376a79b0d749e6524383220d6c4709243027d49160c8835b248a238252ac35b06962952a3bc35b069629baa3ac35b06ba298a453c73d0e5e1cec39388a6a8e718241f254718abe132aa37c655226951b625c870ea8d714f41d748df88aa10f44c547b18f62237aa34c005000e02a2a32c9930886262aa26c05707811a2e34683ab0d16134aa1ac29524c54fae042818a902b1fe44cf816127d62052453d15f03c91ec6453844500021cd4316862f0c5618a43d88857289613ac1de9435062603c4a2b82fb050a09e4a3289b9137a16dc1d58655061a5134803543589d618bca25862d050a09e4a1a874d136626e44de868f133e202c42092a7289b18bc278866913751ec6317862d088a215c13c944d0f620a144dc8359061a190aa33c10f03155196142887aa89b0a144e05435850a0c244d9542b854e0bfaa0ec19101ae05029e7ce53088923ce003822c915723d44799186915322a44559186a787198c356485784f20a144e246f98e86199c37c8857108a4f8c9d4d2a70d1e27329a8c3a909c11f163e2832282831b34298811b028146ee29d91baa55b182c1154b298c7a2ca23c2c1190cd2035c16b8785027d4aae12282431c9d3ec604483e4846f3ec411b4f2fa55a4aaa59ed2f320fd1ac69ea868d26a1111635884450bea4ea2222cb3d088a4f3a6f5c4f516a12c3e6f581f71e5d1ac622294490d6213c4453862d0d62139c39a93a9088a1cbc3939419161250ac5878313038a3f748f093c3061a424c32a93e106921c2c5964b0f888a5074587542b88b650d2a0ed3c311d22cba587c9a704fa2c3a9d4c44526194bde0cc874b08722d6a358c4450d625122946c68f133d2c8678b8837079620b258fc68f16174bdc77546b1888a1ac44538b091cea18b433484eb163e0c345854b1f914e237c35884450c5a2c2473a866909d62c7c186873523c23f740e2819f088a00043938b210b224f0c849865528ca15549d4946896431cd48f08fdd038a11142c093c3212619549bb9464963f0c041898b0b8e9a2cbc34786ab1096204c585941d04fa267c5874b0b9346267c4d348e183220d6c1c248df914e18ac00085fc914f000483a46b18d621114a2446b1888a1ac4a0c47898fa2211435646b1861a1ac4946944d0cd2)) (q (ReplayFast.packedGroup 6 0x14743a693e721ee283c95e89de898752ec42e89e3142627540cc92ca85af03c4a4a818102e205e40b3862d0f62520c3978621020a11fc1b2880b10c206d412a834727d216cc16b83d509860c343d88167101603c4a4a810510c2273e1068645176d130ea5d845509852186078948304b60844110807301de273ca6a480b81e24a3c3d8872f08fe0d941a481670c5a4a4a23fc261036a11fa261d4bb29ca21744ff926d24f6483a23fc0f101da05e4a41825d0686088415285b301dd059e23f87b1033e130c0b387c91016096a429c421108d130e3d884c3101706dc83a44c381e25254082951482cf1c9c23f88530f6243940b38901210e520c397886106ce274c385826104ba1a3c1828663036a06dc11094a7098618ec32a9303068607fc104817b0252007ca64805f297e0ea407584d310162104a68485382ce421c91b847f09d653fca5f47b982162c82261c9010f6203bca4a81b500e6041410842d782f2060404580ee82d7182421083e082cf11fc0cf87b10e7a1cec31087350986450416b90e5298a0d543678167062603c48f08fdd0f92097412d81b50402456c0a2935510a6062c050863a82cf421c3a6928f13a60a543df816b02ce1ee49ce42d78e4e130c8a0847f033e1ec439787352a2e45cc27894f30a820b5c18980f123c21f2412e825b0402510408a93570e110b5e06b90870cd20d4c08c928f13a61a3c16b82950f6a1ebc3c387b7224e057c1715173a282421c3a687b10c4253141b886cf04ba1f2407980f1297e4a3c93789d2898711fc48087b12906547443084c306ce098412e81b5036e0884a53820b260521860cf8735062603c48f08fdd053253dc12d81b50402045427880e48987421ca6286670f62520c480951d2a2e1d3423f928f098652d427894f30cfe035c43086192029218630c810b1e55130e84394c50cce1d343e888452a3111fe39390870f621cbc50e874b22e6065c261847f10c2066c1b5870b0e1e097422a86630a3a1f242be80f301e2208ca5f89d3108a0c149b848618f62421c8b984c308fe218450e548188aa46ea430c90129061cd413e828f061a51dc5bb8a5f20fe04643e887cd22f61eec3e08b9b10c2274c18981c523c2075414990d321ea0c8c5d482132a424e260db825a90c30a5493184e7293911fe50e923708fe52e23e4c73d0e76182c11894a30102062a3dfc68f060a0a5443087bf0f92420e9ce879182c60c9a23fc667032e1cbc13e828f06ba0c343c88b770d9e544c23f8b9a89871c9c48090870f62520c39e872f0e761cd4a8e951b06ce098412e81b5036e182c1109083260616dc261915f060a07144e953038e5e1c9c385873d0e76521c32a834302de05ec09493a3003e01c48b444c38f621c9c397870f0e16520c475868129024e24261844aa1071ec4a41872712025474a8d836704ba088413081b501de182c0db872f0e16420c1049303068605ec094801f00be177ca8653038e4e1cbc981551d8e5e1cec39a819b024a0d9495081530686088406f80db23fa03bca8e92a2aa37421c8b994b9a46e52e450e54f78536520c195948f036a0982a5cc27d051e0c34a198a5ea46f0a3ca7b51738e4e28743d8873d0e5e1cec91b951b298a52e40cd836b0e1e098412e855726fe182c11894a3192602048b9818b01e203fc947844aa9731ec484391412972545aa90c72f0a96542c28986090b6d547e2a58708a9731c9c1a9811922f653cc3a5872f0e6a0c3447087d10f9a1ecc3dd87c12972274c18991e105260c8c109825b03620b5433187090a3a0ebaa5cc29524c652e2a8dca1d210e450436783550cce0c340cc92cf2a261f44a79884526e252e627394b8a46f287448087b129061cf4397873b0e6a48dca62951b033604941b292a102a60d0c11080df01b603bc8fe818b2a3b015405281c50c760a92a8dd087143a51aca8b52378e4e421c3a589010f62520c397873506ce1c2c387826104ba198c28e81b5033246c441188452a3654648f08fdd246d5466843928f2a31546e18083132a331aac34789d2a9531cbc39383670e164a4432a94a8aa2f538c4bd5515820608428ddc1972375544e332853524e1450684b89e0908f45040678847082210348205511887a222aa74d4e9297546ee04791baaa1f520c31586290e5e0d9c97991712a1b49342db550b8a965162926c7270e5e1c3ca438655249a156aa84d4bb0e4225f22a9c5450aa51f0e2b487c2a5e706dc13051e9875647a495352b9a5e64f8a89dc68f12d92ede89d8e8d015e38125c9c1ad0352095a4ffc9ff04fa2e4a42ecbb7144d1f0e36787430d1e0a5442e87c3257147d6310873509c20ea435591e9a3ea47a2a83d0d32551072e02581ca9b7709f45d84b6b84fa2daa23fc27d29fe2ea423f949c8f7336ec3dc54cd8526045c1a149d3a99a274aa28d4510cce4b3c3e8884529a154164e089fb296247a25d1c27d032a2edc5b48b7925962e8a4b7c35b069625baa81c74d13ae280450a881513e9534613e874d254e53443555501913209f447f4b6584fa2d92a5dd4bb143d05061b18140a823149ca0854ff8cce1d0c0ca830d259e4bcc95354fda096160482a5431a8624f8aa7dc2cb1e4153d614794f4a9f321049f154f784fa2ed2a7ac27d173553ce503827f13754f560cb93d4a7531d2c39781990afe208c42289e522e2) (q (ReplayFast.packedGroup 6 0x1ebc3e587b7083a482c1d5926313911c5e310862d29a6540c333874d0e2e1fe44e689770d1e275a3fcc74d23d24a9c4b8871510991c5e3a689b3137a20544db42d58e9a28044fb89cb0cce159c34680eb254e212c420884d102620bc3ea84d10d9a238423789f912e6152495d409d82ce03fc275862d0c42504c0b3862d13fe271404e80ff09d6284c4f989d5282e18843fc40ff82ce18a43d894830e4e1cbc39a80ff05aa0c4c07891e11fba2074a4888ab0e2e202c261829d002e4d0c384851d10ba09f43a6830d16ea297408c808f24892176078885c89871684261485d84fa11540cb830d114a470a405c7170e6a0b540e2816701e20c4c8f0881d0f6203fc455862929223f7439e872f0e765354a5d845529ca130c433865522e20d2413e875316f204648dd47178f6203fc16a80f1103a22ac0b3862929220c4c39a91e105263f740e287270e7a1cbc39d8717101654044ef8979295e130c433874d061a064432a83850e121f4c3e6851d0f0e1f04a2e90f5140a542c50b480b8e2e059c31682d501e220743d888a9061a202a40ec2d506261cd48f080ff02ce1ec4397872706ce0a6c979946d22e11c5e16a83130e6a47841498fdd01e2071407f81670c5a18a439387b10e7a1cbc39d94d529764a5416b87530332524445588a913c625f426188670caa1c2428e857d103e20843e0878321ea517450c950b1411130ea41859f036e523c12d42d581fe059c31687b129060b54261885d0be21c5ca808b65103a461a455c19b06d6273a3c2c08f0f092076182868f0c4209f40ca874d16ea2e441a58569070a38943e88ba7108a542c40e8b988e2f1ec40b382d5098621740cb85f104fa0c3422a871701e64f84452c349114a295238bc74b238615fc1a5882316e62d7438b88aa939f1f2412e485d89860b54a5d845510b923a61b5910290bb5364a7644c385aa03fc0b3862d0f62520c310928f09862174a8089fb138227444ef85690e9a1a3c14a834b1c4a285c2f891872a16281433486ab0d1e1d3442093f50f6e1f04132939d02c60c8a42ec4c3251e0b540b3862d0f622f6c42e93e111530d244b788a5914a097242ec0f303324ea41a491c289874a3c16a81670c5a52ec94a94ea85ab03fc0b387b106ce098416a885d11522d9418284c29153059c16a87b101fe0d9c97994a910ba1d2c0cb87270e5e0d9c387851d22e24bcc13e830d08aa15f441587d511c24934454485d81fe1ec41b3816725e652a4a6a950e85ab03fc0b387b106ce4bcca5482d52a02543a16ac7270f6203fc0b3836725e652a40cc82d50e964a3c397870f0a3a45c433188e90afa208c42283af22761aaa38ac7d511c10b5694787b101fe059c1b392f3295218b494a950881ff1ec439a80ff0e2a273c16a820303891f0e70480af1d251bbe335927085ab0b543778ba329751bbe38a82d50dde09f41868455287650e45bd46ef88aa1bbc42e471585aa03fc0b3862d0f621cd438a8313038a47847ee82d7072e53543e1827d120a53fc47d42d78536520c16b471585aa2dac38a8ba39b762d943478305032a2e5695c92ce8e2b2dac16a80ff02ce1ec438a827d061a1154a1d81970e9618b45ca809b17461c845314ba38e5e188439a819b06ca452c09283430a3a43b49a893948e2b0b5422a82d516d60c343d8948302ce1c540cb874b237d1c5622a827d061a1c544829187283e4bca5b5c2d510ba52ec22a86ee93cb038427b46efa9b250ea16ac7350dde07143d880ff05aa080c4e7c26104b60dc4452c19b0f911f0e39a948909c11bbe16a86ef02ce18b4310874d0f8627ec51089d113be15a43dfc35d0f7d1f0e16a86ef251e059c3168bdb13c91bbe94794bb10ba27141ae89e313aa41fc367829505bf1f343e0879105bd0b560b3862b0c521ec4a4187350f860b5418981c523c20a6c377832b23b91bbe97985b726de4f3445242d585aa4a3c3e180ff02ce18b43d886ef144227045ed89d10d1e199c31689fb0e9a47d487689cf06ca25e44ebd31711c1273e1ae872f0686049409884e712f2285ca0e8a048ddf4a3c0b3862d0dde0d24405cbdb27c11bbe0b380ff0f864a3c16a862d17b606643a694e70e5e271c4eb8a010d1e139c9e191f521da1bbca7842d5a51e1f0c0b3862d0f6218843a6880b05aa0d944bc88e10fa623a43e5950485ab202c50789d101d6059c31680ff0f8628841ae8667138227ec94787b10e5e1cec979826104ba06c411082d5031a06444bc92a3024a054c054834300ae038494594b120450b561ae92cf0fa21f4c3d992f1299a0b52405c7c3251e23a4a0f880a91d3059c3168bda901706643a6880b237e2852405c19910c253bc9e1819b024a489a3e1c1670c5a1ec4a41873529aa53a4180928f23c20a6c7ee82d7a9ee4e248c340ff81e603c416b80ff17460c343d8816701e603c416b80ff17461f0c1a4880a90c31d2c7ae9370901709f40ca94cb29fe51d45b147c38986098238ac27d16d623a45d244c38416273a07fc2d701e203cc0b3928f098603fc0d887c306921c523dfc6cf0f7d1c5631694cf27ce066433389d10e2a277a3e1c17102f21f0c08081528f8703cc07882d709864a3c0b3862d17b6188431693a913f625e451089d10f86277a07fc0f301e20b5c261928f292a059c3d8826106920dc4a8a80f101e618b431080ff2716) (ReplayFast.packedGroup 6 0x10bc9a887e6a75312e4601539da5de16dc1ec8518a24b0c2489253958ac24aea9c4c1310dc60d0a9c3c5c70d054dc62ed91b2a6d7171c33d412b8256007a9a8c17b085a146a99ecb130e7d4c8621784310e6a0604270531782f6146a981c6d70a35479609891e4a5e7139c60152f189b61cfa977c6db0dbe16da963c62d0fcd45b62e0916ca57f021c1f344dd89ba10b40c55297841a17f294ac5d90d3216da949d29708024a549499297080a10246405297a52e36542038c86a52f4a5c949d29326954a5e94b8d5aa57b042462452938b924a4a655c4bf19554ae6216944ca2c712cc8b1529f89664c728b6c49922d94a5e2018c86a2db0e7c8b684778aca159c3268476a5274a4c6ad9295881231b2949c4030802321a23cc5650ace02ec23c45d18b8a4c82020c0410ba242ca948c74f0af934560cc8d14a51b00e4028936aa4f70dec34b873ea4df022499e520f80ba483a936c5ef0bd216da926c75d0c5a16440b98434800300043245089a11207928fad1f505a20aec7745239a1860552913c0912795483e2f383c0a4170ccc93f51f59dae0af479d51e98c5e4344880d10104e12fde2d2859d0bf91f1e91082a28653046419487c7257d2f8e5fb866b0cce2f8a8eed1dd128a19a44b251dd8cd6199c4a151c3a7ba43428dfc00f013e078c86851bba14244241f2517382364afa32bc65b0cae1cfa8abc6990e7e196c2705141892a3d9a7c0c4991f0144ee41d822ea213027c1395101813e08ba872c255204541068a885db289a0174868502384164332807c5dd03c5402e3649192a00f1944327873e9ff708148c44fa18b0243a2791c6d9068d0c9694b83248d2b1d6c87446938d2a1a4c2db4efb862e218a76ec697166d3b0e3a7819708be15fa75dce3b057a3952752c62d15771d5c324427f84fe2aec13e89949c6753d4a794e25877a52346e7c5e30e7d37269cf85f6974f16742d68ba696f72dec2ff4ba3a86e2e8a5c3cb87296d370ea6e900684ff0a3c13f8982896b42a436b84b50e1136ee3bf82750c725232612c0df01b60df48ce818b024647f25d3c6d5293d2e96962801f233a014413a4ba395d219ac5814aff932e0a3c57f4ad395a62b6a5c8c0f102292e3e32792e296f708442ee85f696eb169c2fb4b6f96de0a3c1428b4496674fbc4d0828f16652dce511828516ad2dbe503828713492dae2d3944c96cb01d4026805308692b4e5698ad929fe26225b1c3c300ae1f9a5afc05300e92d7601f83a2965718341f047918fa21f343dd87c10f220b8a58fc5570e212c4e2f785e922152c4607882fe94df17ac2f8910a94bb08149e84a5b83ee27f252aca2b04fe28da509c0bb01723f52500c5d71acd219628f8864933f182c4cf49ff8d324b1a4fec5bf184908563508214890b179c4fe40f781ee12124fdc369252127e62b88dc293af44041f7c9d7080210241f78ea093ef27dc4fc840108123a1a4fcce8d081e3fe24fbd00b1ffe100c74849dd807650324edc60907c1275e4eb83f1080641024ebcea907d63aea4eacad708a62b524e7c053270d273602888a487e70fcc75a49cb893a3a92418c9cb10623b824e5c499094a3b722f0c5e103bd267e2f093c892ef175c2e585fa92e72aa41848a9692df4f8455248ef893e124c71948ab8096441a454cef71e02126477d48a58bc20782433c867094a126c8074867a00212747fd485d90ba37046e484991b9d217642e84a5093638ca42ece1d093a385a418c49b1f0520767b38ed7093a3db240ad23909ed202e21591088ff301240238fa08f7f396c1e48e5c8cbf197ca7045bd8b7a44623dad409048a3b0c12194088f5f2fcc1848bbc8f3b0644a3a4785a8be045238bc73d0e760d7e0658488869b0d7c527834d14dd1be679184991e1d1a2e34782e08aa71e1c09f435f86be0d3c59544c3843604941b2834488ff086c1b3825885b3031c33042d78baa1e7214ec27d171653fc5c042098cce19a413e8b9e82cf0d742a988e081ff12dc649409d8f621cbc39a948302ce18a431680ff033e0824a48809d062603c48f08fdd0f92434c261825d04b60a741008017022a5104278929f01ca4e4416ac3e1108d02763d881670c520824a4880ff09d617c404e82d50c5a09f40ca830d05b243942788a5529421f4440787bb108a0b5c23f8b6316e6296c3c28b9688ff1a3413e94d10cd22dfc4cf8b6085af2e3c5af943516dd0b56947862d0f620b54872896f25190b563a6862d0c420b542b482d7142a27743df89cc85af18b40cf872705ae10e42c884f122624a7c28e94c327860d7458886f885af1884316874d05aa13c49e1868d0ad21d34355884b1082204c3e5882f0d1627d436789d885ab28044ed89f71626272a104c0ff033e059c31687b10e7a1cec39a8209062603c48f08fdd05ae006c054818b066e0cb412e42098412059c07f84eb0c5a027416a82d98c4209f40ca830d28a10b5604e820901fe059c3d8928f05a908260b380ff09d618ac31683bd0f62520c39790e506ce4bcc8b8826104ba529c23f81b5044216cc32a930322ae07fc104817b25dd0b56275819f0c5a1cbc39386210e9a0b5421c8591296621343ea88e1163e0d94092854911de20c216ac4eb033e18b439e872f0e76188416a871709e20d948a581250a924f0c130847f02a60d0c0d8818b01aa0a4c04b82d90f6a))))) (q (q (q (ReplayFast.packedGroup 6 0x119c777840f07fa3f448508fab00f2012c1c581a308c63ba401584091fa608ec68984111fae19146af82650f4e1e94001879b14260b9c28081e703de0f845958fc30d722fda30fceef081e10247e9823b1a2610447eb83fd1fa2107c8a8800f00b60f8c284818b0b1237e2231c61f08c52e3e041842307c5118e2318eef081e10247e984110b023f5a231ceef081e10247e9823b1a2610447eb83fd1fa22e3c2838463218e103c77784111fae0ff47e88f8d171e140428391cb0db610247e9823b1a2636146fc8415083e108c1ec83db1f9e17540258f4107721fa43d48797219217fc6e481e70b9627f479d50c99dde103c7c684111fae0ff47e890d11abe3eac97e822d06860d941b385609e83133427b4df9881e102477784651fa5118e322842108c5361639286471e82118a5c7d1cb081e10247778fd308223f5c1fe8fd11b0a2e3c392864708c6107c6fc8fd5263a3f2e2d3859f0bed37e62378814971f3614777840f07fa3f442088fd72396156c0a8855908123f4c0b5823b1a2637e45c7873f16563d0620f8814971f472c3968b8f0e153616208840f1dde3f5c8e5855b02a215643aa8d850e5a1acc3854d85881e3bbc1fe8fd108223f5c689823b239610247e9816b0ab21d541ca873f0c1a0f9c00c8d8508d937e632b931c906b141c59546db8a12051c2ad461f9dde103c1fe8fd108223f5c689823b08123f4c7a08df90bba472c30f88350db6103c77785cb21063cec36482c71f8520d6011840f08123bbc7e983fd1fa217f42e593271e763f3c02480af03ee32fc52d461f9dde103c1fe8fd108123f4c7a08df90046079c1018f3b13fa02bc3ca87710c3e4c9c99c8fce8c3f0ff42078eef1fa210247e982031e76094437885dd0356472c1ca84111fae187c41a910b25de4ca241ac23b1a264322378c4450de2096a30fc1e7081e3bbc1018f3b13fa1e4c41a878f0f460ff47e884111fae08ec2048fd3040a3f0c2ee81ab23960e5431e86470c8a17d41bf8fcb02a2187c2db85810ac213dc5378d588c3f103c7778f3b04a216fc1fe8fd10c06184430f8fab04b61b9c998831d06e51b6e2fd86470c8a1b6c306861124f6475e0f1914f00aa09ca36dc6450c8e17740d583950d2616dc6c2873f0db61f5c23085589e83081c7a051cb881e3bbc20884bb1fad3d06028803700e93bbe86184111e82464c77751bda64e107c85a8005000e4be41e051a9883e0f027a0d18f232612f486084111e820b447f251938b924d2a86dc6532177140424650838b8e17247ed4efb85760b341688ee69de73bcc15c82cb1f993bce78282b31de5366e0e682749b2f1a5c77d43bb8c5a0eec21a4d8baa0e43726c2c7550c8a4cf26bcc0070072475a341c4eb236519be80385c70d0619f42f4866f0c1a435a6b4c28d051e26626afc265047d35662b792289037169c2cf85fc8ff74884154416187ae1b4408f91b91a96206c0b087fb08350c8e08c83229aaf030407281012351202640488209aa314841eb8d4b8afa491c27f43558e360c9a182c355060922a6114808127d5219e43388a89a8f16942d682a728c534466888ecf1d5610047624d438cbe4aa269cc407080a3aa2688cd110806345e20790789a23415c204904a9a0b1cd44e682fc99ff17b42f985b699e74c7c6264c3b880230ea129c2531cad33a60a8826099a706c48fa8fdb05723c4a656c403081e3df264fc5a50b3a17da641c37d0eba18bc39f4c6b8d2e0bea618c5c923252c1e2309206960b275c2c08846847731ac582823b046a096c58381f119b630c2583cb0519fe3564641823f0f4a1eac3cd823b046608d41738d43160e351c2048d4b083e327c61880af21b60a4264fcb0519fe3564641823f0f4a1e6c11a82e71a862c1c6a384091a962c5e20f93da960f0ff46ac4b059ab20de41be92fd160908ee6ac837904764524582cd4707fa31aa11dcd5906f20dec1be8cff190608ec5838b05162e49cc6694b17962e34e41bd837d160a0de45838c9f195a334e14a8d10995b1ccc1bc872b06f60df46748c711aa2357c1b7836d093a1c242ab8b0c962f0df41bc8b070e661cac1a48351063e2c5c6888c710e15320e11a826519fd30ee1cc885508060ffc76548ab8d7a46f219dc0f106f61cfc17f833b24490e360d280790ec101ee03d838d1aad1f7e0d188aa80f701ec8608cd287e315bc2b893ee80f701ec61d838d19ca355a1c6cc83081e365a03dcc83005a420c0d0856f0ada33cc1f88d9b0b8601ec6bc93471a0a01e40fb81b30f1e1e543ef838d1aae0e246b4839f0ec2124424c80b70912362a1c6c56d0ae20f841f1859d21b101ee1f88d9b0b86320c0fb807b071a33cc0169083034206cc1fb878f1aae1d8468b90c319590fc6641856b0ae242ec6bc83f108ca3612679c56f0ae2011c0248cf2a177365c20792af1aad35a62b7857107924fbc6b45083848a365a68bc0bb0172345c8e58d8a8f6f114c94845958176127423ec64d08f9164e03c87b70b2a164c427d0bb042d1ede0d984170f1e165c3d18216882f105c0d94305860a0a5434786cf29f21edc3e0908290331214053920e901b14a4427467790322032337c6770cde16da31bc37d0c6e1cfa9f7c5db07794fa62a390ce825704bc09553e7952211744bc53dd840e17fa9e5c5c70bed480637a920129414f263ab867ea6a3) (ReplayFast.packedGroup 6 0xcac74f41fd8226436c4e782ff06fa4d3485391f70a16043439f8757241e179c40c80fd067a4bc41c981fd0f3630c422541fda1ba06c496287e723f61844195829b0b6e3cbc5558aa90b8e4f3207ec2ff21b6273c28592f106fa4d349948819241e429c8fb80fd021a1cfc641875703fa0a2c32391fb03ea1e8414189b113563cf44b447a183364a8a0fed0db139e4ca490782ff06fa4d3485391f70a16043439f86470eb647ec3ab8c8325e20cf407e81c127260a2c0fe933f136214e44d541fda72601842dc933f13560c448cc87a103f94cfe9d9832b267d043685391f7139e0cf4307810ca7774f1c9dd4b5f85162682086c9cf067a4bc41be934d02190cf6878881904e5043640c90a701fa2d7c1178339067a04329a5c28b12d14cfe08982fa8a17142c17f93291032436c4e78b5f10b6483c0298075251a00dc01d8261108e118c20f8d79247e0dc26bcc19b2889142e17f90db2652206490789cf10b64bc41be805300ea4a34130850b0fce043c3f285091af1142e9468261103246d410f92f1214e03f48fb89cf10b613b41be934d1036191c39f86ff0dca142ca33533d86a2544a998d00d1efe0afc816532985fe4c9e93293daa63f103c74952f984360dc413052f18efe49946df50dba1b617fa5afc00716bd0c9636783249e8b3db480082c51e2535e60048007029204ca4ead1b713a92c1e57c8991851e264a286c50d059a3bca286c50d1dc20adc768450d856a0b3c7a244dd8e7e143458342ff85fe3bbc02980750072176c9ed91b321b62fdc986826104b626446bc864706624be4029807500764d3408784dd13ad264697c805300ea4c342ed90db2366273c9a692f10072098412d833313214be617f805300ea00e411a81ef03d2044c65c42ffa1b60bfc8f9cabd04fa265a17fc2ff26192c1e32b848c85ff014c03a803905fe1a0c58391f304c20d241b38abf25f24c72558c27d15614c76a358966a5f306643a584550a7215f441587d5061a0e12957c25b24af4bf442351f380a6264403a4b07a55e264a4c8cbf71af10bfe13f805300ea00e401b819b244a09841a4836b157e0bfc0aa812713222c1c8f94991a4ae264c4c8852324f1495e92b92ae85ff09fc242851d24f20bfc34192af84fa2ae2341c5db0d050bfe4e7805300ea00249a68993130e1d74182898506f603c48fb938105fd49e618690f6a4af09f4558922988b6489e18693e0957f2afc4cc522586ca468a8fbc5e30d4246ca8fac1930a4a437a8f9c4eb1b7d1bde1a886f69af7103c1fb8d7aa397183c1998230a32314e42998aea87a30e6c1e850db8bb613b48d949cf8c5a273a378d1f50de12afe13e8abea1933cf44b348bd90e209f445e4fcf8b8a3f3a1e2d265042a526c1e282750bc6495a512c28b144916e64cb8283135d0bc617885b89faf4994a398fd6a17725ec13e8a5ea1070f8c4eb4fd7a14209c27eac0810106184a7e8c66d0ce616da7e7c03523e60e7a5b9caff051a0a2c511428796e60a1c8fb4fab940e0a2c5734f8da4ca42827a0c37d013e021c0c54f3b881239b279ac27b051626ea1dcc5ad07713bbe146827b0516270a774c44115b937e6317809c8a57026c29592791d8536160c985250af9344e2ee8a1299a71184275877f2535284e0788f348f570d24a1147a58d424642378ccd31ed919be280865e89b3088c37083468773087c42f40cb81961404254835f217613642d683b88c3f489c4d044b18962436a2c4c7a50f560a42086c18b021a0bea231c3e70fc64cfa1dcd37903150bd6777840f07fa3f442048fd307723e342088fd708c6187c2ee8ee90496162417a800f01120784139864512ee1bc217ac2f50cdd27e6306850707cd19be2078eef08c63ba41dc8f8d07fa3f442c485dd03c2078c33787e28f37107c90742f59dde103c1dc8f8d08c63ba417a85898406081479d82c51f850bd63cd8eef081e0ee47c683fd1fa210447eb84091fa6118c30f85dd03563ba41ca823b1a26077c3f1850705ea10841ec858108da191c39f85890bde1a4a3f1d26f234a0f8a3cdceef081e0ee47c6805d00b201441fe8fd108223f5c2048fd30c3e17741ca823b291619bc1f183e70b3a18345fb89f918d519be2078eef07fa3f442088fd708123f4c23183b91f1a187c2ee8ee90476344c28382f508421604236864724f616262fe85cb21060b4479d42f58a12141c2ee90a128e6119c23282730c8e1624844873f05ea062a30fc42325810ee6777840f08c63ba401584091fa610447eb83fd1fa2068c1dc808308462e3c1f290a10a0216947d58a131faa513403c838f1f9e012c20ac0030f4e357a1dcc40f1dde118c77481c11b0a0ee47d5841508223f5c20493011fa510562078eef07fa3f442088fd70c220224937850708123f4c9bc81ad08420e5411d8d130c8e434497e822d06860d9c12a866f1e760b447ed43b9881e10247778fd307fa3f446c28421082a187c7e7804b0baa0e2c0d184631dd200ac11d8d1308223f5c03c879b0c8e357c3d387e300060ee405b8a13099a14046fc479b80f2103c2048eef1fa60ff47e88d850842105430f8fcf009617541c581a308c63ba4015823b1a2610447eb8d5f04ca1e9c3d287e300061e6c1dc80b714260b9c266850103ce07bc24785ff1f861b1432b4df98cae123a6c2c40f08123bbc7e9861f1f9e)) (q (ReplayFast.packedGroup 6 0x48fc47f45778e9622848cc428188e243e208fc0cf04f20e4c1ca8397023e22e4140894112b2254c432894b08da4c82140c11f1172255c44a857711fe0a0444c45778da215944ab92f1019e0e4c1ca852108a615dc41388d710661884236842e91af1a3434788f105024ca244ac8fd0502225208fd2f1023e05844a9828f112910f61c983970d1a1a3ca1b416191ae148421e816091af033c13c890b282224fa08fc71d0c4625644a98199087a047c6a848b9a5e2033c13c892d126624d4498886508a6147c48385771143208c4228eea8e271c4c46b484d9d4e3b1c24c8ecc88871a048b840cf91420a3c4b0844312ba115413c89430a66065c2bc8823108a22e406786e71099033e221895d04f2250c2998391072a235c2ac80ce91af0e541cb851b266a144a45cc27907260e5c389484d9142110c4ae875304f20e4c1cb84f705164aa446b8911120a4f1a221d38d276e24dc13c8943109a24a445c8cd312aa160422148b984f2250c426892911420e4445c808f116b1604745484d909a4e349db8937114211041c88395207a0f5c4aa8cd31172023c751484d84f221344a148b389323b12426c39b1251110e1c883950a4e0f5c1cd903e84f3110c13c84f112ba1b9c450828f051609f44b088d7120a240a221c4e711ee13c448e891f11ce22449ea82791046211422188b50cc623ea221c4e711ee13c448e8279109a251c22188b2923b23dc273894891ef09e44268393072a13c447b8951113224749c6892b236224cc1eb90590756248a495c8f7078a13c4960892192ae540248ec4f1125e256422e892291ef23dc22683c50e9609e4490868d0aae21bc0c9891c92431a343a58197123b0c345ad48f784f2239444393d5103e1fd442689210dce23dc48e828b118924764438957120a2474492809b239d239622a8886916b0e441cb80e10aae132a430c199061a2182426c54b2545110e29283ae84f309e44b2830d0e9a139c4a6868d09e2257c495819916b6110c22c896284f309e427384f1109a22d447284e70d1a247c4738b3da38a2a5641587d512270d74186907e91f70c3435648e788b6224245ac4e709e221343a288e7116a212c41391c5087223ec54a8ec308b650e449248fba63a4662473c27911cb09f4450484d909a252245ac30d27c521364ae94ff113109e613c84e709e222d447286670e860d74426895711f623fc59e92a6909b239c4858949124624cc9f1884b109a204c3ea883d02be4b3a473c35d28f64f82472c90312ba24a44ab90a5126d22d62d9801d06020c34481830b0606235c489891084f30d7413c85b30b4219f427888b511ca0a14a1d48e58b6616842d785a911ca49e447348b5803616bc1c88395072e147426580e1116a47941179266a877226487b830d114150e68d8891c888710e422191b1127147de1888f3c925f10e48d891f692170e4c1cb868d0d1e242a483c393072e241c954892ea6530e4c1cb932891e30e4c1cb88f1255223ea456c393072e1a3434788aca86f251c95489088de71bcc410542986064b3a8e7c3d7239d508e36687470de9507e0bf873ea83b1a5c17c4593805a164aa0bc8cb0756231aa09c20303c5503e2e281b2839717540e554098e5a1c2a9e3c5f504fa3bac4814905920a15cc4ab84649227073492d918504360a9a482c1970ea611542bf8823108a24142fa923f12ca3bac489831324c243a2482c27d120a1d5c9e353f587923ab29f5c757247e4f1e32485f501394c7628e853d0a464c72981c395072e4c0a923c23104b946c61c98395103113f629e81930e8a13f492391b0a76f0e4c1ca862d08c210ba77dc54725453bce77d8ef28d07158c2b385690d0624ca9a6c8c323ca2332485c90b255225229a0c391072a2c1299fc9572a214ca643f92a911214c9e3a585769fcb3e1c15c8fe4a63b21bc3218894a5e34bc44ae874f12c14bc63a4874b12b122b645692a91165499e1ca839724ce144c0bd872f04e54a8e1ca8397268147de22a8441126522d645a85310a7a254245ac8b70a4622d28e3cecd015e38da7d0c75d1f4144ee06b866b2851334e2a4864292af18e44ab4a9d875620448f1495787260e54053843690f7255c145827b10f5255e439827d117d23761c983950c5a10da43cc5330a4e254240cc62d085d1c4e39688148d0713ac4974643824e499a285c53f0a4e255a13cc50b10f209e443d450b850a23721e2c391072a211a19ec0a70e250bfe9a190d3019a433a178c69705f21774a3142418cb6121a086cb5d02a903f617f92f109da0bfc086810f01f904362f191f7276e429c93240fd80a601d400380fd05fe436c4e7833d0a160df49a6810d04820ecc89d424193024d344e7805300ea00dc9788aab04821a0c552424195360cf495982f102f620640538a9d04820c041e2897285e320ac3ea881f0f8203cc1be90d10fca429c0fe8a9905e24a8c17d8a290602503a0fec3510d9e471a086d0db139e0bfc1be934d0a164f6c932810d0e7e1d5c97880a719a603f419e805300ea001c3218039007603cc0fe82851326266498e861127754c7611792a3263907f617f81fd264d190e14289968483190c79e834902a628a20fec1fd0a1603f4120879b861a2aa2120c2ff25e2429c86d89cf06fa4d348fb850b021a1cfc3ab833d0482090c122879b06de3a7a3cdc30121ba) (q (ReplayFast.packedGroup 6 0x576006815c911b0034885488b801a42aa077c00d01dd221e00690ac803f003400f45b7801a16da171c7d10f9a1eec3e082e290e721cc8514883a1421f8c4ed910890ff3aec733487b84d6096c9e7487984860914754487384860914767486f8cd614d437a46f382fa507a202c7470de50f1620283c490d70d9c90a450d86921432434c4391875219636b951e8ba300d42e848598b8e280241cc035281d0eee05283ba906718bc6cd4811897a33da406c56b19051fde230924c8fbf4a4c6a6478ba526360a3b5d29318f51d969498d868e274a4c6c446f7801a098c1ca919c82cf1d1c0b346838326437a0a1c521028519de18694ac8c4b1d1ca2145b38e9a3baa2d7c39504fa226c1ca45a982b60564804884709921c422d0c46123a115de29787f68a2b1d6490b44fb84fa0e52269c39317260e5413e8876899f06bc0d58473862a5072238c1270a9a472222ec7450afd110e0d581ad21e110f6791836c87df0464a4043c587f2104475a43978d2215da1cac1ad072a4b140d49483279d0e56a4188db072706a40d68e52872306bc0d6836723190d5636b870c85c70d5417140bd826202f21c3c74b1ec5072e1e4802905ba072c1c1d2fb0f3d0c8626a877e850313cc2ac427f82e609e60bd8154807700ec03a411f801a1b74370926c823b17543ef40bd835e06b43718346812f064c29d8455011e42ba032c75b21a9018e777827e803b146c28a86d70ac1006e7d5828f051a263200ac5c1073d003600d801d002a13d40068459012d005600a801d00c6019408f801b0212044c35e8cdb1df1025e22e889880c7047c00d83910d920fbc1e48ff8803b00341478886802b006c27a800d0c7a11ac4ab8900801b003400a83830036243444e84ed09ea252c4ac8a9d087a2402006c01b0bea003200ac00d04f2006a006c063003a110c443800d002a01d4032934108c9018e145806280cb047c00d839107261b2470083c51c05018e1c188c110e6231400d84ed2682232c4688a9d0886231a00ec383003613b427a84f308e2234c46088cb1192234407586910ace2314435811f070e0e541cb8873153a01940318197003a231c4ab88dd117e025c0bd85330af2208c40f8821101e1eec3b5883f09a6134414082e305ca02f42ea8473119a479428d930311861b2c46c8321023a1d14966800310d218943c54471802a0e0c2d481e3099e11c41458886899f1b2400d447183e2047c1c883931f220f247c7444392ae21ea21ec95712690fbe08f839107263fd41e69002878b0f1c702438380360c5c08f8391072a112a1c0c69105010d4e27a846c823f0f1408f8353087a255c341838307020c0400d837f072a0e5c14588c709da13d427984470136505c46588d11192204454e857f1182207c34b87f5083a1c7c38e84d3099e058c238925d26990f1600d811f06a610f44ab8383070221cc44584ed09ea07ec448889907564cfc8ff4353a68210f44ab83830702047c00d8353211a0f14147893509da3b741f743c592ae047c846801b1116226444e84ed1dba20e444883c510fd10f643d835312010fbe48689592476252a1e2d24923c50d4e2fa801a823f047c00d8887051e09e62fa8924823f0c2c46240cf8d2e0bf200ec45b11c9006e00d8391072a0fba00dc01b0dee033c13c85b30b420e441ca8681003a19a4821401d8dee006c2d085b304f21a041ca8397003a3adc207906a803b0e441ca84990c85006e9a086f704f2006c28e887925460d4a00dc11f072a0e5c00d91e5123200741cb839523ca42a498186d70b4216cc13c938d0dee045c08f88af0eca110a00ec397003609e41c98712803710f413c801b0ab20f1200dd38d11ba05ec1c9895704f216cc00e801b0b5e0e5c40684fb0db2142c116834710660a92285c6d906ce45c227dc957023e220c13e88f4887b4e3408f82790b661684285843d122a24c427d855b0ab21a043ab86d9285d13ee067874b0dee09e42d985a1072213ec33d89390cca1b3433b905489f7047c48a938d0dee033c13c85b3003a16841c8800d072e1b643ab86810e1a19a41b480e520f510f606786f707ae10f427d450b92a20f5c499435386a614fc28588ba90674aa427b480d84f216cc2d086808ecb033c1a4917a8def09e437b8941051e223237bc279023e245c37b89450db216cc2d0876506ce110a3b2c27911c60a1444646f784f2047c48b8397072a4794373839126821564423411f84f216cc2d0811f0cf647743b246f38de61bda3b2c391072a190a379d14510b119de29c83eb07ea1bcc8e24643a78245dc82183fd1d55189e3678199267915de14086771019142e28e86430a150d4e2a285411289047e08f839721523bec067827906a622dc458857710dd18863b2806c8aef115445684fb861a13ea1a9c11f260605ec77d8393072a0d4c21c843128f50d4e08f800d072e42a413c801d01ca0d4c08f8efb019e09e42d985a10d020c3439093fd11310d4e08f9303022e3bec0678279127e22343a583532901058675188b31d7d047e9a0811f12a209e449d85332332208c42280cf12a21d2c13c8393072e13dc9548eeb1211047e08f82790a42466440f8817237205844ab857711f209f44464577819e21942bb932904fa23c20b0c0cf04f224b44328577120d047e08f8161124211920b0c0cf0e9a46c449981610c4e) (ReplayFast.packedGroup 6 0xc66d8c2b017e34343d38c9b004a15b42b78dc51a5a02ec2e58c63071e1cec0c48cfd1a6609cc1598ce70406177448c81bc856701e40d280470829069e057899a834734cc2078c6282ef0d149a38d2b1a660ff463140bf817e0ad41598003056e05dc0d18c9b09fe01ec26388bc82ef162465940bf800602fc15e81771a3e35040d1c4ff00f612e49a74177817e05dc00182bd1a6e13fc03d8707269105de05f82bd052605dc1059137034e068c64741a789fe4c5403d41a3910a103c6b1417781aa0a4c27f81a700f502fe149800309fe01ec0bb80bf1936068c0d3d3150fe5068e39d818919b6082c81190e51842246c1398c97189609940f880af130502fe0d3800309fe01ec6f18475034634b465d838f017e336c44b890f185609546998ce718c633f4023802300f210520d1c47509f6068a2c4cd3709f6337a23ac4ff00f64d1400182bb021634da0d1c003111105de64e80030216347a001c1770602244466d8185022a000c488837f0b9648ac27f807b098e16240c4873b04ea0c0439b818505fa4d148d78cdb19d6343c16e8c2f18d2274c05785f5251d000e48885cb19b60c0439d8189030a1cdc48a81c105fa2474490911b04ea000c15882c303461e9c62e8475184d1e9e27f943f00f511d62b58571015e4a3c2fa890307e2430c8468b87120e35920d1c301007a1cdc0c282fd19b606a4398817f0346343a001c3011222248427f807b1bc600f448e8737030a24540e082fd19b606a4398817f1b22000c6a082ab1a3a068e0629273068a088400f83f11201000e1c78c45008e07040c4873b04ea068c2b7856d04aa323c6848da1004602bc03c8d5f04ca1e9c4df89bd08ea000a490c301030a244466d81770229247e6228d63079235ca48ec301030a24442e58cdb02ee484248ac9110b962454866921f040633e41648c94922b244427f807b122a0b2415882c31236243c671943f19d5246e2e5873b0312325464e82030bba09540de8273123300140f049159222172c39d818919f2243c10185dd196606f416080051a824db40f0491189fe01ec2b5856d122e244448a491789fe01ec25c88bc922b245466f82c91921245616282c71965244625d90c312220b1c15f93591a8124466618c51081e3362487c5cb0406446a486c90d006600a4610490d9946009461a490b8bba504a484c5dd0bf5241e4838d4f079230da483c3c7079630d2440c56d0ade1fcc6e2888119512416279831a920715ac2b885f508d522f635e918a9147066434688d2913f280c29a8a1a912f172c90f488991123242449c56b0ae22f6c2328cca911f003c03a4889821632ea442cd1b057a3682440cd9105a233323f9c7f31966324415d8c988fe732dc68e82b919bd13fe2b8856d09fe0f843f9487d95fa199c57d44ff89fe1fce3f98c8907f635fa3f9c41107f231e227fc59d0ada15c41f190d909fe35742088c6e89ff102c2068c8888370e8c1d0800521c1104e08d83d708261fcc3fa881708361c7427f4877912a1922438c69121f121b67a182d11de1059e18686670c32059a2d8c5391a2916be13e828b157116269458d97100513ee2e58588863b0284052889c85bf02ec24d847a817b12ac8c740198b8e1afc9b7401380260e5413185b0802716bc2fa80bd063a004c1ca81af035206ac16f82651e5a3e5c15d8f8a80270c7426983490032227c493801312b6133e22d93e08033134c1a484cf110a004c44b844d244d004e00c85af017a06bc00981a90b561184275810b02260f0c59044cf89f6133c26983490b4521863ae85b58c5a118432445a3832a51d227dc1af03560c4c8c244cf89f621f218ec5af035e06ac18085f5230a0c3418e43939cae3a4c15d8e7e87230b44772431d8606243a16fc1af035206b47d48f3105763eba05ec5af0032134c1a4862d05be13ec18e80bd113e10e4913431d89f60e542fa827b10e10b7e00c82df072a09f444b42df88c218b435e80bd8b6a168c55d867c8033006405e844108a2246a05ec889003210ec442401989f60c7416f801910da225c44080bd072621da05ec0bd1126149408d84d306920e4445187531a2a454c16491f4863b520c16f84d3063a0db216fc019072a09f41c984d3072a06bc0d5889710ee09ec1b2836b10e2220445186cf05be21f43d284cf111e227c333886085bf134c1a4839506060a5416f907e8b6309ec45e40198b6200641f285a3001642d45824901830a062402f405b80b64e121a1c1310dc64aec24583428f6f14e43db48ff9186055247ec0890c2208b247dc19b22d2054a47ccf5f057a3ce247bc0a5003d23d6229872091e3065ca8948eb8236064c6a545898416446a11cc2390b1208fa473c5ab0bba176c02f801e866b0cd41b848e58dae1c2a471c5b7107617da46ec36b02b5236e2ee81ab0b8e1aec86b90070c1e16da46cc6550b9e4d0c1518009039a06f246bc5df1b9d234e1868b94801b00347e848d1801a49a21dcc00d077123360068cfe919700349ce48c9801a4bba463c00d252904ae006812a918b00345d248c3801a48c2460c00d14dd22fe0068b128d27003434948bb801a309245cc00d23d522de006926c91670034a4548b1801a23aa457c00d28b522b6006925e914300348fe489d801a4a0a44dc00d228522660069252912b00348c3485f801a217a448c00d223d)))) (q (q (ReplayFast.packedGroup 6 0x21e41e487bf048a3ac2671cb13049633867ff8e07079240121f5c3eb1d7133363078ccc99bf184c5c94cd981922482669c6e327fd3336199822a9997195c8aa4cc78222042c0aa4bcd850a508244fcbcd113e2eea661c75706ed32ee3949134996f000c1e14cb3802e02a2654c7290d02166c3514ca584865002651c8a9108d32763479124993700f485884bb12bd30be37f8c2e99334b940b98c9892c325844234c99a85a16942c44c979726062a64ac72d065e0bea648c05503c51a76007869c991f3d5479b82bd1da5322619590dc990715842af84a923c931ee9f08ad498f342845824c6f8326063c4c94c6985de062a631c9990cca265a250c4a10df1282e37c84a520f5104e2978412918b1b742db469d800a23120b2cd590d3a16da04bc165012d280e49a93e113dd25d62d6822e828701ac1a4828512ea280c0a18a048c03065c478871b0c01227e1828bee8a47227c28f85231415317632b84ca98232a0c6048f3d1821314604f8adc98970a7c1a38c458dc216da61dceb31d560f246d9495d8b4a257256ed26515b930de24d84a51d9130d67218e510932392a617c705031530aea4c8f1a984f390c72783f51c8d309661284a109464002612cffd094a404a610c88907812e4e34f869b0b6d2dd6235908d0f690a2633f828910e5276e306818a90f321e4a0549659ab245aa4aec5ad0d45252e9558e3b04963b7a3d5c18b068e15ac35142898f56252c50482891819252e9e1828926b91eae3358669144e0a2460e42498e6e0624198836c80d71eac119806b2199072675481c91b61091e32e86e4846f252c11b8e0d078e382a11bc3cb079a405a035c23300d608dc47e87ab0082091c4ae406b84661eac02081e704c6091c5ba85cb2726080c859921f13b649944b28005004245440238b9307920b9c3cf877126ce01ac1248e40974b0a149474247974a0dfc1234ba584161eaa5cac8c10e1d2e4e810824b1d2d2dd680e824b1d292d6e6ff8fe907923faa589cda71d0e0f247444b0b810202a256ec4671fae275a537c093012225c2500c101020e06224edce11049636a24cdd0a113ad258e4b18e9a92cb39ac1258f9892c702c40578e0e8493092c0578e10848f258c12482471d21258e742824b1fe125862af8561119250924afc01d0ab52576813824b1d31256e3aa870a929b0a0c4a6495983c6230c4458188918b0044462495789ca1dfa0abc17b02e6055a4aac92f1db50d0e09884810685254e0cd87e492a33fcc1688ef4929b0a144c4494986fa09ac2ee89489247248c816494ba03e383c1e49018929317dc4a3c6930689251600489208f574ecc3d5912292870b247af4941821e040c0c4493f9186062249dc0c5003d24e60928154926f2234384491d9192247249ac9c9061227ca113c299044e007a499c99d061226ba289c8c90a2524c639287350c9124be16282c91efd24b613d89c09257096c198826092534aec97e492784fa27aa492c27d156d0cb64db827b1311097e196833704bd248e1688f02924315ac152491f90c6365c2ec85fc923b18341f4433b9b2e241c2fe85d90675246e19c825c923317f45fb856d06f208c248bc4f50bfd047e1bc811f031504b60c5870906f20dc2094c12d0252007a48ad465088e116c56e49118d1a1d34585490d82e647c2483c37b01e20622481c31524b524062ed940491f33bcc47c8ed491c70f6436f9317086d0896112812d241209ca46dc05900aa062246bc17b221e4024318843485bf193416f48bd860641fa37cc6f9117a3c9424f8f0c917b124c24a8f128df31be479448bb810a0622454c3e507c6183428b489984d6524a02dc67b00b6193c32886451127191c0c5405b96ea19ea001c00300b5224600188da9113000c46b48858006238a3e3c0030f8d22060018f4089bb000c26e47a180061e8241dc0031aad1fee00190c68fe7000c99b47d9800622a23d3c0030ff5032e00180ca8c6f000c31b433b80060cea1afc00306bd1d8600191568e7f000c9c0473b8006372239bc00311751cc600191c28caf000c32b47298006401a35cc0031c49162600190888ae3000c93d456f80064e8a2b6c003273d0ece00183b28ad7000c91044ff80062262262c0032445013e001804e88eb000c41d44158006457a1f8c0030d710d1600188908347000c86b41a1800643ca060c0030181062e001873e8313000c0c541858006016c1e0417f8b4e167c2fd4177823647d205fc59f0bf102362ce81bc80f7169c3404003800613fc03d85710d924b04046800304161cec3948ce0811b000c0858893030a245c4408003011a170c08980bf02fe24340bb8049079212641cf87e10ee607dc036408d8006023405fc4ff00f612dc2b5856f0d9213da046c917196600c444080bb034206141d4838f017e000c0bb916f0b8a044c0bf891f00920e7c3ec876103ee3f3c690808d191d06160c483f1030906261f88cc6830b245c65282d11ae505fe48b8c4505a230820bbc9171ac60b4465140bf89fe01ec2378ddd1bc62202001c0bf00061cc40c2817f0e6e343448b8d370312347c16682cf1976326c48782fd02ee49ca0c4c003122e34dc05f8d0d09fe01ec0c48cbb05a2326c062815103463494262803f01c9068e00181a28313000c05f8d0d0e7606242e5834504aa0cac86690b30406001c13a8228868b) (ReplayFast.packedGroup 6 0x2b2a6f1cd731906486a6eec2a113fe0a8a6e7c71111ca156a44fc89f17e1229ea49800f114d372610582609b4316b43078d919126062a68ec8951a39362626988bf0d7e45c26c3c40f07ee388a6c1c0850461282e83d8a0b209a1be26bfc6c9063535ce890855e98bb1f2412d43eb98ba44fc1f54d65861a2cd26b1c6691b850e1e8be83869abb23040c54d57a41e176c10a83bc9aa322540c54d4f87963fd216bc26505ad05960b2818a8f13199c3c489129a9b35046eb81f11e59352e3ab870e9a8307a40fb81f51bd134de19782a29a67021c1f14d2d865e1cfa281c5030ab134ae1b093e09a4b1ca49714d218db245c268fc72f0e1d346e1ae835b14a533f68158e9b081e4062652c72d194910f621e8376964f0f2c7b0430786220c1c5934cf38d4213da671ce930822404a666c32f0f55330ea3c8cc2882b08d420a4cc3a8b22252644c5a50b5a1a8c0d04c5da08e44fc753408b82f2022c4454c518a4214ec5194bcd8a722f3229eccf3188d146e371851a880f14f453943ed880e0fb41ff8ea08a6714ec2998a3097df2bc42978a348cf71ca433d4bcd8a8a28d25ddc0331c751a6634c8cde8a37146428d84a922a9273631789cc974b0de40c44b7589a600343854add879640e24f2cea327ea36b24aac60f045525361f289d692970dec2db8b930ad6518a08ec38b023909361268e90849f093c1288e84925f0c0c56049158b9a42d2479c00f03b906e60dc91110b3a001c1f248938bb21a8a43cd1bf0455215e02f88c28f3b2fbc5dd879d14e9203649882fa86e7255449782c71e410a0e14182b105923bb2141cf21055e3f82125cb9323c10916a7e91cd1e1508a642e83cd10ba0f2c81d8f07093a40da020c1091a350076020801d1e9501ae0c090c504e900761148041002601ac119930d06fa18bc00e85e90eb617bc72986b70ff60a241b9920b142609a40cd88ba803b08a4729801d02260104119930d06fa01ac5fb894d02861fcc04f80a72416410467e85c90bfa176431b880d0c8e1ed41418914803b08a4119806b00824c34729824504d20df45fb91890b92050c50089410039050e04293f0803b08a443c80410bba22ac439894b094a25345098233261a45a4865811522b633f41e6819f208201741e184d50f6a107c273801d028509160208233261a08a40358f2f1ca62fdc8f4832b230a2b22114c233219a010611482450082092c27684f516ea1ec60538dbb06eb11b494d424b80820c642f98245045208cc9c98203243e092c932890d09e613d4319826f192611ac7d889d685130df413a82710ff6027c9054041848a0df4114806b0466010414384f116de0dd410582890cd21d64622887286eb08a41198041166613ac3d8824504960dd42ee82070efe17dc2e48cfc86eb08cc12287b1049608a4108827519ca3142125c5cb2726080c90f8249921a09d2020c2450452010410582050491010602082450452092c10382488497010410890cb0bba08a41198b330bee172443c83cd08da1ed2124d26516e9010611982450f62080c13a809f0452010456e4245a7ae08a61148245040e339493290f118f208a41228207046649949c98248848b08a4035823306ea1d748748461048a081486893f321e2027c850920b160a092c8c748338e9645fc958437584520914105820524ca09262328248849712dc25e91c9191109265ed87b4848b08a4124890d10660912124c22906fa17c4009806b04660404083921f1ca608440e782690491091611482330bea1ec4486827504062e94797424389ce1a8c3948c5c845308a410782070bea08cc9c98e531e5e043c084810300d6090c3ec832b230a2e92114c5f104660dd472988fd045213c41d08b048453215c0cd806b04660dd47298ccd2196512c2fa87b10be217ac1148105021609141d084b7097a4724871812506dd091603582331ca6333412282430fb2224c0928cb68487311c121824b19a908a61ba85f510ae432ca2582330f6217c42f58f2f0422330c11489e490af0dd4a2582330bea1ec42f885eb00d6215c3ae864908c22f34189837706da23cc1d94bcd846617d43d8875d0c921184108920f19fa13c48c748578bea215c11987b100d62f34671830106ee0db43ab83b30c921a1c97b4ce386ea17d403582331ca63334865944b0f6217c42f58211045213dc3bf8cfd096e12f4644d0e306ed08a61198e5325ca01ac66684e7112642e4002800703ca3224114489390f209141e684db11261ed21bad44b046617d42f885eb2046487c8b48ced121a0dd40cd815512a632dc07f8ce31987066c5c88ba486eb08cc0208233204617c42fa8857289617ac1ba90b3000a0f0c1868ce286eb08cc03590230be2487c67685f50f62004c66183750316080ca2584db042a2e946714cc380d608cc66148f39ca608cc68f83bd0d4633f42d688f32169347e27184db074233f268ec6130b6d346e085821086eb17c42f5872d11820dd2687ccf9042134362b691049a13462495a43738bd2047c1a283728b8b0e6c11d45bd8b8217142de8f88988b171c37e873a868f0d1c36e8c4499ff171c394867c99fb0914865482d905a1bc41e4883699f317742c4437599be0dd267bc26b042133ae78a83c91b99339e36e86e11199337e1bc818b118b06844624ca58c26231a3dfc72d19bd091643c83c9194a)) (q (ReplayFast.packedGroup 6 0x4a3c1bf89629b53000c0c481850142007a5e4c303061a2f22073d05120b2172c90f890d21a200746fc8b091f62500c5db89af133a33b448691690d1e16cc33b884b12d2204c0cd915b12a6039c5a389a727ca268a4b1c963016202cc6d44b09803a2c22832c75717292b162758ac4a0b30844828cfb1159227da826cb9310c53ec6498886295832b645608adb145e32745684b47a2d224347d84b1d963a0c245a34e0f9c1e116ca6948bb810222ea823c44d08a226aa7afc4c51ebd376e25c8b94964f376c5938dd89bb70f1c1e68ddaa08b17641d95043818a1cfa537c3bd077e1694992461f94de187a166c2cd1b8540fe201907309363c7a41bc3cd106d2e560098b94a07b111432450379182438a26ec4d709b940b60578e189be737cc6d74857a13e215a551c5811d212a6697e825c872f2a5c5558a99153e2a8c1cb8aa0a057108c0c4501f892245544334fe98dfa068a7c7c3391fd139a69c485589c0f1d6c009811f0e7d36de7c78e07081e39a20fdc1fb1b6d157625d855c9bdf02bc81340fb81f6407a6dbc1ef1b6e0b246f74e21878e38826f9c0af1d5e0f247534ded9bda09946f94e699b4e07c47344ebb81123aea813d3e1132526664c990c913312b2e5898ce11596103c05782d6a03f0294a6342d79f1e0b5a80bc0af159535366a68211176e2602808c2bd1f85403604183e69feb11442268992811706040454e919fea3a44206840f20213a46748840b1d1d401e36c836ca00b4a846208b2a9d2b3a7474a901d0822406a772c4bb0ac10ade15b82cf1dc93ffe2b085168d33004c97e869922d5259697f89649ffb19c433c85b69feb3ffc7fe84111d0d0cb61968ab09b7b38241688dbc9bfb195c2434dd59bfa0b1c1588dd49bfb37f41568de69fe7088c2db4ab19562262255ec27d15793fc60fa81fb1bbd3fb670080af1d0d3e5631788d09c0f381c0f88f949f1f38040f88f8e9fd70c2c1868ad896c72d8c9f74ee9861a2bea65ac3dd003d237e46f8ee9132525ce65a81b2860f0c1c4b94651898e19440d14fe98c1e1b926a3cd471f8d2b0e1818ac29fc31bf439482f89fa3493c21b4fb19f5610d27d7c5b7112618227d6c43708c93eae2ed8cb69f53403c6a04f97886a374605291d29a8335346a08dd0812715b42db4091812602444b342778c7209da7c8c98908aa2b5213bc0a704ed3d7e90c85b68d4717748eb42f983162224351425397260be2127d463229d09361278f5f049a3d4a127cf5f049e094a0ddc03d03753d1e1668fec9a8f403415d8f4e8d77474c0088d468d671aec35983450e524e1a678c5cd19e1194632886fb270d25464a88f469f171be41534f5f9d0a3d1c1288ff09e6b22c42174d398806407253dc35d06b629ea491cf5f078521a616694fa90ab248c7ac481d90aa0fce4348d3920a6102475343ed906220721f5c3eb07da0fcc79a4f638916125a47cd04b05763f4a286c50d11f1276e9de89da9ebf44a44444f4ba4de10ca1f9c40d07e53ade0bc8eb69e87053c0a481889e131bf42b64c858e6a1efa615c59b234d282e153863b0e7d1be60648c84894742dc868930c892f282c37c84a3092d309e6138c2b07fa103c7844f41a5f2096a79ec60907c10cde9fb82a7066e097279cd4970caa2e9606680c9174a0a8a656c60907cd276e7b28cad1cc1182630489da9d8f08cc76347d7a8e61f5a360c6c122613cd675183fb20793cc610d83709e5b0d141b84f258ce60d12791c431085e4a6c0b981810f913c8671182a69e1b317c2078d2e9ddb00d47764f038a7629ea64bc37b192d3bae94d899a9d773f5c77547d78fae062a52acebb051a2952122c245208a12548254efba8e63be64fc818a9de7153c0ad42a9866e4c1c1544ef18d3e47522fdc5a50b3a17ea777c5370a6a29ea5ddc02f17753bb601680311c853bae937938925f93b2639a872f0cc222c2763c8fd1ca502fe2d380be9d8722c421a4ebf913609d275dca5504f6297a75ccb9311713ade0b88152823f1d6c08f4227835a089a475c52511d5129e2a184a690df03c4a1545938e8a21ba11ec23d0b251cde0cd873687d710e41f54a4186b2290268dc3591a3533660c18cd8993309a464c48d1a58a23421dcc59d0771110e22188c086531514194485f8026217a148c01d052134de32e8d3691c7064c87d46318c62238a112c09f044903d607a91d88ba300742e84415838210521b1c36322751cc61be8730896b153c25a432986ae0ca2222c01d08893ad64d28a9e85970b2c1668f00934b0a2c4d24d1d80263472750cf351d410dce1b98ef89d43263413e8ab4865b0a2c196488f800e223a74cc36704c13a5e34786769c1f0d747074e898c8a191c379488b85f6515c4454e6b89a6228492043ed87d6419476083f7208d0fae1f683ea9a1334242fe44a184b6388c1184497892e12848284e4ba5fa0962720ce0503ee3d3a712c00f03c1388e12d832b04c1383e1ad8a929c1b1d0c90048b9a8ae22e25dfc303177d0b5e7d68ff505ae3e3a705c68f11a5380e1b382309bff34bc11d840f18bd3216066818898ff08ec63f840b081a321263fcd93081e31fa08ecef71d0e3ffc7e18fad1f1e40047fa802b017218142dd811c9bd320444234945928a06f2563cac927c22b1a565ce01081e381a562c19128ea49d43468ac4958f2b1c57e8afb060a) (q (ReplayFast.packedGroup 6 0xf540c68687230a0a4c486865911660d2486881b50872147423283dd07b2007c14c88170da220cc2bc881f0f8209f41868b7921ea2eaa368c6d111d615e4410878305920c344be919513c5205e0e4823301ce10e431e8acb0f571eac9f0827d17091eae4f989ef0d6227aa256c793042a039c5c8819f09ee004c0c285f110c608440e484c504aa19143df83d5031a1a1c48690d119da45a432384390cc633fc89984ad06ce433c74887ab0da2205c419c27d061a2eba40bc833240609f440f8b7914c22eac40b852523b51b4636888eb861a287a368c7ad12fa278c50c87530da223aa3d6c74b1eba1eb23d5c7ab061a52f23d6c74b0d4d1eae18689f28f27061407384c5121a434467682110bd617c40e486450c8e004c3c983711182062c3d590e30b02243486887ad10fb4a3c18694d88f5b039c323864519da061400984c5039217c42f58211121a434432c879306e223040c587ab036a45a412a87c70f5a13dc43288930b5a119421b83e700ee192c1a48439023a21f4476cce1081e2c4a43ed3e10f391eb600980f3118e329426b805f01a632d423247ab8e524b8c27388928f2709541a48ced121a45a421c801306ce337c1a3832f19761a1c49090ed0f561be427584e7031a1e4c5df928f1792158424b87ad150623b45e147ad841220ca3c9c86724ea304232cc0e7030a08440e484c504aa33b48b485f10c8a004c32c88631aae107c3df46598bd617c43228647002619641b888c10316136c1de8fe1083e112c61382c90c8519660098cdf068e1cb426d865905f1131607381c90c8e19146768185176e004c2f885eb168e131410a8b91033e13dc431869b22d20a448c282a721a6132c5c9825d0c22243486880171bc5131600980e70c8e19140e481850be217ac8b4829119da2edc5a387c7098a29c4247c48f05920ac4773448f891e3c12262ca711f81123e1578fcc859b4bf42254291898a3fcc7af41858392039c21c863d17ee206c1668349091e44e46a0818506ce4d548c28ac9156221f41318a2f19c24fec58989fd0f261eb480b8290945f31ec5178ac515b121f643e823b1a4e30a41e4832c962b13049714ab195622b0693290409563176c455913910fa34d468582bb197121f612d82311b06146e0408a00830b123c89c82cd0692039c40d81c9087246b41b881850a36086c878451b9a82146c71191848a372b2456084f11562370c9f0887c830b0de408385db125628042138184891f0b34073864519da123c2e585fd123e1764564851b185e3a4228dc0e7091e172c48f8ac90bfa176c48690d119da0b341a486450c8e10e467f832d1b6e370c56091f309e2489c43e448f81ce24348688ced059a2fdc0e486450c8e123c1b3825b04624bf400b873f230a2b2422544a39e1222aa247c0e71a8224348688ced059a0d2440d86450c8e33fc1b8848f09462b0428d84e706663642251cd4110c62e44343819f09460c348f9451b86e233b467f8ac1162a2ac428d856c95832b245608ba31b852c56676916909ce2ac43d5851b9a6e20b2247c2cd01ce0dc467686450c8e33fc48690d122d2206c2ed9405022a067c24792df077a13dc008841f1906146c935448f89ce085426a8ac91ac90b360e482cd091b44e413042cd81ce2fdc0e48645121a434416692350bb20ecc130911d19ea0972166c1c9059a1d0448f42cd99da039c322864719fe2434868881b17ee07245648b15091e0b342e5911d0bfa097400380090bb208c4877848d1acb219c75042cd959235045608b5b059a4fea247c0e719da19143238cff121a434440d8bf70392139c278889304c2447412e8007001208c4877848f28e12c560e485db24691d062e58260894726640ca899924ea2af20e4c1c90946036c06f88971f2a084498644a38392039c48684a303362e44323864522b6336447d916919da24344a98fab21a217c410890b32716001c2c092c10f0a10dc2ab88fd13f24eb20e4c7410392225c6a08211003a1e6a0e4c741121a43447d6836d003a500c6b28e97230a08542e590b30656001496f81c9226642fc7028c3b0592391472183c91b45072685f81c91c0a39dc7368265061a2c520e4ce050392102c6f94fad81ce24348688ced22d21d04322864700260074a019185042a218c5c885d9033e3a5c2e590b3000a002496f873f1ebe23f47d64e978422128a702c08f28c1376e1e48e449b53067c5c8474181ce191432387410b96487c859916919da001c0048da909d613c423085811996328a6d4c0e70e82172c90f890d21a218f4584801d08ca112c20f88fd15952ede67f87291bb64b8a5a3c88d0e15279626d84368e833504108874110c600743438aa90cee28a23a0c01d155228a474b8a9685af243425140e7a0b241442f580e71f6206d46fc82d70e82036c7ca89e502a220724f2c0e101b6066c009893104ba19243ae810113ca4bf44eb49e58e56427409290ed1b5220523a0c2d720a237e455d86490eba3b9440e42d7a0a237e482c80e71f6208cc2f585cb22d2243467687410336456c47d8953280a0d2412a8b470c921d745ed82d7177e279494742d78c7a2edc16b8e0520060f245014741a2d22aec00989f7177e4a3c839825506e219241a387410eba51bc5e4845b20f60ea44f2c61513ca02bc2078e14a0f7116c0cb91ff015e39241648ec4a0e7) (ReplayFast.packedGroup 6 0x13ac3bf4793815e371a31fc793241e166c31f4a038a5e306a4ffc20b27a107a60f881e91bbd278e97e8f2293bf001488e49cb9f1a4bf24bece1d015e3aaa477c8ef143d259637b826e8a5328145108529142d2586848845708a627ba47bc08f145523be51089d1060a277a476cec1015e38a2475c0070379237e51c808f132d22f63358ada914b160424b489fa13615bc65980e490d3372c0578e4c90bb30741478a2690af160c77c4817a4ca119a146c81705160a344f84855a34a49bc19e483397c20a3c4f441d1835a0744135894689bb031c26e481793120a3c56b47ed869628b23dfcb930cb11eae218842f014a22923cdc0af1ccd1e4e8d2920f10be2dac13746c78d8e1d7a3c6c55711b91e160bd86d182e6054a16cc27110be09bc39a872f0dee031416c46998dee09ca2f0c37914e1077624281dd0bc2015421b41c383862702348c0a111ed197e1a58a6c8cb731445f7465996220c6a325cbc517961a4460c45c5a6f240aa262c10b248105360a68147031112b6227845113290f7622b89e887ab49cc342865d2541090636b824086870f541a183dc892b004499744938cae45621efc5410a7e28ea1eed1411ed90f567c38f811ed10f4e4778e17092a38721cec35d06962f4a1cbc34b17ad0d1e1ae834b17b10d060cd834680fb310432f8341067e196c03e434782b6452c9aa4343893e124c7c14307974a0a9216bc85510d23dfc1678eda83f707640fd428986161e6a0fdc0f10e6e456a0f6d12b1c3610446d54185828a45a203bc0770bde17d40c2875b1b2e13b427984f50d7a07ec0f6911b223a2b0c6768009051243b4665862d0c8a237c1414289823a21740578303130907b60fd80770bea1af435b84f309da0a2411985ef0bd206146cb801304c20b5c322811f060e0d141b5892f158608d411d8ced073a426c93992df1baa1e341e481ed19890c1e03b85f50d6e004c6cb8185051207ec16b8645023e096c13084f30eb624bc5618371060e434410e890d01462282183c19b0b8a1af427687fb0f8e183c8e58d8301023eac500882c85af1d6c86a82919336096a0fdc0770bea1af42f781851a82446c0fd428980ee17d414493b105ad0a26183864500ee17d435e84f309da1d6c6cb80131a820a4445f870b05124c32148c6b70026047c2f785e90bea0d0c14887fa8687232400e8396860f01dc3ad903c83770e6c750418580ee17d41839139060e06ec13081851a8201dc2fa84f5037609841a486b70eb60d0c32483470872317c6f78c28868f17bc2f48013023e3cb2183cced121a01dc2fa84f309da17a4455875b060e434488e80091d42407c4338657068719144fb4307921a01dc2fa84f30bd222ac6cb90d11d420cb443390ed05570e6c37841bb80ee17d435b85e9115617bc6cb801305220c1c0dd82ab023e0d141b79298860f01dc2fa82d6855719147978d4c85230df4986418d861a0c0c5e1411d986a30dc4e58eaa81cf007418340d194ca0c2453c407781ce191c32280d1033601dc27584f108c216040c680db020204740a28b0518fe07260c48ccb010622a208ec01301a2039c03b8581031a040406f84eb08c24fbc0cd811c831b066c8b48154823b215c0ac407781a20724073801300ee038427b811d04ba05140a8846501f622840508c7f12a506160a88e90823b039c068807701c213dc10a81c9087204741a4836506d609546a08211158d047607381c901a201dc07084f7042a037c06d8f95033619143238439002609842e591390bd61a6408e851d028e06141488bbf251e2f2493981970af2208c3f6846501f622840408953086e06341d483d3055602bc62c418d985a02bc632411d8026056408e88c2830b039c068807701c213dc06f80db1f2a072413085cb0c8e191489c85eb0d32004c0a3846501f6228404089531a5e317c1fe8d28823b03ec232407781a2066c0e480e70c8a191c21c801322d22434676915b17221e14868895302a648940aa8cd90aae3eac1a4851d22661534960843725fa096c2e580dd223a03bc2f580771f5e192c08e928f1792065c2bc882b0faa489c13e88bd16d1047608e88ed14061eac0cb889e81bb001c0da8bf707cd03460738645039203741bd80d1230a0314323873f002606142f888631726088c39686130d360cdc10881b501ca42c450084bb25762e3a07bc75302ed037606881c901ce061410881b501ba118485884f10b02039400b80c31945037606881c901ce061410881b50bd617c4322864700260374858825d01ee13dc25d84c1108e06341b888c10e110636009837919124aec95f818c81ef42c42f585f10c8a004c27380e5018603146258371118203dc0098ca5108e34748998660831b33341a340f7831a16dc07b841f13fd06362d68b1521c611941ec935e81bb03440e48185042206d42f585f104aa063427b80dd09763e54423861122d64bf4044834307cd063607381850422072412a80d1036a17ac2f886450c8e004c27380e5002e030c0c683d512ca1a64932891c87ab004c4b0418d818617ac2f886450c8e004c4608b9512ca326a068c1c901ce061410881b50be21914009890d098a095432c8793230a08544318b9111661efc5c9819f09ee12b40c684cb1b8a03441ef801e831b1e4c10a80e71722067c00981850be2218c5c982110392131412a86450f7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x514278867b0eb247442aa86ab22ea3fa492583e108462802355c18b165616342118cad000e20ea33dd0c3160916ce9058b91031512566998154883306047e843d18a8a14ec5aa43818b3e166c24a932a86ab171c0c588c10cf505b687692bb24f902b60e0823503563c92000c74f149a36cc0008a450702291c3a78a4d1486366c056835502da0f421aac74f149a290c0008a4506aa05b61d5816c86ab1fac3fa89690002291404d8bc9149e290c6cd8419083a0f5c38c871f14960a2c51486af12d206543f788490fe21f541c08a470e9e29341c286ab28a60d24331835514a50006521896908a20e04523874f149a2f245278a4307361d7423084eb015a25a400083a11c2a4dc494d946085cb0b940e09264815b02b41c0c96909e2290c526845b0b6502b60568bc9149d05b62758a48815b25a45218067145202b42fa8a50815b291c4b4874f149a290c0338a2900c23684529875d1b6e292405684450d4a05b451f837b061a19a469287c282db29244b4874f149a290c13e8a3d1222289c5228461253502b62b38969032a1d3c526830106320c4c5288a3f0e9a03ac33480ad254e212c409816d10e20e0408b846f27d2292a6dbc74f09d629326d0c74f149a13ac3a78a4d1b4236ce27a8a509b432924a7f89688e9f15cc3a785b38b664d2c51446af8bea0c3452845b39792293c9018823108a1d4c4b4827d147a17d452885b3147e2cdc343830d0d5d366e22389688e9f293422a89688e931d243a78f3e8e932be43a48afa92eb0a84151801712e935ee7cd8f3b1f392eee7768bba98eb35ec9878c74809717540254d1f8e4e347a6c8c645034634926c1c5db23511a66222869926191b1636286470bfd359633294551f252e060c582eb0f8d08b6101820d00ed00b601681b2835b06b4077822c8a37037c06d81ad003e230c28d422d845e08b437b87a080b71af402d41bb83760cb2054c009002201d2026c04d0151249e4938b80991305ec64448f390aa23cc1f34c699c5e01fc6d7484fa4ca18e4634480ba1ee2cc22efc5df1015106e20d84e31c250e2e05c838a8edf15ac7c7818a87170e2c024876e80970994025884e9aaf1af46a64d4f8d7a34ba6a6c0bf25c5350e27a908c9a7327ec7344d378e4e1cbc3854b0f86562de20f4c1e9161d34d617b8ef123c1222644483c28cbf0d6c32f4d2f9f964b8a65dc421197534b621b8cbb810e32ec3794d298db2256a693cc7904b5347682b8e390792418a654cb271a3a32a41638dd5055a0f347ed4ca99b8632a415d83c71f893476a6d8d4699eb0d9c9964ced9a86437266cc7010df61bca436c86d1fce3e2415c8f2a8b7b16f488c4c199832062a31dc63b0549333638490070e21331635e85fe997714441f3407b8b3601ea341c5370d05138646384e0976f19545db4cb9944e215265ace39059e3732659cf11059e415a654cd4f1c0118ee31d8920994b13cc2ff4c9b81c22d3c25b938a969f12fc08a42a983121be41544531969e14c264cc123201225746564c898302034c34849d1844609620e1c9d10386264a641d3b91a723a7a63dcfb700f23aa262fc01d2891312e2228d9b0d1131160e69264986f1114344837d03152f367308ec514cb0b44724492194ca24825d2c01d1ce91a7e8da8c9104e118de34f86369527400415d8fc2951f3fc47204097812e52024bfc9790a7225fa546ce2d015e3b12349c00d0d2618da51dcbcd174a28ea501ca03151e2a4c2968a8c955b09ec4de4a1b84fa2ab250bca1b142e14b45104ba58a762bf2476c0af1c9102c605888ec943714e42908a1a961709a4585494383b6507215fcba512860b0c15f8f86986b020c7614b27964e3dba501c53b14052c5635e8b14985b428480242a9810a0aa260ec0131d7d2dd63918b74965b0d6459644c7898e513a60dc17b19310ee600983b89723182c5c8493b835e24ea121c725048525660d5895898331c94654494983562522608c7351949251696c894497df182c6d042b38e06311202dc5c700b5008e01182b28f130c343c44b758e5e34b25a6c75516e914c65aa8b4d0a6229325ecd3d916b12f5e1658685211504f65e5813d027638fa5e9d02d1d4d2f2e77a8fef02723a12058c0b3016236ba5e4c28f12d109de7a58276978b11141388688978726ac1478b50976f0a9415180cd22990d563ac854706a92ebe7c688fc972309b4a164b8586262e424a8c95108a611544d649519356115c5a849439eb60b1c81842cb85962e144a889431da9254616182c11dc10b2e4a882cb1eaa0b3c7694bab97564cc416182c71eb1072e0f981ca97574cc47a38f4e974b42647f74ba388d242341b94b85858a0afc1638f0487a70f4c89641d783ae017a247c48f1f812de637c82a0940715145014b6b9b5a01fc71347e794e240a2218c7e7086218d41e14b699b4a368c1688db296233f947944ad780a200ea0eed0a7067a0772565ce0f14f51eae21984850f552b1e9fb815492c346dc4b04a259ad228945804ac589b20dc2456c2a70cb114a60e788ac8a47148c29447bf8f7e0c6a558c00915074cac2d3932e94f3162c3af47c98f9210da197c2eb065e062a536c691086923e647c8f6494cb0de41504a61843a2592517d237298918fe8d2863e9433499450c8854945b086c9404a279b76028c05383be853f217c14f89649433) (ReplayFast.packedGroup 6 0x7461be81d089471c0c2514337881e40fa066c0cd066d09164528244898f176c5b1445789a62d1a1ebc651098d0cb622b844117b90a7636b94de84572e1c19685f502be3244a55415f84560a744b8814302be27d214ec22b04fa295c0a1815f171508ae5c3832d1bf21d7432484611612004c0af84d104fa08ac0478b7d17062e2c29783d705fa0a745b692130f02476a268cb87065a37e43ae8649087211840af8b09002626dc4fa89e705fa0a744ec84d10aee27b2268c191170e0cb46fc875d02be27d40098b0905fa0a744ec834f09a2151c27886ae89a3004c5c3832d1bf21d7446085f1227a325ca3a89c8853b17c41bc83670a162e544e8809282bf3244a558c9b053a27a427a866b065a2e1c29f875d06ba1d1c6fc913d061a13ac493868d254e234c425884302be204c41f84d10b6a1924a11862508de4b044f692bb13b10a7637384f509d60a7489e422b84fa08ac27a8b88845709f4584874d061a08ac5c5814319fa295c5b6808f023249142a084f116fd08ae5c3832d0d4a37e4186819504fa1d7411592cf16da1f4487788450d0e4f8a67ec3670a29326e64884f1295532461968b8719fa37e489e8c911a4227d42b98c9a9a4332441868b09170e2aec05f84390e4225c2648c30d16122e1c13e8c9117162aec05f84390e42295a67ecb870bea0cb267cc3031391326e89e94ab0332324418692cf11461f4c49388271f26139c4f44c9184fa0c341ae88a30c02249c2738b7e84570d4436786e7227a065413e830d0cce383429f8b7f09c60a72035c22b045e01ac45d4c8589e21192048c0910002023c4c04c3587ce30d41f04c8389b6289a5e5d26508c904f609e8bcb1d1e04dc77e4beda94a41fc5f648ff833623fa63fc01d1d6918d61308e0304b510be31a85db085d179e93285e7253530b60cd8c9a9847107c9604a298b9628a25e4c4f112c12e4e24088ca963f3cac7288b1f17233944795919308223ca25aac41f08c91a7634e807496570cb401c928d01523e541464b1f881e3c4a58ac2ad12212b1e56385450a7229d2563cf0317e12b0e2d3801317264ad41d982a694a7324c1164a5183020bec6484a4f910e1382526d1d300ed1c368298e350792417a336c6bd0cfd18ee64291e08bc31c94396873502b916ce69e872b0e661c342f041d583aa4132136c26d04b5020604085b287d714842968afc87ab04941ea833e823f04941bc801309ea13b4279811f01b6037c50086f70d220fac0a88d39185a122c8f285590eaa48bc336851b00aa365c31d43eb89ea004c08f80db024a0de450080df0d22119437b84f316ba042c084819b149a293c6cb88db1142020c1f54a4f8d1233e403b4a4d83360d948a54a4b944e4a6a49cc19b127129260cd9224823f066c91283790d6e004c22287fb023e339c85b46b580ee1a22339d04f20ae1274788466d8eb60de469086fb0cda19cc35a8d50948f382415d8df6871b0e349824a45990633f2521d1370b96336c4b94a3f8e4a0bac4904a3da47a20a217ed0c10459022e0458c8505f928a6101890893bf081438f49a58b8e359a4b9c5ff231201da4b4c20313be474a4adc20b223924467f382f51d0523a6280926e91cf172c105900a91bb021c4a048cd8eae42da3d2c31b2552434c3d24871803a2692424c7250cb11e862e386bd0972024c9b5415d8316068c925815c8f1b01dc23642b7856e3f2478044dd881e34fa246c48d06d61e3426e448d89920dac58f84dc817f0dac05f87a1091a1fd626987550bda17cc5a3448d86d6123405f8eb704c2082c106915a891b0dac3d087110e9e43fc58f848d02863f2c8b182610b9617dc2ed88148fe3036c9c147a18d7a12347e587a1162a23723d0c5571a5d1d3e3929408817f0dac3a080be8bf30c2c56140bfa676336c1b591391d6e1e14246819b22b61e8483686c90bf245e405f85d91159024e38086fb0e52024a26ecc9304c112360a184dd08ca4fac24646079bf22aea246c48d0f1a463c3a7860719b64cea3a7c14309ba119491f91d3000a447499d460786d601dc6c4881b25c613741b5814308ca168694e917089bb12341b588dd0aae463c99d822d0f0a13722aace1b03e23e7226ec36b091a18b446e8557231e4cec75284dd0b9617f42ed843726fe097226ec5cb0eae134c2fa88bf1b12256c6c891c10c0e01da246c48d09921372246c36b09a645c4460848c89bb0dac1309139045b082c11644b58b8e01ec2fe412182f60484473414382861af426e85550eb21c240a18013117d050e2aa8143096a1c441b5930d09ba155425a87590e12004c46044b589ba168425a855523a216343a784f109d6308c85484951bd1050e26e862f0eb20df40a1872909e24b8a3f7c5bf12e51d3e0098009002223fa13ccac702b5050e2aa871109ba0df48ba84750286474425a862f0b1a09e413945a98b92462226ec4b523a216343ac85550b52056c0aa88dd02461374408870924161d3a26ec4b50aaa23742d4884709ba1d3e8d286888e3f172448447198e221c3c03d85cf1119050e25a91d10b1a15541b581428d5f16942ce924b126d1aae384867b8daa1b4c4664143828605522d4c46723a112d686184b489bb1d64937910311d20da48a444b5a3a216343ac8555096a1c3c36a85a8896b15541b5844518fe13c433d87590d5642a426e84b48d57)) (q (ReplayFast.packedGroup 6 0x4f2a1f8c1ff036e06d411a43d780460fc21e3c1cd24b6087445c43b38046066c49f438b802e29821c1c255046d0e0629488d086ff02a4153437d88b608aa1bdc0230eae35721bcc0090532222a1a0c0230bd6004c3ab847508ad0cfe20f8a6e85d304b421b42dd9412303422f8c08856b4bf43e4429f83fe0e040de429786824d92127c62d25363e5a11dc3c921d508d610d829e846718b42638818842f086c19f817b147907be03880730251060e0e7896482fb471c1fc84111d7905d631793ae825b4fe423640238046463c096817506f62412096c02302ea33942e481ef06f20dec1be8319218612dc25e92eb09e208ac0968fcb0bee0a8c2ed846d164104b60ba81ef003a1ccc39e872b02fa1ce48718cc7025a16cc130853082eb008c0c18175042e33945a74217a5a6008a0f7d0c1004707bc011823b06f20df454c8c7483df008c11d81ef09ba31920f7c23b046614f41be8235261a079c1bc8c7525fa103c6838cd506fe0994786823d041e011c61e404580e201cc00f4023804608ec11a83790e7a1cac1be81ef188e103c10b930d0d12079c3248c7519aa4bf42e88d070f1e09943cc823d05ce01146c18d6a842f08ec1bc837d052d07be011823b042e07bc1278c3918e2103c65782c91b39093e62c82f51a3108ce1be930d045a1a2210bc2171bfd07be11a837b06fa07bc16e89d3045a286c4c242178416085a011cc5304760e241bd837d049e172c27d921f2236336c12a822d13a60ad41198303046a342c67d802318510ad611a931b18b10a5e12d92fd18e9093e1278c5304760a5c20782b51b3a0aec66a42b598a6346214bcc59189a0aec645424f847608d41bc873d06fa0f5c29e824f199e17443c787a31b26357c68192fd07fa35d2127c23b081a14f2011c297004508ce11a93131a31085e1bd8d7e8277160425c813b0d7a13da09dc4b90b02308c26a92c1084a136c09d895f084e204423689530e664ba49998707042e131403b42178212490209dccd9266904de2ee824e81b33c5409c8eb0817304e471a4095a5aa00249a1401999b6082c4ad9137219a00140048021046604dc1748e1b1d5200648728fb718f602bc04a87750f3202e47ec8a831f3a26dc51f40b9841644dc17480b920ae0af41c140b9841644dc1748ea9219a08cc66d8e1b0b960064057895b004204dc8728c7b012a1ddc3be8fb70706002400286bf02763f6405c80d9103619f206cc6bf0476386c11987030dfa343406c82170922474c3178d248033082c89b82e904760e0c09b895b0012433427d85cb203a0ecc1c5801905690ece659901c8717082c12e90cc856b0ad47ec42e999b60e2c6d883b305d24c542e042e999b6082c1c58db10766439461e8383026e256c0048007000a38e48958d87080638d471582bd1bf62a0c6f68fd705d2108ca3442e984164334174896b04160a2c51542e9829e0d947a182e916f10ece66d838b09f6384465a838b19b60e0c2e583b2803315549a1801902b60f1a1d9ce111b620ecc25c85c1881a38d21e3c21b0672352c52a43b38d7e4a2c15a8dfa8717256c004820b219a172c364838b25b21aec1e385552686006409d8d1f076617fa1e3c20b12b600141e3838b00122a0c87288ae878f239c4ad80050012082c1c58a830ff20e0c89b83c720663a7c2e08f992042129405781f128f90f1e10590cd04ba256c002800907162a0c89b83c70d8a34421e3c2cf07050e2e364820b0b964624364820b0b9606a45fb87be826f04dc1c1c4fb124d04de10590cd12b6008400491370b96336c47386c9078e04dc872876d226604ec8c4913719b60e2c6d88ea91cf639c475881f1136e0f241c1438b827238d482f870d1f7a3e947f181a500f207c4057838a8edb38e476790631a3a3efc057804923123e9c0f89361136d04de364820b17ee172c8c483c712b600240d4831b0f7e0dec09b43c78d92082c2e59189078e295c36286c912b6002410590cd0bfe206c498929d0eda086c45646c58d92256c004820b0b9606a42ff86c50c8a206c4538bf70bb20c6c32c8c97067221ba52bc3c7115f082c866825d0d92256c00485cb035217fc5fb90f10eda16d43df476d8b96256c10586c90bfe206c9d58bf711ce44dc66d81a9063608ac64b86470c2a0f3456e43c78d92239c4ad8009000a082c89b8cdb187a386c3b68e1f21ca0af46fd8a830b6a17fc45390f10ada08ac32383c71c551db68d08e108b2f191c3228cfe82774d0c1b38018826f04ec2aa9033026e3b3a2aac6bb0caa0064a4b93430e021bec0c588af1a19085e7ce8555008e0994034876d0f461e6410b85971be928fe473903893a3344496d8642936f01242ea81f11be904ee4db813b026e3b2a4dbce9f027240ba015c02b004a00cc6d546658cca26c22e0c5bb0b8240724aacad1051627a2493d0c11e22044c6e688e71e2a0f2436485cb04164624771820b03e226240578e4e914f082c91947d98a7600020f6c1ed0e1a38642078dae883323f43ec8955255a10640c5484386060a5416948138bba217a22bd0650be2024c22b47f1803a2d7c54d4781911a1c3a0c3c0830d220f92040c18701010f5e98883d6853b1d6414e46bb8e6a28fa359c0ed0fe1106639a84188d5f0e645dd465184d6229a312c055161516d63998b74848713cc12145778b8e1aca268c6bb229d) (q (ReplayFast.packedGroup 6 0x6ec1d183a1021a001c2ce817b07ce10dc222819b077e09dc278815f0b0206ec086817b024a07249c582450746001c1d0859d07ce0ad4860825a8377106c0af83bf08c2066c27884eb0b1609140dd8581039213d40a1815502f619fc45284290626006a214c4f101e2057c1df8461039236a43e7801a8837057c0cd84eb0b1609142c081c909ea05544a38b04877f057c0cd84f103921604122918f092a211a0ddc35f124e10a4233862f0375057e0e48229077e13c4928810302be13d464f85ff0f9e403458243bf848a07240cd815f09ea17fc5c28c9f09e2463c7e5827700262c1446b83e1186a403494d85cb0ec2254a122c1c9045315246bc41bb8e2e4c8c244415f877e1d749cb920704ee072427584f509e2050c8c9837b0d76206c243815f21d23a840dd82290489057e3ae90e902bd0efe3ae84f509e20dec9289397111e2fdc1f38b0486771fcc03b42778286106c2c084eb03360cec3fd85490b060efc13b842d085d09de278819b09d60cec3fd859b0742106c2c181430a92000c48285810efe0efc13b81c90ec21fcc52486b48677106c275877f0a92066c0a18583077e072427a817902f604944828053022a10c49bc894708561674189833a8863106c2c184eb028615240928905000a503458243bf877e0ef435c81252251106e0e4819b02aa106c2c584eb02860494093890509e200141d188b2883713ac278819b103a106c08683a3074205ec0918127000a16741f38430839313ac3a581c9028e18ec40e814711670cfc423463b8392051c3a5884702021d2c0e48147024e13d42758109021620742c580df0026230c0bd805f128e443c0fd88b308c2018a0e4c74b01be036c00987f90d2207242a485810c76228404189d68c77003c84141c9833613ac52b85a50b3a037c06d87f90dee004c348874b0216042408084f114b2119c2c580770c521e9c3128589039222840ac8fd50c76325439c4a598e96207252bc01301b6037c3fc81870e96211a4ddc5b304b503be00986f7043a03ba15ac33d05691f3e009807300e20eca3a5c0e116b903be0778188877f000c1df467787e211fa1cacea10bea38ca193c9bb064e0a2c55a4327864e29bc5cd43278bea0c9a1bdcdf90c910c9e4dd8327171a2dfc2238b9d0f9e2e643a581970afe20ac3ea8e3305162ad45d28df906f6244c5cf437b872a02fc1bd8a590d0e19da3e7cb9d09d62e5c34687cf173e050c33b8a588f9f26ec5ce84eb29fe2e5a38dc00322a10c9e1938b9916fe2e743e7871b06b22c323e7d22913751c6e38d835b14b11c6e05f8a56864f29bc5cd862d08c20c9c1ae8abb173d0c9e193830114de2e6c230862d173a26ec0ca94a10fa21f3c422883f15762e7c18084610eba479c28e9430864f29bc5cd862d0eba0c9c1ae835b173e050c52c4327937606545ce830d29421f343e087d1108a49d4a3a86ad0d0e1c6c3468b61284e062c5cb90dd173e1b6436b829302860c9c5b84a6f851e26ea530c6f9003d295e1ae8b9e9117062c36b888a94ab4d746064a4d8332460251fcd4d147b1d5c49140d981b2417a50dc24d027a0002505c44504e61a221c8cc8f07222c7c15cc2b912210e4615d83908173373405c8db0864f43d4193811914f928060c88000880736fc8d985a5085e4de421687f285d30ba4201840f1f450ba673884011cdd01ae2c092c126f20ba2011c02300d5106601184188b2f008c2cb45e18046178246ec02311b922ee01188ba82bb008c0ae40938046024a3d0c0230f410d56011835480b7008c02d49cd80462e02444c0231111213e011884e8a37008c28d495f804630624acc023161d1dbe011876e92a7008c687432f80460cba4a3c02319310aa601182a88927008c24948578046215a0a6c0230299227e011889e8b8b008c2e249418046381a49fc0232085249e0118dfc9247008c69244a38046128a0e4c02303912416011892285f3008c17c4577804615da46dc023199523160118f8a915f008c65646f980461be2456c0231e8522560118a0a8faf008c3eb460980461822448c0231df5222e0118f3c910b008c5f741658046059241dc023185d0ace01182b28ff7008c65b42438046090a3fcc02314011fce01189408fcb008c61047c98046254a3e3c023128d1e9e01188da8efb008c4ac40038046000a3bbc02311091dd601187c68edb008c41d476180461fca39fc0230f4d1cf60118d588197008c065435f80460d7a39dc0230ec11ce6011873e8e67008c39d46578046195a394c0230e511ae601186b88b13008c2c4456f804615ba395c0230fc915b6011856c8ad7008c2b544ff804613fa027c023009d11d60118474868b008c1a241a38046068a060c0230181062e011818a8313008c0c4470d80461d5c36b856c8d8b447489b800514991afe011826b11211aee40d936a8ba30b1c58f45c18302535a2d9c023117608c22aac00726b514f68808c1c8a5314f42fa85288a7b14a4011919b1b2e14f43618555062e1a5c00985ef0b664d5445b8895121a13443fd860f04e516ce01184450ad51556011820701520a9c39f89cd02fd14f68cd829b002614f445b85288a7b008c37084450ff514a685b8edd0d11137614589b0850313d414044c780461fea262c72d1189117e42a84648717001c1c5425986ca086c1f8825888af0d9410b44259856) (ReplayFast.packedGroup 6 0x4c320fcc14308d907d60fa8bf114ea150c5ef41f59dde101c5f2413b94a209cc09b407d80fa04ec42390c3218220441fc83fd1c9a398c1688ecc827701f42ed86450c8e211c2e490c32182204496b90bd231e30c405e9081000a12440f3915125be1184266801d02763ddc2088e5e8277004c28989370b7e06cc3c787ff027607d450b86eb02f907d6837906925ea3c6209dc0130a2624dc31e87ef0c0616dc2b5813b20de0aec7ef413b942e10440be82d11c8d032e2e387290b6d01f63238d83083e003c9f784db03f1016e26d833e805b032c016858103e900b602d81f5027601f40168563011e27bc1cd84b91409016e09d805b0ac607d40168a75073612e453f405b83ea0c7c2a6854f0196016c016431f827600b42b2856317d20e6c9d4429784c2000211fc10d213507e630483e483eb04ec03e840f092906769ab865526ca0a5c1b4811f0cfd032e065807c827700b4408807d0276356c3ef807d033a12240fa8cc103f208fc619888f063e1084a39431f8fbe223c4fc802d04a3171c32381a30ada17f211fc7df0ad2158c0fb80af131611844c941f980fa07d46608251033a12243ef802d0ad2158c0f389fd0f1e1d8c0fc8c330b8e17ac32286470e5202bc8b5825b135621844d141f98fbe07e46a283ad040e33ba0fcc41f00a610c20fac19d005a004c3ef822d0c8a191c39487a10b4a22aa0ced3010fbd04ee6aa84111ab501f6016807d189204ec2648c6c827701f4624876b005a321c2058c81027631cc0ce8c1f00520ed41e487e90ee6042c8738c6103ce07e48d78c4e833b4af403ec1f518da067403e84b9005907d603e84bd005901f6016807d1902321c205881118d901f6016807d19e231b203ec07d093631f43b58581005a194c64383f518ee12c42809309002e156426b8701115d01f603e8c6d03ea307c64383f518ee1dac2b285630b024b0460184230a121fca0fac1f518e61dac09d802c83eb01f4636876b0ac60f242c08bde80fb33c4016c02d03ea3124217807d05a2313a03ed0c100f907d6861807d805a31b403e802d033b321c2058c8080fb00b4636807d189200b46438033085e12941fa8c7703ea15942c08c2318e6067463e859522da200416883c90ece313c60f83ad251a31520cec5650ac612a42808c0280fb00b403e8c4f005a10bc163810b18c101f60168c8703ea10bc03e8c7d093211dc40083f50ece31dc0848c1f076a308c639407d805a321c259819d00fa0fd463b407d805a319c25981f50aca158c28088e90cde4a7c0b58c5700fa316c32b831f0b0e2f520fac76b005b00b4065c0cb0ec9067606393a48197103c3ef841123261e2a016c02d081e08fc05e823f03ea00b421780cb082235dc96e90c1194e0b4466440cb847e032c016842f218212348c7819d093a10442718cd105a232aa271c5670ac6153430b449d89ce463a0cec4e3053a430401685690ace06748508bfd0c3a096c59c419da37a159c3188461033a127450a8619142112762b3808f15161864544419d8a9240240ce9238891b15a42b285670ac612746098bfb08c23054506861b0c32023c5a48c17091a2a1224ec49d09c6463a24ec5650ac64bca11fc1f5019610bc01685bb0aca159c2b18d49093a146c6a9838f0c9a11dc40388010ed21ea43b385c308ca107c6a283ad19de1624937894f182634049548605047e166413185d30406077a2c4c1f51a92170c217802d0a36119420f84210846032c2088d55093a158c28485890a9642a453f808f140916262088d550ace158c2c4854d09ce185e543808f141d16266a9847710021d9c6a283ad19de1da4326838f0b76159c2b18561127a2ffc60592a90dda185c30e8d3b0b322d0c12a814f0ba609cc2c445c3805a10442c08d548a3700b428d84111aa9146e0fa8d49019615942b185010b0212a4601449d885e33041688ca1058e042c69141f587fa00b2065c491085e00b40af81f50b02119428d80cb1aa61274650802d0b02119424484230db61fe2065c5810aca158c24485010cde23a421185590ab60bd44fd8d0101962f540a7831f1a75146e207802c875b15a42b383ac83eb057c0fa802d081e3552244c3fd081e35221fbc5db280a066c0c441f5882200b60168d5b218632c421790c105a2335a016c02d1ada0fdc6be8c23092900b621781f5079230fc0898d310912363424c83f708ee35f440384870f2e10346ca858113f211b409684c70c8e15b400e802d19ae172c94b448983ea0f2461f842f081a36542c084a90a361294244451b8aca158c1fb8c030a0235f20fac02f085e0fdc8b68d7d1b1a07d424ac40d1b2912260848cb083eb15942b185810a022fa2016c5c303ea00b223cc4d5067d10be2178d9e8863119441a85870fc910be646842f19ba103c8608d60876b15a42b3804907920ed2217c71308f235841fa8d81086216fc2178d710816308c6cc4479991a463c8618491163e12243c787ff08f212ac6c7448994b610c66218c8d0862103c6b0448781062372218cc8d082227746cc442f803a00d42b4856703ee01241e481b326d20ed2174c2e91af50aa602c81d3055110ae7a4840f1ea510a62a5845e88374f147b643bf947e19fa13bc127021a066c9a88815048b0f0c216872a8393003c28d41bba0121fe20afc491231d04360cd84f104ee057c2c08245077e)))) (q (q (ReplayFast.packedGroup 6 0x41c08082030bea17c47fd82070026030c0c282ff067640dc00e8377063d0cee430935e863f0d042ae8531057d0bfe0bd842f003a074ca01418584c2096c4958185117604ca154c8c90a2604c46dc8e4a84870154154415f88ca18c42ad413d85fe04f412185eb02be130425c93a1074e004c35e866302b600745008df9108e121c7eb83f3103a317c32380cb0c121a1c3d684f12831090e12182ff827a08340af84b9074e1af414bc25b049b17ac2e3881d108e37e4323872922d5090e0af813d2742044c1219185012a0932121c5c70d7a057c260813d0bd612e41d38013052e3ff433887770c52090a14bc15f027a044c126c4c109720aac1bb413d8d7a171c40d867d0226171c35e93a1123e057c26084b90946336c5648081049a04f414b415f8d7a12d417f815f0026171c2f0875d00261af41aa864523cd0bfe0af875d0d7a16041bd415f8cda057c2f580130d7a171c3ab877706aa194c4e7881485f328f433f42998d7a216464f8fcb0f41080614794e2835f0a2c55e419d86b61fb20b6c017053208c20aec2eb05e60842096cf0f1e22104472140958caa04b41b382a70012032400b870705fe06740ae93f70e061bf404a816d0b9e06f411681af05e6078e4578846835f033c399416d82ba04b437e87030caa4fdc1b38095054e05b437c81af033a078a0d7c65506ce0a9c00b87fd11b20bcc12d889903ad05b632a812d06ce0a9c00b870705fe06740b687e3108d05b60ae812d06ce1954153801701921bf438193f7012a4d5c486816d03ae0bcc004870705fe06740d782010b9e09540458b8f103908061b381e38e0e4aba0b6c73529263414100825a812b19541538017139a1d84189809504b609b4a49412d81020db40b6815d0a5245842e3819d02ba19549fb87030dfa06bc34084f108ca04b423681d7192e0cbc30982f308460cea0b6c19d0e0e20720aec65527ee1c1c152801721da06746518655054a005c383816d1006067438186fd035e057433c86751162075c0f182f91e6a0f9c2d2824285f3136c17c41e3835e19540ae86791162075c401819d27ee1c1c38186fd02d63ce43b0858d04861fcc20a878c82d7108c423415d8caa0a9400b870702da06740d7881d0e0e1c0c37e884707ce05ac2ce815c837f0fec208906a833b19540ce82a7001224520cec655037e00241b385cd010206749b19204837f0d9c32a82a50a5219542e6819d897a1a020acc41503c102b617985e503c6004439f4081810205d405f8445216e23343248251015a155c04080e10dfa056a056c0ad033602fc04081bf02b206241b483f9017e02040ad844519b105660bd87850e0e0552056c175017e036c06f8101015a053437b930c815b02fc0ba80df033602040ce89fb06d2106468f909f02b2048c18f92a5274e1694056924a883302fc04083f9888a075a1b4c08102bf1c94396815e82af459c8b281570f9d00b601692cc85af00b441741d78e061bf40c541bf9d6e1c1c9c5417585ae02fc0408175037e408c155417582ea0b5c1b482ab0226066c0aa817b0102056c37e870306320c4c9c580bf002619c427384bd008623fc22286f305f2075c121417586d20b5c0ad808105560c64381817512450da60858368835b066c45d81ac86d30da404086fd0e0603841fc815f8e6a057a1fcc369028a020437e870301be0b5c070819d0336004c8f0818b0212254c2e3862f0c66226c3498fca86d30b5c04080e10d7a419469742d78102155c38086fb02be05d605f844482bf068c4914081817e05d404082d702be05441a0868882bf05d4344808105ae155c529815e868334dc3a7834082bf057c04085f505ae155c0ba918f18be2e94334822b07363d1216bc1750d12004c81b808082eb02040af81750e220aac0a280db01be1bdc3fc42ab833605549c5817b0f9e45a20fcc7550d5505d60fc923f03f20b5c21981750aae057c0a1908d05562eaa16bc54f26fe469444141f982ea02048a3844322e105d60a181f902ea20ec37f87050a9e050c23291a524ca215465c84df07f107e6382836906d6155c2a790e923f6220c0fc82ab9926275a0fcc14302a22e8c0afc143021612340af836b06d20aac16b81f923f6106438286ff211a11144e68f1688330b5c0af836906d607e48fd82ab091a042c040814326ee066c0aa817b27e609cc0e68959211a122216bc2ab02be0dac34441f983f20aae3ab815f06d20dac1a4848d02160c04040814305ae1cb439a91751262273428e8557029e08148c7846524ca10647298ba50556202a16bc15f06d602040098445107640da0afc0811a6e1d3c1a0810b02861234130815b0aae1e14779843105ae11a45b78689050e282c334815f13a2215216bc261003a254416b449589ce4b7a246c20b010112262368f1688ef11a44cd443186320202217c0df07650a26144852906160c0c54b431fa16e46d49864081863e042c18f80bf010234dc3a793b1119a062c36986d926aa422a040c0bf119a02fc18f815122ea020406d80df0d3102060a280810ff110868c487be880f462432c431f803a0c7a1fcc269115a1c2218fc0bf216e111418f83490026050c1fc83fd917e131a1fcd0b7119a40f421c83b505124f821dac9ab05162a921d6c45524050c7e0cd8d37063e1e141398eb70e9e02fc8d188bb045e11d485b431f817e) (ReplayFast.packedGroup 6 0xec48834165804a1dcc034415f80fa08b49dd40b380fa08b44ed807d00e612e4688807d00e612ec05982d11e163c442048e42817b37041688e1c816701f403984b90976124402681e7016602f40af840f14ca34420afcf1f05a241e205ec01d1f9e10041e68dcd05a238e2059c07d045a276a058d04b20760f2c70e4073816216042fa8072816301f42fa85eb016211943038465126213dc2b08559266a1f242e0850113ad02c605985f509ee17c42f580130c5a02c432381850316059426d815f0c6205d42ac40b38be217ac00988c911821562058c62d09ee24c494e90d507761d5c2b0855904ee13542808818811702cc476407f9cca393c1688ece80fb430c02685f10bd6004c17e90bd017a464c4089081206e02c4045807f02fa01f415481ef037e0aa40f7822707f610447bc82d11e350aa612d8e53136214e42a2852d1356000411489a8844f0e3c5c88873017604e420883fb20e246f4831804903de3efc03c838c83df004c850926f10c223240f7407d83ce013486182fd217a02f4408808b00fe05f405886450c8e464c00490810be217d42f582271d9e01f485e800905fa17c42f581e7044e2e444398e671d6616fc0248cbf280d089e15482271c750aa6168801d055101fe5b4807f082238c20bec08b0162191432390c3009a0bf484088110be217ac0f3817d1722007417f80af1c750bfe05782a9802618f472786eb0fde0aec30182a91c7905f605886450c8e20448c990bd0012430c02682fd017a17d40f382ff10e61e6c0578ecf00fa16fc1628eb3280e05f4671878f040a1e6473989b71cfa49bc95d89ca85ff0b440578227859e3964164887f1cae248419787388117463c27882fd017a464c40890bd009a31a4861808b238e21a416880af1cc5022e05882fd2326007432286470872004c4089037217a00248c790c3009a17c42fa85eb044e022c85e80090026096c18e856b05fe05742db860f03150c7613090c30692004c9f08301251e30b48b48ac50495089e00e8a1f144226ac3338b110ad63c82058c8112326463c85e800521860bf42fa80b1044e0dec3ae8bdb26f9089e05e919310224a7400990370bea089c03981ee844f430c8c780bd2326204485e8005000e02c40099037009a17d403982fd17b61ed411388a92142443c12d83d10001089e1e28f568163004c81b82fd009a17c42fa85eb0c5a2184058822709ce12548e488d70465089e5018b9302f6125421a41ef942e4e440e9c97f0a76151451040b190c202c40e98a1f14424df43338ecd081241f20e9d19910561f549be844d13e6244c4fa408b935e26ac3c489b0809b339402685f1027a0834045825b253a24c410385eb13ae207447489cb22d6388c33041a1a4de211a045c04d1262081c0e2804d027a083c10685f50212022c1658349003a0dec0d0875d135e24cc4ce89ab28ea15d487b41a18342168c59a844708b62cfc4308b5283432c64223845b16362184591408b8212013409e820f041a0dca039c75d06f50136087810900e201cc0d0813d040e083c10685f10026074c826918503de43c40458487009a29820f7d185044e07bc1b782ca83df02041b6834083a700740d085f52806074a0d0c20d04b617ac2f886470c8a040c0f7831f00e601c4009810f1176007c103820f042a0c74084820d04c20cd42db83b90446183c0d0818b09b6135c069817b056a119219ac6450c8e004c32b856b0e7a034c35988c106690c7e58b873b22d50c76672820d10c2349a0f7c1090c8a191c672813d040e08342f885eb03de0c7c18e825b22d604bc9dd41ef8206043c084807100e6004c2d686570ad6096c45d801f01a605ec0f790d104610c7e10686470be217d42f580130b6e221412d431d99ca081c107820d0be217ac0e2869b04b645ac22541a1802617ac2f886470ad616dc4908775060e005c0d08223009a304217fce230e7d074e1078ce5154610e410385f5003a17c403982ff18be506418e81d3063d0136211804c863f00740098847011614745978387264d0c7647e844a85ff083c1038ce515462f2a154c56b0b6d074e106825b040e43c4243820f0bea37e46728e9113ee27e496085810872191c0c584230d0e0074009807300e2040c1d98c5f283228049f6418589ee135c32b87770a06062a097c2c50ba102867b98f6b07923792037c2070bea17c47fd82032186028440e86450c8e10e4009846509d604342788493025e16f481b801d108e4284748825b000206141a1854103a60f4c037884c83a71504745839b011e53f433289ae830b00745d281cd163902862fa862d0142130409793c90c9104be2fa86471245028686185f50be23fec0978e9101420c7417f40a19d220404050817b029a0cea050c10700261fe43d380a111420cec748412f90c218b410185f10bea17ac009818505fe05ec097831d206e0c7c3bf84f7086e12bc44e81cf03a60aa47639402863f004c2fa82ff063a05ec2f585f1119218b4861831f07b2231c744881c863f10dc26a8512863b05ec09388610c5a12ec772850909ee0d044f2883a85ff004c2f585f11192218431681070bea1fe43d3831d0142029c45081e509ee1a840c587571dca232428b8483119506164308107218617d42f88ffb0bd6004c0c287f90f4e0c7405080a71142079427b833b19da0914423418590c2)) (q (ReplayFast.packedGroup 6 0x3f5a0c2c0130b3616940ea4175934a009445540a186560e42048c40f1c7d00ce0488033216e4c342228bf7014216a42e491e9208a17f2050c44500264c3485b8175006623340488bf7030a06cc0504185819609442ee86d923d102860ba8033119a4c340df8175030a024401988cd01024c349609265234a0774853900f232e49bc8a48429000a0044472832b01ca0c6c050418582ea42dc0488033119a02049868013088a06142d481db17ee032c0d981df258207b436b886519e6062a0f6c55b09ce32e20efd0b702ea00cc04881850b52111400988cd261a2fdc0ed80cb036606fe38486d708ca211c20f8854836711842c0829d05a906160488bf7216e4c34932817500662334009844523d21b6431b80cb25821c22048c033216e004c22283fc806742dc048930d002611140c2875b0bde17a4263869f098a183c01941858a5202460df801d030a2aa4555801d1302065404881b3076902462488175003a0434048918f0fe222d400041b3952a3e4a0c2c18506220a2c0d9801d03be0ed40f793de83bf061418881b3167606fe00e828918fe05d421c801d03be2aa455581ed037e00020f6c01d1556139c0f68aa083bf31fc00e818503660a2c0ef84e7134d077e00e81df03df1a3400e810d00022804a6041ed821a077e45183b4837f34ac27883b48367007426e4185851616e20bad0b702ea40f43ae801d208e1fc20bac1750d9205d418090b7207a23343ae8185003a0a2c26e83b5135e06643588d65134e139c4384185803a26040ca8aa902ea0c0485b8aa5030a25bc90184e70692208c63f88451aca1ab455586630b4106164c08aa9154a2a840ca86b082eb42dc986869502ea03f494d8ce517ee05f6447894c82eb05d485b903d0eba23349868695003a2a3c5548aab167a2a920bad0b7261a1a549c985cb02cb44bc4b9415f921a430c03b413982f634b2096c13700220a9a073c0e7025e36f2073cdd7271e36d206cc8f303b902c605883cd1c4102f62d7892d132502ee245821521d902e68d685c70eae21da059d1d50b4e0dfa050c0e7072101fe43d809c80fb28a44cf825a80e7065498c406f8a722bc2034c35d15b5016e21b833d1ba1013624b85f8806b077c268894a806721e4117403187723ae2016c3711c460dda015c18b119222ba012c01d005a17d4018802d006600ac012807d045a01342fa85eb03ce004c40e824d108e37e4323825b0196182402d859709221abc0408001006a036405c83c91f9e187c73240358816103c0398e62806337e4037402d803a00ac012807d045a00b4018803500d2102c1ff8b411ee62d547be40698752013403e822d005600b401885bd03ce01a201ac04d00fa08b4015802d006216f40f38035075201a62058f891bca028424f80290fb500d603e88610eba00ac012822d0be217ac2058b41006a3dca018c02d006100d603483bc806301f411680251f0a00ac2078e62805b00ac012807d009a079c01683f50066102c01a840f080201fc01880b305a23c645aa8f1c816741bc5aa90768063103c7e7840b006101fe01581e71f9e009403e804d0bd6218427583bd006101a626d9151001e1f5a01ac02b0bea013403e8025005a00cc1cd8401092e12440f3840b10720fd43ca8771006a004c81b8be31c6e41bc83b90e708f24182018ceaf079207b2016c07d045a0094016806900623c9a034c02d005610340198e4e805b00ac03e802501aa08b4016840d00fd00b6168907c805702cc034807d045a00ac01684111cb60b44755402d80fa08b4015802500d23da41689054805701f4012881d0c8e211c2fa8df9016601a4026802b003a08b42f581e7002618f4331824d0196096c30186090d0e02ec7b48ea717a63ed43f789fd135e08e43c787430d4e099c3d18841005a086205dc5eb0bea37e4009807d004a207432380cb0c0602cc034804d0056007411681e70c7a104472d87ef0dce165a059c01d00d20354012807d045a01342f885f50bd6004c8298e1b1d5237e442380af0272207432380b3010240dc14b800081670aa48b5865703dd01ce009863d0dce3ff430187ee80df17d417c4069804a01f4116803100fa00940964033804a01f4116803180de0102012c07d045a01340f38073097612e42de80b3004a02ec0188dc1003a009c0d987950ee2309c7218c23015e4ce47834031803a01f403984b90066190c05d807d00e612e401981e701660094026822d097600c42de81b3017a1e543b88c2320760124018897d00d102ee01281e700e612ec05980bb003a12447e7804d02be308c675840f1bb6368a0afc07300fa12ec61380bb80e612e403e80330c8601340398491097202cc01281e700fa00747e78033184634742078c3a80670b44012c0b300fa08b403984b90b7a12ec248804d03ce057c611802500663b646da802902e900ce026807d045a01cc059815f004a308c25c85bd095212440f3803302ca02ec7b88de102eb0f243ed40bb984616040ba80ba82cb00cc20d8de71eea0e7c3f0877326cd02ee05d846508fa0b7c27c84cd1972059411541758066308c2de87690fba0e7c0b2c0a1081e39741e48da4804b308c00e84b90b7a12a425d849103ce376476b8f671eda3d8401280bb0092396c057817502ca201a0bace5b0c9a0e3c7b5847d08f613e4937825b1e66268443a860500f2) (q (ReplayFast.packedGroup 6 0x3ea20acc81d1b06211a071c2ed04d2062201fd0a1108d00de01288488017042c005823b071e00f401b803f00120014071815900ee0bcc8e9887b1282206c790415981c6002c1c7803d001205fc79040e3806e038c005823b007a00fc86e8159051a018c51385ff1952250c0ba41598476466c071823b21ba00fc01b80770efe002c0038bf7049e2532071c00b04760e3c01e800501be038c078824b079643748c282fb0e4a1cb439a81590bfe3d0451f87091f4213da1e5c38f007a388c125800b10364d52125c23b2336092c3ad83cb0c8a24fa1e5c38f007a388a125c23b00160e3c0318a2d233605fc9aa42238c22275a005c037007a009406f823b042207341c7800704c2096c8e583cb0016027417f86350ebe062c34380e3210e28bc50e8e330cce14d4526400b871e00f412d8261006e08442ee823b0016092c3058223068a0dc2125c037007a17cc11d838f04220734003800b0942092a1e5c03d071e08ec01b8007007e13d410881cd045600942ee837b05fe18d425090dd0efe421c5178667073f370c11c841a847708ec06f838f007a00dc002810b0422177401281e5073e3d021d3c46d10390cbe11c8dd5015e1e6c194c2b11ca908ee08583cb000a08ec853806324ca454211dc3a707960e3c01e825b006e00fc0048005201e3504031821b054208ec2608d56847716f4194832f130e261414a8f3704763f121d3c3cb071e00f412d82611592037c27a8063074e3cc21e5c037007e0014085900f00ed0e9e0028037007a0e9c01f839f08ee403c93243a780c64bb4108439f800a00dc01e82110bba07941c780e3073e17cc12d81d1843e07421cfc0050bba07941c7803d007e096c134839f05fe34bc1d3803f08da275c40e83c5a6f21fe21d3c29d14310e7e233899a871f038c1c743458d2e17cc1a2438f82160e3c01b803d006608442ee8025088a00fc00580070d122dbc0ba83a70be60e7c26391a5123a2c121d3c033006e00f40128b3304221a240e685dd003a00fc002828709d6500c1e18d62871f00dc01e8033042217741d38175071d0e9e0198037007a00945b78689042200fc0058007074e19a414343a78bba00cc01284450be60e7c26391a511922234235855910390e3e01b803d006608440128689039a0e3c01980250d12111401b803f0016001c59983a7073e469431f846b01610e9e0198025074e2dbc00e82870d1e037c8c18000877f1cb464a893f05f50ef6019821b045500ae3ad80250152042435e84ed0d6e13cc364802b0c8a236c012894119ca466c66d86f1072204bc41885f880571adc01284ed111e33942f785e90eb6004c01586490c522532015c62d005608ca1ddc2391a8d0ee66668376876b18bc315862d1c4a51ca1d9c62f0c5a4c8a1d8d01120010e36019838d06320a1a1c6c3b107660e321c7c01d071e26721d8c3a706020ec41ae907f03321f4c4138f9309ce2dba1d9c01d0e9a0e9c1808081000228044a8857f0e2a20aa1d8c3a7003a228c4d3828f16950e9e00e8bc28743306c21e439f843249fc263438f851e2c921c6c01d17b10e1e33386ac86ff04f4662437b8b8e08b202bc4a909aa374c28292e100ae1fe20f4c1e90d9216a21b4c5cb06ab176c116434381e24efa1a0c9f3051e2fca19ec4f512c10cee33f866b163d0b0616182c1163d0cd601b80e4854b177411640ed8bba05d407690c51a26080c080839081db03c407682a50cba167c68982070406009486285dd06760cd42fb433b81e203b4150817902e2254c012821b234a03c407682a50b3e06040b88f390bee040427a8ba2866b1114263423b803a0e4411d90c315250cbe19487c3015e39fc15d8e568653291c6eb431f8bba06ac2bb83be863b05140a5818885ff16942ce822c816302c482e42df8ede1b8c39c424984260ca20e1d1290ad902962e483a525ae42d486083a1000e002c0e180a5004a093401986450c8e0bf4012826104b60b7c17f918904910bfe2f484ef1192117a17ec4c705f315b411642dfa396131c48c40a58b920e8405284ef08d90aa63aa886483a71b0c35b802a814b02940e1c5c9216a001c86086c91ff6070c40b846d03a60aa412d91cb0b161cca154c6c90b923fec0e188170d11074e0e186c90b923fec40b90c104c21a220e1c0252182070c130803283871724364822d0c8e15b485a80090b6a00942e4822d0bb2101a052d0c10b924b5c5bd4067a31e019c2788bda80cf2f2425b84bf095612f4126862d0fee4a6c21a817b014a0aa4318848102f6145c39690cf257605cc0aa8013049a339485e802523a622dc004886f14e2074c634825100ce0b5422683cb03863e7a16ac9f313ea27bc8fb897080cf019c22a879c855309345e4862d086a206480685a50b3a183414bc4c70459074e563845103a509de25b919f01021562037c3eb00de2bda133d19115fa14fc572424d849a463a128cff51f2109362e485db217a08b400284e525bd08e61638b14845b17f401285f6844f4a6c4f1421999ce131a10ac77f042107be87188470dae49ba0f6c3e7108d077e01c826083b713cc276915483ab3924785840f1e3d06fe0ea83a7037d07564ee809121820b447a88e5708223d4a0dfd19320263a4c2089014812306fc04891931ded02460488efe821f4c2c081810f0b8a0cf20dfce3f1dfa104477f41b38716) (ReplayFast.packedGroup 6 0x926130837881bb1b241bc80dd0bce092206ec0dd0d920de42ee8249914e098206ed0d102f60de41c590e9241a4a7405c8fd717b609246b9851914061f9a05cc3791b12009440d80b905fe1d5c04080dd0a16373c388826112b6239c0038429248d03761bc8d89004a206c05c80a50c8a0bfc009837b01261c34130895b01ba211a05cc01301721682124c0a3013e05ec735422186ae4b42018d25b043a00c20ebc29f000a2ac2039c03304420c4c344803304420734222827503020bdc0eb8b51135a065492c872d0d0e496c930824916ae0c344698b5902860acc8b0937300e509260eb8dea84432c940eb8b5104420c246f8422183ae2d44110800103222c9427884eb09ea2d145ab864b193a2d643ac82490cd24c62124c349069a1b6461b870b0c9e224a110c1d7021a2d420ebc1d7061a0c0c5ab85291649075e0eb87d9010214e45ac41d7a1ee4ed487b80810565072612d80328377351c1dd8f4c830f010c644414d872209241638328828b0adc247406f828a02040a2806f021a099a037c145021a0514238806e828b05340a283df14621514575414d828a13c451d4145830e05140a6865b03760d2463786d70a822b94467851d055200ec774874d070a1f444228b070eae330c871818b0cc61a1c35441bb830e051428e865b13261b5c6a5828f15f1061e0a685410a5e061c278898d09ea13ac01d8ae10d1a0a1454f8cfd033a0a74186866300e5061e2788ae2829b053451885271466051451a851509460a720bcc811053905360a284f11469051628e8c510a6613cc36b81450eae438c33c82f8828b329429940ef80be23ea070c6bd02ea30ac2ec85d703ad037e346807281b724a4937405f81b6017c12d817881b7017c0bc80db01be066c07080ef028a0982070c14d0442038406f8187217216740e48230830f088492b414d80be33a40bc405f844205e402f80db01be066c0de859d030e04040a6418780be037c0de859d226e036c0098847030e06ea0a6c151029a097437b85b28443042c110817906ca049406d80df03361bdc2618851120e1b74183422182f20d9412e817906ca049402f80db0336004c11088a109fe1e9c0318077226e09820d6d27710c505e602f8032828f09f4193405f857e004c0a3819b01b6017c27f80df0d221c6c01286f7035a020407083a3068d051e15f814700be066c00980db01be1a4438d80250dee06040d68179010203841d188bb04ae0d1e6a78a2f1c6608ac1a1c66b0161095e1068256857f017c3fc414782a2051a0d6c025072505e6012810d08da051c0a880db01c2020406f83a3004a04342ac8a45165a34e4620811f1f960bfc1a181ac828f038406f83a3004a048608683a680bf020402f810d004a05ec0bc87cf028a038409380df0746051c090852308da258a090ce9d2035017e08480df0242004c4618127024a05140a3817b004a03840868347073a017c28f8535072d017e0858d4f0202042415f8a290b96017c11684ed144e0d745174359803e073c46842b386b60d6400041658b96408c0b240238d92008c1bc82b314ba0e6c04083ab0b02162c66643ab88d64994344439b86f24c04364802306f20acc53c83b90727043423642b385661092011c02306f30094019402387261b247e591ad088a0de43648fcb0bfe408c17f8113071a16342c5802307360ce461b815d09d6224a1cdd023021614321c9c3930e2216041c643938d923f2c52e84d305fe171c14c8689088a0e34916853c86f329745e240678872019a056c7250159093e012824e830700140c1432d88a20cb2090c17902410ade16082b6855319d41544017802e0de20c2c31303090e3e2cd8ac2835306a438c40938b8e024a090c12302410dbe3048cba86af03c469a404b803a012a1a7c28b155907ee0d581fa81430284165432985620b247684249963e24441578390832746cc3bf807682e305c40c088c4812f0e4c11c83291ccd00ee5b9803b15f6025c0868a38812f265c00e8aa9012e2c0c8f9862f032600ec57d84f106dd064e42d827304922b3a04bc135132e00ec57d88df012e064c56f809b069e15442a38ae915ea104c1cd8ad8869f2b640c98adf026a237c01d8afb09e22ba4275854115de4fbc1d58eae8327265c01d8afb08c248fc55e4097932e00ec57d844110c22b7a01dc033007628e404b8acf0232064c58183570e8a52044cb4097a3e6064c5818745007628e446a821b15fe0d844cb91a5236a2b7c0b981810146027c2248d2b06020dbc44e811500c2025a0c9cb73007628e44cb8753069e064c0198753132e00ec51c86d906ce352c2a5835b15ea06be08d9480832700ec51c8ae90a6e00cc4cb8193233220843c1945d159e06bc317886a869f2b3c1a783ee807700cc01d8b7283fb14e48ae403b8796020458188d5071e265c0d7862f07a216c40cd8ac9250a03c439b915b00764894567403b80c216c44cb819708ba20943bc8821107e207c3e085390e8a15cc36781fd080a1bd48fc87f3059202d4053840f0076119478543d186ba2c0a1e5c455132d0e3e4cb819701022c0c3a284550a7215f441587d506024b3a1b7cae906de2b641cd88df231e1b9c33f866b1d550dbe08680a70c5e119417f918f2376275a1b6c4f124a10bce1b7808106d90bb616482c71dbd092e23a8634807f00fc12d423b83ce))))) (q (q (q (ReplayFast.packedGroup 6 0x10cc31c863f0112029c0d5800b028e0d6204ec07d0efe032c102800d25ce03e4276836721ba434c350800d1f964d5404e883b092e132c71940f99452098203ec00d145209840ce807d0196081c0068a29040a17740d58367034605cc0c080f918ba0d1207cc00d01f1068e1b380cb040a081c058800d14522c9c0d581a301f33f2c07c41a383f20b1c16880910976002c083876c833b01f40658207001a28a410285dd03ca00441308367054232a203ec00d253628a403e819d133609ca0cec26904b501f6006929b00f9051e08380c08197003414c800d01960adc3bf40cb801a17fc3aa85fb0bba28a40d593d10d6e06740028011028e34dc5a680cb14da1b6444a8136828f00349e8817f1452051a0cec00d145205fc9e891d30196051e1b380f981622c9c65482c705a24d5404840cb801a4f4405f8d37046e21aca3b819d089e2a3a006c0cb004a1774049800d06f248fc8ea8485028e46242e5881b229e474c07c80110a160a9c3dc880c828f0094065809306f248fc8e9800f229e1a5c4b4824a801b004c006837b0c52051a0bec5dd004a284a09ec13d102201da0a3c013117e068a09fd379201a1d82065c0cb0d920094049875721aa192431588a7045a172414880328197024c00987570c9218a4315800d26ee032c015919300ed032e3248629253a435401282f90b9205f403b400d801a0dea049c13f014a026417f864500261d5c01280930946032c1bc870d0342097209fc13f028e009401980250132290c0528077111e0bfc31a926503bb4b0401f4147827e029404c82ff0c8a0094011850b063603c4088814704b6272c2d99265160a11920a3c2ff004a44744538009071d04fe1bc8099004a46242e585dd02ea0294322850b04b6098409f80ad107607ba09fc099004a46242e5826104b617740ba80a505fe191409f81ef1076051c211841f26f21fcc3fc882c828f077402d86a10efd04fe63c84648133191400983fc80c3006c03082e5013213b4600409981320c9c13e8a068133026460384cd00c20b945038edd17822f845138a9d06ea2fe204cc06109ea0b92030c355181a051c3e9882701320d5460681470fa61e1c3e888450e9a0d34600813f1502281c9538a5506b6018428e854706ad0d5609f8a8106b6281c5f084f5099e301a1a6c4ed181a051c3e988270e9a0d541a64357a2e630121aaca0725622f820a3c74d027e2384540413f940e0d540408c0f032a1d1c086813f180e14742be882b0faa4b3c0a384ed05c9051e50381950102303c3a3810d180e0d5409f851d0afa20ac3ea8147288e045a0a3c10d180e2f846008a0706ae2f0454e8bf90f62051a1abc10d09ee3b74719413f940e0434603805f08aa02d46028521003604fc68a8301055504fe040835d181d02d602f8d788133301c1d68a0680c3281c0868a81011e2dbc3ac819f0b2210e4503835704fa0c9c27a8c0d09d63004346828b022e0434540819505ca0e1498c87d10fa6198c3dd87870ef61c4404c8367016a2f440308119286a04fc5e080d517090b961868c0c8133281c0b4809b01322fe45e0818d05c90d5e3a9874d180e13d46064355940e11445f040998132026c1938c4517f10d362758c06868f017c8ad433b80be4d9219ad3d3179a0b443c9432994821b6468d43118dce0cea184c5c906a90c1e18080e7025e106c1648ed907923b5a122c3671051000e001824485ef05ec90e42bf804a0a6210ad37104290a6614c89170532339415f848716090afe14c84f505fe0424103820d0226339417b92650d12128431a82be85ef119c4a642bf9f9646b40a6429f84b62f1214cc29f19ca0834236881d12c2083c009810905320dca14fd0db053d0ade27685fe853f11b467289d70bf6223c1f2929b00c50a6e02f833482a722f4568411785362b9c08b8a37021a2be40a98af3132a0a7c58086cd056e00ec1ae88f0856f045c51b811f159a054c5798995021a2be40cb829b15ce27549ba84ed15d90a7e08b829e82a7045c51b805f0336049c0a9829b15ce045c51b810d15f202045808535132a065c1a4803300c64e6456686cf0ddd045e15f8aed022e00ec346829b15ce26540c7866906b60c3498c411785ee0a6c57382bf15da13d457c8135022e2c0427e82b715e611bc9ca411785ee0a6c57384f515f214dc4ca818f233200741ad8821154e1e0c0319127022e4ada17bc29b15ce13d457c8537159a035c13342bf89d60afa16fc74d061a491215fc29b15ce2be429b84ed075e00ea15bc8e31012129a14dc4f300760a6c58084f115f2228c2738aec85670d6c913429b853613c457c89d501021c8451b429f810228da14dc30d09e600ea142ca0906222632133d195221a46620ecc005001e076445c4201840242ea12bd09716ee09f44f040cd804a1214127408b86f2098404582ff002600942e584208117009440d83790492256c04588a700121d742b6891b054d02e62d6829b0461022e364895b0012009406e89690b9644dc27d8cdb01720de400982ff1036229c33e85d90bb6095c18d87bf10de0974066924101162b2c11b83bc81170ef40588237059e534c0458dc684af229c2ec82ff12b6001c01289690b960de4323825d05f208c419c865881bb02e41bc8013004a18bc36480dd0c8e0bfc124895b0b96229c0048ffb05f2176412e82df0f7d) (ReplayFast.packedGroup 6 0x2ae146822b0156073423940ab93e208ac5998225023606d45de8295015604640ae422586920d2c10b8bce815702ac0aec05f14ed02ae4f8811b036a2ef418180d5032a13b45f39435250e1ef4055855281d30a5408c835b06060a340f3822b04c60d04a3f868f2942490c3e887cd05c61eec3e080e905c208f419140c985260a3c3d78bbd28fe0d04115801321da0d6c470811b0fa206d415182a10f760464a1a85a70b5a167c00880c904522f9c1e084e08263004c0e68313166e461401882bf02b9046e599828d051e0654115821b044a051c11c8903177a046c5f58131027a4adc1498bf506061d1c1c287d10f76498c125411b844a051c11c8b33051e0654115811b04e6085c1b38bf50e8e1b341b184f3106509ce112814702360a3c1468b330456086c11c8903177a49545ee809b032a0a4c181826da50e092e2768be6844b0a3c1158b3324aa2f741b284c32732089437083e917d6119c196902484730d041158b3304360a3414781950472496c5de8e0b17ea21ac36c83670e4e09145db870a847304d4599828d045619dc1f88f40831f0c4c146416981020094599822b0cee197c180814704c6079c18c8341031e27244f8874d13b21a3c14a8191070a046411487d10fa61e4417189e70f761f2c38e816901d61a2c1db843f083908a693291a50382084c3e2868a831f00940408147166608ac33b81b5031e0c0418c83410cbe0a3ca508bbd0fa21f3414a87bb0f821a2c19181c1042609c4137820b04d906d61478bce806306d40db81cd0061088e4e489f313b20c144fa41f7a35602420f7ce611efa10447bd41e99f76103c73c41d18b4e177488a41ab87c20f8c2ce88ea834f0d9c694416d82da3c820d1c22906e10676861800e8277172415241378b9208b2070cf4106ed02e600790c10097079c007804b19ca003a025c1e9151d009e005893a801f009c0078f65058e0672013cff90196412c0078f6502160b44785400f801e068c4738ff8801f04ec0708063001e044c70a80cb20960384013810b1e16012c1688f64801f03847fc800f06fe042482582c91e15003e03b80e10276474c0078931026e009c05c859d0b96128205cc07701c204ec8e9800f000a24c409b914f0bba004c01380b90b6e25a405f40b981c204ec05c911d03910386070820b1ff2068e065904b05920b0c1588f0b20323f4c062943d1039038609d802713ae096c05f82610112128407088f882e7131c17f413b827605cc10581730346044c70a41a3827605cc013804b8196412c27d8f0b1d46412415e82cf1fa640640eb825500963eca0b9c13b02e63fe489c8f0b05920676065904a82e704ec131903503ce080c1068f9b1c2a011c173879f0ee23a8c8898cbc82774a6c14880278342009c0198207039e08147fc82031eca111409d8273013e2434005893b019608e209dc027006607341028ff904063d9400e94030d7e0b1c82540278066079c222801d1f3606747b281a104c6499413a81730302028c09d80cb041e445c70a8047004e105c2ea9151206904ee7b28ff9058a3c2c005813b055a3f4a0d0c033004a1a220cec20d033a38547cd84451f6609c4132801d034e3a8a0cec203175e275a025cf9b0c0a01e410980af03e2012c13290350c7e260a0bac05f055503b674880ed1d0e2c4c6d383cd1d1a308c22540ed81da103c74889f71fee308c67040ed9d2200740768033004a01cc22793011ff103b67f68e0102ea01dc07685dd004a003474889f71fee19142c092c1033a141c306926f0abe17140a7825c833b27dc74892c10b023fdc263829705fe172c2e2842b04c2053c0fb899882eb3a4498089f6828f29dc1478970827b086c669413b818a24ec45d896481a324d404780d0825b056c50d40f9804a0e32069c9310275032e07080d3019613c46a740cb8d7a032a069c6bd01a611b4065c08b0195034e0ba85d70b561af417f85a70f42204440e40cb82ea177409e404d8bba013411640bf8446096a026c59d0b960134102809323a6003c31a4093817e024c02682050e824f448d282ef040a17243ab800d0c5e43a40c5883b190a119408584eb0482125c4aa40bf809a024c17787410b9209ac41d81ef14ba0132049c04d040a35fa026c0bf0126172c12d826b0e82009402685c91d2220ec9808c831dd502fe02680cb0b92172c166825a8127024c2f7800d009a1d0406585c90b3e02fc06986451d2220ec1158fa1190610a427b89550d42135c433909b201d034e91f8931025a474a049c91708da01f4146404d809a01f404980d30bde0a32069c0931fd5027609783ec812717cc5df81cd045501360268093039a172c12d80cb25fa00942e48b0508d9024e049804d0b96096c3a080cb0b9217742f7809d04d61d5434b818b1076284c8cd84f3077e434c24b801a809b172c12d8741019617242cf80bf0ca2034c807801115921adc27981db1076426c02640d38b961724012825b260211b414e81a0812717fc0498fea8197172c74c409d8b3e1d542f991d3229e0bc40088cf5054d01f62ee800d145206ac03e85c90e3e08b410387f506ce096c0e883a5013a0d1486c8898813b4b9c6b78b2080fb032c04e81cd001a28a423f807d0c7e087c4a4859f0546483c21980890c721dfc1028207035603e40218359110e45a419080d281f3032c03e809d241e)) (q (ReplayFast.packedGroup 6 0x2cc11040bb81722b24078819b008e007402b928d0512029c483825b024e49bc07e82b481732b2407880a9035901b6912828880af2f6c2328018808f339402380190eba015c316802501962d9444784f509d613c48f3803905fe100c11989f71a22276c12783e700620ba42a3845103d6318c142405780321d7458283f3090e0f9444888350b3a1adc17c404788c20db427a8b05090e0bfc1f240198032015c0f78025008e02e403780470196067402b801926f9015e03680191efa011c02b406d802a103c02bd193001d011e02b8047002a103c1688f1e80af032c68b8014808f005402380cb1a2d011e0858399058e27da010c40f0c29006666d80210052005400c90c1081e003a014c0250d890086012803319b6172c012869500d244dc4b940158052005473082c71d1a198c0858bcc802b008400a820b1afd00862e5801526a636b402b8e6f008e032c762895b004213ec72480e105b60b3c74d90e51cf207c413281c70f3e1dc403683c911ce3ab202bc01509f639240658ec501c60af47404015802a00a60658ec4802b3a3400a82c91c91005674680e1073204246d680cb1d8a00542488161093e3b0402b8ead121e39bc0e580bb1d01005648780e11d1a032c76281091b5a00a401e85cb073239bc03b81f3008e00543f0877300da0f24756890106d2033c36182b11d02031449082a123be08d42ef89d6802b0424070839901963b146d68029002a0f2475685db06d21b0c35b89d7103a4ae430483c481c707fc0eb40e181c23a8c07190c11cc1038e75181b121862f32070c8111d4503763bf83c30bc6218a06ac77f049d03262798c9280872c84018403f89e6463a018c031004a00cc115803f008601a6364881b0116229c2e582551025010e0188025045600fc06a80c90222042c034862f0066004c364831b250a03742d480431186038c12d40dd8066043406e83650d920bfc1c5926521a22b043d2817b09ee331c238827708ca253206ac033247e02640559265014a0772064c031045600947a0803280d3044c01fc031007e00940348b2b226e01da034c22b00620094019803f21e2086c86880cb0302057c0548109035a0a840a6403f806208ac012806909e200cc8c784f52312172c7d08861007d01a6018822b0c5e004c06483fd01d600c401280c909e625543ad822b0c5e03a406a830b131224bc56a8069032a15c429a86cb24e1035601880250456032427985dd01de284c4aa80e101a903ae018802501d62b6a074c031004a2554079815281ab07d4018802512aa03a406a80f38cd603aa077c62f063d03ae14589f481d3158480940d595b62cec56a40c9845600c401280330156035407984e712aa3fac33f80e114f603244c4803b15b6180456a40e1806208ac31780250066017c1a3809116562b5c34e8c2503be096c13488ac81ab13dc0188025006608ac055862f01aa2cac4478ad702061a740ef825b043e09a407088ad08e207b206ac031004a00cc11580ab15a603240fd805f033603bc48691690f4e46d412a823a81930a2c16a40aba312032c049409b84360d9409291ed07aa1b42038c01100e20e0467b818280632ccc146822b0192026c06a80310436240c4e48cf901d227d41ae92cf0fa21f4c3dd8787023e13cc2768147106627ac944926313da0a4c09e4031813603544f880c9051a08ac4ec834b0062240c4e48cf9294a1f443dd943509da27aa018c09b13b2084c01889c919f202ac06ac199032227bc086897081570a541a5809b13e203aca5289f50f9a02043e08323028d026e064828d0456065414780ab01aa06d404d82131dba0d2c1468bbd06060a540758bf5010205a40a380910646035c3e088330f9a13c45f640eb852a0c0c1a58325259d026e06a81b5051e0654064828d045646944818bdd177a026c18180eb14ee02045fa92cb049503ae5de8295023209b206ac28f01922ccc146822b0436046c48180ea819308ac14680c902622cca064c0d5051e06541a0830d051a079c1158263177a05040da834b052a0c14a508bf50fa21f3404081690f761f040a392c3286a0c8c06483b7042618fc7e2414181aa0a3c599822b023603ae074835d17e903561a0822b051a2ccc01880d501d227d44f8814104b203aa0a0c341006208ac59980d501d227d44f88425279a0d94075c167028d03a695b83670db205bc0bd8217241a3ce438540d5868200c44e480d5061a51fc146822b13b2088c1a58295010205a40a3809111c2046406b82e3045220cc07584f113d611ac8468ddd1f8d00c61468b330456004c0e6818f00620a6410840d580160354599828d04562efc0ae8141051e1b2c39789c90702031411283410d1e0a3ca3f8b33045623843e887cd0f660b5c074862313b249544f34141a8fe0d0400580d5166608ac5df815d051e27240a08293018a49cc37b821b098609bc0a381c111c24b24345414193922efc599822b028208964b8808108ae088a0a0d47f06822ccc115819111c21f443d980e913b204f412289ed028227d2074c35b032203a4421415d977e0d0406a8b33045627c45de819502ba089408d94a1036a1f4414a83050f662fd4169808101d2051a0aec9f100162ccc11580c9018a49cc53b86f723d902ae00589f116660a3411580ab018a1bdc1c0873502ba49cc08d91ed06b6051a0aec315078d) (q (ReplayFast.packedGroup 6 0x27e10493c28137114c0fe408b8e5e0efa025c1cf0485000604080010076012c086801b0ebe066c02f93d1026e03e405a92250385012e000801b02410006000803b86320012000c01b021a00049e889610115000600d89ff01361b04089801b021a017c04f803b0136006c238800113ae02fc09f403b81361b04089801b021a017c25b80ff013e028407f83990136022c025803a8143043400d8960813f027c42e866b05ba0cd4504409fa6ba0a3c9e1409b80360e4a045c3192262044c082801b06260c04045851d069222b487b810d0002287404d80a711de11a4546408b80363724000403b80360c04086811713aa001401d8749010200c44c88d6906ba0e1c813884b104e4ac200dc0250116027c364810d00ae05240cd831b120e029c00d408b813e017c04580812482049c140409f80be056c012809f05e635fc02f819b02aa048c9c580b504fe0204012809f021a0c5c17f881b04f21b9468485cb290a434402b83e705de3a24963409f80be24e2009c033004a000600e801300660e34086800106320a1c2788b6f01ae19a40858d2f163d027600e937a802700cc01284450d12004c5058c4b04ea080c0e780cb010a02744ba814c813b004c019802514161a242228275039e021406582031896007408d940301410216005805f0ff2021406180b901de04ca009c033004a1a240bd81810146027c009890d068e032c005893b112e084484581cd0741004e01980250d12029c00e80730062113c00986410199004e00e8033004a1a2405380730062113c222820704e24f6c04f8013041a0bfc11780f5013a0334065810f08d205d42c59403077204b204ec033040e08340204063a7ce1164031409383220664098406f945e199c843406388b625ea028c12f1e8a0b2476b4045800a17fa014c01b0066018c014800500c6006c045402980520982015c045157e260c0158ab9000a00ec0188a95256501160158ab91306001401d8081008a00d6018845b056500ae0318983006201bc4308ab3000a00ec3a6810d008a23dc02888e105be1f440b184eb101e20f455b402789e20c9a00dc01b04f6006c1458033004e006c1b2810d017a020400289c7136a271431388a3064e139c1a7402780360a2c00d802b006a009c00289c5061e271c333874311c21f4442292a7069e13aca1989c0804f006c00289c5061e018c1a4803306ce26d43a688e1032204643e887d3108a209c0138ea10cd245ec95389c109d60d3a013c005138a139c27889bd1382009c2bd851d020500d613d801a8053336c014402b803609ec4b5401b806a001401d8033008a02041b2810d157e00ac05e88a30c4e006c2738ea0808b28ac13e8966806b018c1a48035008a31bc002803b0062024c333800d157d024e002803b09ce006c346805126310116278803580c604d475080d7006a2184022800d006101167508005157e0c440cf800b113d00d675080050076506c05e402b955e09f44c34027957610e4358401b924a263a002c00500c61b2401a800500564994019838b1b2e006c5128755019613b427984f508d2423401893ef004e336c89b91390b9625dc4a282831f71009e1b981bb2136009a00dc0cb00564994279800502fe00fc276801b0cd6011466d80a90536455404e901e808b13b49f78031000a00fc23380b0806b001401592650102289406584ed09e6043401f8d43006211a49f7801b019a0d0a015c02b000a28a2015c0cb0066096c00280450066177410e821f043609ac134803501661c7c0498f41019e053405690d3054623140ec814f02b2132c6c5802a806b0114019826904d6087c10e85dd0b3e03147a080cf006a0532067c00b063a052c02c877c808b00cc13080330bba44e42e5825d043e1afc13580b3028a00d632e84c680573d8c00d400580561b24002402b808a191401585ef0bd21d6c36486b7014a033c01a80768133017c083889e800b00143ad804501321adc2f785e90c8a131c05d803304b600ac052807704d208741308f4102fa22b40f14005808a191436485ef0d6e00ac0528077037a0014004890b128205f463540458eb6006487490d50062011413d828b087626e2022c019008a00c2066c019053103064eb93091039000e01281092186042c08380770bba050406987ab049e0334053800306d2064c853881b01824374153825f0065034e06984f100ad034e08581070212430c03b805f00161774012909b01ca15bc19d81e1014e0ecc31280d282830424861810b00ee13d4276877f049e015a09ec501253e16b49bc900d0ff104c60ca8978808b0944256843b08a221844c5401380260112095c0130cf504a60098186824b004c0e9411b80260862081c013198500d6009803481fb004c0fc40f380261e02077c013025103ae0098a4e81d3004c76440e18026094a067c01319bd031600987c68177004c46440b9802604aa00fc013003d02ce00985b6811f346c194870e80eb3d24168900080db018422783dc80a700f419d405186160c3401d404f811e29ca023c0f1068e00e6012819b00be00e49128032807301b402f81bf00a2011c02b862d005601b40cd803900a6013c17f82f6807301d4225803913960722028c04700ae00ac447806d0336014456b844b13ee108c231812708e21cac27b406d805602cc0cd805f003a01b2059c0b90176) (ReplayFast.packedGroup 6 0x3c2788048805f0134017918510c602548ba402f809e1d64007806900ae13ac27a84f100c2211c21184870fe600bc288895f053901864298068809f032c01080570eb213ac278804f00c613d4278818d1d21015e3ac84eb09ea13c4007925116ba204412683a302f201a4031890d26ee001c0178436809b015c06580fd0eb2050c0268ccc80af032c3ac87090daa0a7403080a100ad0186078806105f602543ac8709011613d40cf80b50229018603085c722e901868ba86970d3647ba02bc069001d013e3848241092d003e278875923ce151c01084eb009e463c065800e809f13d43ac8061009e113c8f380210a8e463c06582ff13ae04fc02b404f80c20f740a18015009e27a2007c81d13ae161400780c106be16b4806400f823a0cdc00784090ce501be06b868280b30d9c0014055803a01ca000c001014500fe2c5803c802300c410182070bba0dec09d82ff018a081400881cd0342013401f90dd0efe000c1cf403f82da096a008c203018a00441518e23002500461028203018a17741bd8bd700fe0bfc0a68097001601bc0f2801100b2015400981070ff2096c198803e80df00c4103813b040a03b410182070bba0dec0628205039a4a3c057832f0d0a039a001c00300dd036e001825680c3000c03040d980060a7a039c00300e5035600186c681a7000c5bd40d1800628a2067c0030401033600189de818b000c7e540bf800628ba05ec00314f102de0018908816b000c9ee40b380062972056c003133d02ae00189d28153000c50e409f8006421a04cc00320e9022600185fe810f000c5d0408580062eca041c003138501e60018b7680ef000c5d640718006297a035c00316cd01a6001846680cf000c5da406580062ea202dc2610025015e68881d5059227da023c00313fd011600193d0807b000c2364039800638ca01bc00b1276422a019c10b001601c41348084804b000c0224023912e008c0018a2904ba430c40e89d70976014c75d4023800628a42e5803d2186032c12a911d05b200942f6881d13ae12ec09e81510046014c2aa80e90249009612a80030b9608b42ec907506d228a401e80cb05b2430c0018031103a421c05884bb1076027a011c4bb007a026200dc0030531006609782ed1f1100361b580b8800700940198003004a00dc001801b04c2096c0128078800700e40068003004a006403b88470c8a00a400280330156462496085cb00b6029c13080b310b60dc200cc0a5001b000c012800d0f56015c3ae803900c602b2006c0190072019c03b40038072008c0438083001a107c01284850006429c3bf842d004600e48da923f10c24a7405b926e801b00c4041824f014a177401180390c5a0094006914f237e01a42f780ed004a2b22006c025006600940418023001a093c05284230bba00e43168065236a022403485cb008e3d02034c12512e501960128028804700943648023015200de0348028804700dc04186c905fe108c20f802304b649bc05a806500d61d82032c0370046096c032872d0d92191c041802501b6213c18d4065806e09243238083084618b41b7818b00ca096c04491cb02221cc2032c023006f020c032801900ce020c012803706d24a6c0144037817a006c05f8757006e158440e40378106006400e80bd011a02fc12d808905fe139c52580d5094200da05fd0d5010502f6012808310360bfc01c862d0eba067c01091e709e20414275813f23264de4984818907b6141c42b856d1126229c1758128811b411c4d084551661021e03b80a500ce0062041d0a10106096c1bc4083804a02f40d590a10106038c66983b50372097400086a306e20bbc3ab888a810700940dc81b3010e020ca34808d07c9021e05e80250356021ca3983e50dbe0f5c17f4087817a021c3b040bda1420094860803900ee0ed448786a31b52015a05bd29b064207ec8b484e71ffd00e6018803919b600940098029001a3d0201cc01b007102d6287876080c7067c031407d83ca424c8f040798052086c018800d06e101b6168809080c703c408a8021821613d4278810900422d7403b823f033e2c1417f80250bba474c5098881100a000a024c5810b162e9c582917526ee0cfc2118048804313c401090c308ce067c0868581001605ac2b7404982720622017c8af12ba0f9a010d0c3103a13c411f90c309ea0424275802100da00bc018844f08a219a4511402f806234bc96f80b08043160c278823f218613d408484eb033a0054031802f0a8e141c44480210cfe2f8c688402f802a0674017838909e208fc86184f5021213ac086926f00fa27dc87e81e9081e034418581a500f20374005905b01ca012405b862080fb00540ce84f1047e430c08484eb21fa103c96f941480c7419c0ce403f870226ea01dc03b09ea018c27980b901961adc00680b501ae0d4c05e851d007e0c0c009828f06ce01f44318bc704ce2ee201fc0b909e613b427a800d016a018c06b8353007e02f437f80810eaa0244084909b11120cf47dc40bd819603f400240b5851e0182031c0bd010202e41a484ed000a00c4012806304024f8476e830314d211b44b68a4b016902f60408979000a0a3c0128a908173001406587f4816b29ac2958a66816701dc02390a6815b43a48a740a999b60592045c7230115028e02f8156806f1d6c01b40a1a14e0362035c17b00d5)))) (q (q (ReplayFast.packedGroup 5 0x1540138067001e01dc3a9802d064e000400680b9055201c41a481af00c9000602a802700ce003c03b8753010600041a4836706d600941f780708003009c033802d064e0054015803300e2155c0004033810a009c033800f00ee00d4041402d804e019c0078077010600b4038941b010a00ec018402d804e020403340278dce009c0118077021a01c41b0802300ee021404184eb00060c3406f8086804f009c03586e7010613d4019807700e200a4018845b005e019400bc697002a00ac1898017030a365c7ee807d09ea1b9c27981db2729009e37380370046021403b802d004d00de01884f50dce00cc038808300ee116c1818d2a8067047c086802900ed00b637386a5193a008c038810d00ed00a605f80250d9e00a4041819906a2026a014c023004a00a4279832680530d44367819708aa1174410883f0b25009684a80788047008400f828f00cd00864e28083061a008447a896a8043007c04089c6803f066400f89c501062a543db401f813e0a3c373837d003e489a00ac1e7005100262ec817103a1001e8608ce5002a172406980070011005600980cb218617246728047008a1b2412d8261061204dc0628023002a0be419981c303460082011c6c9018a0c24023801304c2011406590c319ca003c1b38021807a010c18982a2802b035405e85830b1e010c13c802c801308440024007a18617246728399003a177406680d1027602dc00483a9241e1dfc02e80cb25c21b0c4ab80a509d2053416590b905260d240038073011a00c422283cf002a2dac08d82fd0fd602bc8fd809d01761f0487a89a8800f1724004813b12ae42e400380cd01a2430c065814d016e177412d8e23009a22642634009814a172405b813b01a2033400e90c301961b0c0a682cb0042096c0398445023642d4004873f039a2ca2010c5dd0656089c02680ad098d007e1ae80668017004c012800b0082007c019825a803f002c012810b04b6002c06580410212041c08088bb003e008401b804b21150086198832b12a631ac008401f8462486ca4981728017002c278800b097e12ec01e881c80170084005890f0216013c02f81070ade03940618555216244e404980530196336c005939b2186008c21c8465084603a40538427108e02a401c80cf0a3a15e4410878328ba036c08d84d9003e13da027ccdb243e4e6c9d8401f81f603ac063801e809b04ac30780bb048d0126232908f06e5006600c8f5300da4052017c35b1a56454c16480f6801f003c2c0802f0eb2012405c84f103520982024c02f017213c43ac81430e2201ec07985cd011e3a52017c4f5001e01a427580cb005e04140cf800f014a) (ReplayFast.packedGroup 4 0x360038215001a0124012801f040e008a010c021005e0324101800b0046336c48684f509da032c00c846500020b041c14021805e080c6cb8303004100be00d802509da0852012c0070016032c1838024805b098c02c400384c6000a006c00d03ed00ae13183948053098c067402784c621f2012c00d27f50006513800080474994000402184c602aa00fc2630071007642f8000803309bc0004017801a3d22007c069007a107c582400d8016003c0d880cb0019003e003800f0362016a007c00b0196003c0d880158d920314059804501b20cac15182eb0389003e0d8812f00320244168931f00e90036436800d163e0aec71e82bb05e9003616882b8800300540008017001e003405f8167019d003600690850001005e006800101520a3c0104015801a043400a808100462ec200ac10d001a007c054400d802a0034040811f0051003600a8025003a009c00680170a72298a00bc0150a76003600a8025003a009c000803108b20664948882b0faa00ac00689c7137e50a400b89b2803b000400e86e8805700940138001002a00c422c828f138e00bc4b540278196069a012c001002a00c422c8751004a00a405c8755019600ec1a4896b023201bc1938865137e05dc6c28525103e34543e082af21e9005600684f51381003614780018106)) (q (ReplayFast.packedGroup 3 0x95441d8003003900260008005036e08b404c80c5001a09740a28009067200fc17e400d800200140db822d0bb2001c01883690406031466d8255003a00340168dc3038a009a006c0050406000406281b704aa007411682ff19b600240708031000e000401380ec800b032c0028007001a083c018800f002a0982007c6f1106e3c5a006c005000e0dcc018801b01ce0f340288016800b032c00d8005006209840038015001e20b2002c00100220842000c00500620c640058021012213d427984ed000e032c0068cdb040645a44868d970002370c1678b5b04aa00640158867094a43b41d8400180020fdc01580d70051) (q (ReplayFast.packedGroup 1 0x22400580cb000a011c00281b719b60004003820306d200c4004881d0162000c11b82c3059e0242001c00106d2001c0188cdb016208b42ec8099018a) (ReplayFast.packedGroup 0 0x130002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33077 : (runProg 6 (evenMask 217) (s33077,get4 s33077 0) p33077).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h38 h70 h72 h76 h88 h90 h96 h100 h102 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s33077 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3699,Z7651,(R u1 Z14 1)⟩,⟨Z999,(R Z4882 u72 72),Z999,Z999⟩,⟨(R u38 Z1936 38),Z5840,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u116 (R Z2699 u100 100) 116),Z6819,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4002 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1192 24),Z5175,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2115,(R Z6087 u70 70),Z2115,Z2115⟩,⟨(R Z3015 u90 90),(R Z6964 u70 70),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4360,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1394,Z5311,Z1394,Z1394⟩,⟨Z2326,Z6311,Z2326,Z2326⟩,⟨Z3215,Z7117,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z751 79),(R Z4768 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u32 (R u24 Z1623 24) 32),(R Z5467 u100 100),(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨(R u108 Z2491 108),Z6627,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3451,Z7279,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3759,(R Z7703 u118 118),Z35⟩,⟨Z1057,(R Z4900 u72 72),Z1057,Z1057⟩,⟨Z2006,Z5960,Z2006,Z2006⟩,⟨Z2806,Z6855,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z341 79),(R Z4044 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1282 u90 90),Z5202,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2154,Z6131,Z2154,Z2154⟩,⟨(R u127 Z3063 127),(R Z6993 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4572 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1453,Z5347,Z1453,Z1453⟩,⟨(R u38 Z2350 38),Z6454,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7157,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4789 u72 72) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5496,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2528 113),(R Z6712 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3514,(R Z7368 u118 118),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R Z7746 u118 118),(R u65 Z71 65)⟩,⟨(R u24 Z1087 24),Z5076,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u38 Z2034 38),Z6026,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u24 Z2875 24),(R Z6890 u70 70),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z434 65),Z4204,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1300 26),(R Z5237 u100 100),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u108 Z2178 108),Z6195,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u108 Z3113 108),(R Z7018 u70 70),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z694,Z4664,Z694,Z694⟩,⟨Z1495,Z5396,Z1495,Z1495⟩,⟨(R u38 Z2366 38),Z6532,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3264,Z7223,Z3264,Z3264⟩⟩,⟨⟨Z917,(R Z4809 u72 72),Z917,Z917⟩,⟨(R Z1814 u100 100),Z5635,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2549 49),Z6738,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3589,Z7567,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3882,Z7793,Z141⟩,⟨(R (R (R Z1128 u70 70) u88 88) u118 118),Z5100,(R (R (R Z1128 u70 70) u88 88) u118 118),(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,⟨Z2064,(R Z6055 u70 70),Z2064,Z2064⟩,⟨Z2961,(R Z6910 u70 70),Z2961,Z2961⟩⟩,⟨⟨(R u76 Z498 76),Z4264,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R Z1363 u31 31),Z5292,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2241,Z6242,Z2241,Z2241⟩,⟨(R u127 Z3165 127),Z7052,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4724,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u32 Z1516 32),Z5436,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R Z2400 u102 102),Z6567,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3317,Z7248,Z3317,Z3317⟩⟩,⟨⟨Z966,(R Z4846 u72 72),Z966,Z966⟩,⟨(R Z1918 u102 102),(R Z5771 u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2633 113),Z6758,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3641,Z7617,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R Z7665 u118 118),(R u65 Z21 65)⟩,⟨Z1010,(R Z4887 u72 72),Z1010,Z1010⟩,⟨(R u38 Z1940 38),Z5848,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2738 113),Z6828,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4018 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1198 24),Z5180,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2131,(R (R Z6096 u70 70) u118 118),Z2131,Z2131⟩,⟨(R u63 Z3019 63),(R Z6973 u70 70),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4452,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u32 Z1401 32),(R Z5317 u100 100),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2330,Z6348,Z2330,Z2330⟩,⟨(R Z3224 u118 118),Z7129,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4774 u72 72) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5471 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2495,Z6651,Z2495,Z2495⟩,⟨Z3458,(R Z7292 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,Z7714,(R u1 Z39 1)⟩,⟨Z1070,Z5057,Z1070,Z1070⟩,⟨Z2013,Z5982,Z2013,Z2013⟩,⟨(R u127 Z2834 127),Z6865,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z349 u72 72),Z4130,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1287,Z5206,Z1287,Z1287⟩,⟨(R u108 Z2163 108),Z6148,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z3093 u52 52),(R (R Z6999 u70 70) u118 118),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4584 u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1471 u31 31),Z5351,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2354,Z6462,Z2354,Z2354⟩,⟨(R u127 Z3251 127),Z7169,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4794 u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1765,Z5500,Z1765,Z1765⟩,⟨(R u113 Z2532 113),(R Z6720 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3525,Z7411,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3862,(R Z7752 u118 118),(R u1 Z92 1)⟩,⟨(R u24 Z1091 24),Z5082,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2039,(R Z6031 u70 70),Z2039,Z2039⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6894 u70 70),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z446 65),Z4228,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1304 26),Z5245,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2182,Z6203,Z2182,Z2182⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z7026 u70 70),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨Z707,Z4680,Z707,Z707⟩,⟨Z1500,Z5403,Z1500,Z1500⟩,⟨Z2378,Z6539,Z2378,Z2378⟩,⟨(R u63 Z3269 63),Z7228,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z940,(R (R Z4828 u72 72) u100 100),Z940,Z940⟩,⟨Z1822,Z5648,Z1822,Z1822⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6742,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3596,Z7577,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3886,Z7804,(R Z162 u12 12)⟩,⟨Z1167,Z5121,Z1167,Z1167⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z6060 u70 70),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u26 Z2981 26),(R Z6920 u70 70),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u15 Z529 15),Z4302,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1370,Z5296,Z1370,Z1370⟩,⟨(R u108 Z2274 108),Z6250,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3192,Z7097,Z3192,Z3192⟩⟩,⟨⟨(R u15 Z735 15),(R Z4752 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1536,Z5441,Z1536,Z1536⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6588,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3324,Z7253,Z3324,Z3324⟩⟩,⟨⟨(R u24 Z971 24),(R (R Z4861 u72 72) u100 100),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1923,(R Z5779 u100 100),Z1923,Z1923⟩,⟨(R u116 Z2678 116),Z6767,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3651,Z7633,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3721,(R Z7683 u118 118),(R u65 Z25 65)⟩,⟨(R Z1017 u88 88),(R Z4891 u72 72),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u38 Z1944 38),Z5852,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2745 113),(R Z6837 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4028 u72 72),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u24 Z1205 24),Z5187,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2136,Z6104,Z2136,Z2136⟩,⟨(R u63 Z3037 63),(R (R Z6980 u70 70) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4464,(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨(R u32 Z1412 32),Z5323,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2341,Z6410,Z2341,Z2341⟩,⟨(R Z3228 u118 118),(R Z7135 u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4779 u72 72),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5484,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2504,Z6672,Z2504,Z2504⟩,⟨Z3489,Z7334,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,Z7729,(R u1 Z43 1)⟩,⟨Z1075,Z5066,Z1075,Z1075⟩,⟨Z2025,Z5990,Z2025,Z2025⟩,⟨(R u127 Z2846 127),(R Z6872 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u24 Z369 24),Z4164,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u26 Z1292 26),(R Z5212 u100 100),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2168,(R Z6163 u118 118),Z2168,Z2168⟩,⟨(R (R Z3097 u44 44) u52 52),(R (R Z7007 u70 70) u118 118),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z660 79),Z4632,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1481,(R Z5378 u100 100),Z1481,Z1481⟩,⟨Z2358,(R Z6487 u118 118),Z2358,Z2358⟩,⟨(R u127 Z3255 127),Z7190,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z864,(R Z4798 u72 72),Z864,Z864⟩,⟨Z1773,Z5505,Z1773,Z1773⟩,⟨(R u113 Z2536 113),(R (R Z6729 u70 70) u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3564,(R Z7442 u118 118),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,Z7758,(R u65 Z117 65)⟩,⟨Z1095,Z5086,Z1095,Z1095⟩,⟨(R u38 Z2043 38),(R Z6036 u70 70),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u113 Z2943 113),(R Z6900 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4240,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1308 26),(R Z5270 u100 100),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2212 u44 44),Z6219,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3140 63),Z7040,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z716,Z4696,Z716,Z716⟩,⟨(R u32 Z1504 32),Z5412,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2386,Z6546,Z2386,Z2386⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7234,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z950,(R Z4834 u72 72),Z950,Z950⟩,⟨(R Z1840 u44 44),Z5690,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2577 113),Z6748,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3616,Z7589,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z3982 u72 72),(R Z7817 u118 118),(R u76 Z175 76)⟩,⟨(R Z1177 u88 88),Z5137,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2084,(R Z6066 u70 70),Z2084,Z2084⟩,⟨Z2997,(R (R Z6930 u70 70) u118 118),Z2997,Z2997⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4320,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1381,Z5303,Z1381,Z1381⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6278,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3197,(R Z7105 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4758 u72 72) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5447,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6599,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3357,Z7259,Z3357,Z3357⟩⟩,⟨⟨(R u24 Z976 24),(R (R Z4865 u72 72) u100 100),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u38 Z1928 38),(R Z5785 u100 100),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u116 Z2686 116),Z6786,(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3660,(R Z7641 u118 118),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3735,Z7690,(R u65 Z29 65)⟩,⟨Z1048,(R Z4896 u72 72),Z1048,Z1048⟩,⟨Z1999,Z5860,Z1999,Z1999⟩,⟨(R u38 Z2767 38),Z6844,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4036 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1273,Z5196,Z1273,Z1273⟩,⟨Z2144,Z6120,Z2144,Z2144⟩,⟨(R u127 Z3056 127),(R Z6984 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4500,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u76 Z1440 76),(R Z5342 u100 100),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2345,(R Z6442 u118 118),Z2345,Z2345⟩,⟨(R u63 Z3234 63),Z7148,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4783 u72 72),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1712,Z5490,Z1712,Z1712⟩,⟨(R u49 Z2524 49),Z6699,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3498,(R Z7351 u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3828,(R Z7739 u118 118),(R u65 Z64 65)⟩,⟨(R u24 Z1079 24),Z5071,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2030,Z6014,Z2030,Z2030⟩,⟨(R u127 Z2852 127),(R Z6883 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4184,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1296 26),Z5218,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u108 Z2174 108),Z6186,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u116 Z3106 116),(R Z7012 u70 70),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z689,Z4648,Z689,Z689⟩,⟨Z1491,Z5391,Z1491,Z1491⟩,⟨(R u38 Z2362 38),Z6494,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3259 127),Z7216,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z912 u90 90),(R Z4805 u72 72),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1791,Z5595,Z1791,Z1791⟩,⟨Z2541,Z6733,Z2541,Z2541⟩,⟨Z3574,Z7454,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,Z7769,(R u65 Z128 65)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5095,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2047,(R Z6050 u70 70),Z2047,Z2047⟩,⟨(R u113 Z2953 113),(R Z6906 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z481 u12 12),Z4252,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u26 Z1312 26),(R Z5275 u100 100),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u108 Z2219 108),(R Z6228 u118 118),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3154 127),Z7044,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z721 u70 70),Z4712,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u32 (R u26 Z1511 26) 32),Z5416,(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R Z2395 u102 102),(R Z6562 u118 118),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3293 127),Z7241,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z960,(R (R Z4839 u72 72) u100 100),Z960,Z960⟩,⟨Z1911,Z5704,Z1911,Z1911⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6754,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3632,(R Z7595 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z3988 u72 72),(R Z7832 u118 118),(R u1 Z200 1)⟩,⟨(R u32 (R u24 Z1184 24) 32),(R Z5155 u100 100),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2105,(R Z6072 u70 70),Z2105,Z2105⟩,⟨Z3008,(R Z6939 u70 70),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z555 79),Z4344,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1389,Z5307,Z1389,Z1389⟩,⟨Z2295,Z6292,Z2295,Z2295⟩,⟨Z3203,Z7111,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z747 79),(R Z4764 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5452,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2476 u44 44),Z6616,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3395,(R Z7270 u118 118),Z3395,Z3395⟩⟩,⟨⟨Z984,(R Z4878 u72 72),Z984,Z984⟩,⟨(R u38 Z1932 38),Z5820,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u116 Z2695 116),Z6808,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3683,Z7645,Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3703,Z7653,(R u1 Z18 1)⟩,⟨(R u116 Z1000 116),(R Z4884 u72 72),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u38 Z1937 38),Z5843,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2700,Z6820,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z233 65),(R Z4004 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 (R u24 Z1193 24) 32),Z5176,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2121,(R Z6088 u70 70),Z2121,Z2121⟩,⟨(R Z3016 u90 90),(R Z6970 u70 70),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4364,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u32 (R u26 Z1395 26) 32),Z5312,(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨Z2327,Z6334,Z2327,Z2327⟩,⟨Z3216,Z7121,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z752 79),(R Z4769 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u32 (R u24 Z1624 24) 32),(R Z5468 u100 100),(R u32 (R u24 Z1624 24) 32),(R u32 (R u24 Z1624 24) 32)⟩,⟨(R u108 Z2492 108),Z6639,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3452,Z7282,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,Z7704,(R u1 Z36 1)⟩,⟨Z1058,(R Z4901 u72 72),Z1058,Z1058⟩,⟨Z2007,Z5962,Z2007,Z2007⟩,⟨(R u63 Z2814 63),(R Z6861 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4046 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1283 u90 90),Z5203,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2155,Z6132,Z2155,Z2155⟩,⟨Z3068,(R Z6994 u70 70),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z646 79),(R Z4576 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1468 u31 31),Z5348,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2351,Z6455,Z2351,Z2351⟩,⟨(R u127 Z3248 127),Z7159,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4791 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5497,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2529 113),(R Z6713 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3517,(R Z7381 u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3859,Z7747,(R Z87 u70 70)⟩,⟨(R u24 Z1088 24),(R Z5078 u100 100),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2035,Z6027,Z2035,Z2035⟩,⟨(R Z2880 u52 52),(R Z6891 u70 70),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u65 Z437 65),Z4208,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1301 26),Z5240,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2179,Z6196,Z2179,Z2179⟩,⟨(R u116 (R u108 Z3114 108) 116),(R (R Z7020 u70 70) u118 118),(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨Z695,Z4668,Z695,Z695⟩,⟨Z1496,Z5399,Z1496,Z1496⟩,⟨Z2367,Z6534,Z2367,Z2367⟩,⟨(R u63 Z3265 63),(R Z7225 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z922,(R Z4810 u72 72),Z922,Z922⟩,⟨(R Z1815 u100 100),Z5636,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2550 49),Z6739,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3591,Z7568,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z148,Z3883,(R Z7796 u118 118),Z148⟩,⟨Z1129,Z5101,Z1129,Z1129⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6056 u70 70),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2965,(R Z6913 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z500 76),Z4288,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1364 u31 31),Z5293,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u108 Z2269 108),Z6244,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3166 127),(R Z7066 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4728,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u26 Z1519 26),Z5437,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6568,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3318,Z7249,Z3318,Z3318⟩⟩,⟨⟨Z967,(R Z4847 u72 72),Z967,Z967⟩,⟨(R Z1919 u102 102),(R Z5772 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2634 113),Z6760,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3642,(R Z7628 u118 118),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R Z7671 u118 118),(R u65 Z22 65)⟩,⟨(R u116 Z1011 116),(R Z4888 u72 72),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨(R u38 Z1941 38),Z5849,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2739 113),Z6829,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z244 u70 70),(R Z4020 u72 72),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z5182,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2133,(R Z6098 u70 70),Z2133,Z2133⟩,⟨(R u63 Z3023 63),(R Z6974 u70 70),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4456,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u32 (R u26 Z1405 26) 32),Z5319,(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨Z2331,Z6402,Z2331,Z2331⟩,⟨(R Z3225 u118 118),Z7130,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4776 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5472 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u108 Z2497 108),Z6660,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3460,Z7320,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R Z7716 u118 118),(R u1 Z40 1)⟩,⟨Z1071,Z5058,Z1071,Z1071⟩,⟨Z2015,Z5984,Z2015,Z2015⟩,⟨(R u127 Z2837 127),(R Z6867 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u24 Z356 24),Z4132,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u26 Z1289 26),Z5207,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u108 Z2164 108),Z6155,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3094 u44 44),(R Z7000 u70 70),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4588 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1478,Z5360,Z1478,Z1478⟩,⟨Z2355,Z6464,Z2355,Z2355⟩,⟨(R u127 Z3252 127),(R Z7172 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4795 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1770,Z5501,Z1770,Z1770⟩,⟨(R u113 Z2533 113),(R Z6721 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3546,Z7413,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3863,Z7753,(R u1 Z104 1)⟩,⟨(R u24 Z1092 24),Z5083,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2040,(R Z6032 u70 70),Z2040,Z2040⟩,⟨Z2912,(R Z6895 u70 70),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z447 65),Z4232,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1305 26),Z5254,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2187,Z6208,Z2187,Z2187⟩,⟨Z3124,(R (R Z7032 u70 70) u118 118),Z3124,Z3124⟩⟩,⟨⟨Z709,Z4684,Z709,Z709⟩,⟨(R u32 (R u26 Z1501 26) 32),Z5405,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨Z2380,Z6542,Z2380,Z2380⟩,⟨(R u63 Z3270 63),Z7229,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z941,(R Z4830 u72 72),Z941,Z941⟩,⟨Z1825,Z5650,Z1825,Z1825⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6744,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3613,Z7578,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z164,Z3906,(R Z7806 u118 118),Z164⟩,⟨Z1168,Z5124,Z1168,Z1168⟩,⟨(R (R Z2081 u72 72) u100 100),(R Z6062 u70 70),(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u26 Z2984 26),(R Z6921 u70 70),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u15 Z531 15),Z4304,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1371,Z5297,Z1371,Z1371⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6252,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3194,Z7098,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z737 15),(R Z4753 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1546,Z5442,Z1546,Z1546⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6594 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3325,(R Z7255 u118 118),Z3325,Z3325⟩⟩,⟨⟨Z972,(R (R Z4862 u72 72) u100 100),Z972,Z972⟩,⟨(R u38 Z1925 38),(R Z5780 u100 100),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u116 Z2680 116),Z6772,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3652,Z7634,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,Z7684,(R u65 Z26 65)⟩,⟨Z1023,(R Z4892 u72 72),Z1023,Z1023⟩,⟨(R u38 Z1946 38),Z5853,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R Z2750 u118 118),Z6838,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4030 u72 72),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1235,Z5189,Z1235,Z1235⟩,⟨Z2141,Z6106,Z2141,Z2141⟩,⟨(R u127 Z3045 127),(R Z6981 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4468,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u76 Z1428 76),Z5324,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2342,Z6412,Z2342,Z2342⟩,⟨(R Z3229 u118 118),Z7136,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4780 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5486,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2509 49),(R Z6694 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3491,Z7336,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,(R Z7732 u118 118),(R u1 Z44 1)⟩,⟨Z1076,Z5068,Z1076,Z1076⟩,⟨Z2027,Z5991,Z2027,Z2027⟩,⟨(R u127 Z2847 127),Z6873,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u24 Z372 24),Z4168,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u26 Z1293 26),Z5214,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2169,Z6168,Z2169,Z2169⟩,⟨(R u116 Z3099 116),(R Z7008 u70 70),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z669,Z4636,Z669,Z669⟩,⟨Z1482,(R Z5379 u100 100),Z1482,Z1482⟩,⟨(R u38 Z2359 38),(R Z6488 u118 118),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3256 127),Z7192,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z887,(R Z4800 u72 72),Z887,Z887⟩,⟨Z1785,Z5506,Z1785,Z1785⟩,⟨(R u113 Z2537 113),(R Z6730 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3566,Z7446,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R Z7764 u118 118),(R u65 Z118 65)⟩,⟨Z1096,Z5087,Z1096,Z1096⟩,⟨(R u38 Z2044 38),(R Z6038 u70 70),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2946 113),(R Z6902 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z455,Z4244,Z455,Z455⟩,⟨(R u26 Z1309 26),(R Z5271 u100 100),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R Z2214 u44 44),Z6220,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3151 127),Z7041,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z718 u70 70),Z4700,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u26 Z1506 26),Z5413,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2387,Z6547,Z2387,Z2387⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7236 u118 118),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z951,(R Z4835 u72 72),Z951,Z951⟩,⟨(R (R Z1843 u44 44) u52 52),Z5692,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2594,Z6749,Z2594,Z2594⟩,⟨Z3618,Z7590,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z3984 u72 72),(R Z7821 u118 118),(R u76 Z181 76)⟩,⟨(R Z1179 u88 88),(R Z5150 u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2086,(R Z6067 u70 70),Z2086,Z2086⟩,⟨Z3002,(R Z6931 u70 70),Z3002,Z3002⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4322,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1382,Z5304,Z1382,Z1382⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6280,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3198,Z7106,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z744 79),(R Z4760 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1550 u96 96),Z5448,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2454,Z6600,Z2454,Z2454⟩,⟨Z3359,(R Z7263 u118 118),Z3359,Z3359⟩⟩,⟨⟨Z978,(R (R Z4866 u72 72) u100 100),Z978,Z978⟩,⟨(R u38 Z1929 38),(R Z5786 u100 100),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u116 Z2688 116),(R Z6791 u118 118),(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3671,Z7642,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3738,Z7693,(R u65 Z30 65)⟩,⟨Z1051,(R Z4897 u72 72),Z1051,Z1051⟩,⟨Z2001,Z5865,Z2001,Z2001⟩,⟨(R u38 Z2769 38),(R Z6846 u118 118),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4038 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1274,(R Z5198 u100 100),Z1274,Z1274⟩,⟨Z2145,Z6124,Z2145,Z2145⟩,⟨(R u127 Z3057 127),(R Z6985 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4558 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5344,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2347,(R Z6444 u118 118),Z2347,Z2347⟩,⟨(R u63 Z3237 63),(R Z7150 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4784 u72 72),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u38 Z1723 38),Z5491,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2525 113),Z6700,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3500,Z7355,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,Z7740,(R u65 Z65 65)⟩,⟨(R u24 Z1080 24),Z5072,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u38 Z2031 38),Z6016,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2855,(R Z6884 u70 70),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z415 1),Z4188,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1297 26),Z5219,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u108 Z2175 108),Z6188,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u116 Z3108 116),(R (R Z7014 u70 70) u118 118),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z690,Z4656,Z690,Z690⟩,⟨Z1492,Z5393,Z1492,Z1492⟩,⟨(R u38 Z2363 38),Z6495,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3260 127),Z7217,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z913,(R Z4806 u72 72),Z913,Z913⟩,⟨Z1809,(R Z5613 u100 100),Z1809,Z1809⟩,⟨(R u49 Z2546 49),Z6735,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3575,(R Z7472 u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R Z7780 u118 118),(R u65 Z129 65)⟩,⟨(R (R (R Z1125 u70 70) u88 88) u118 118),Z5096,(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,⟨Z2048,(R Z6051 u70 70),Z2048,Z2048⟩,⟨(R u113 Z2955 113),(R Z6907 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z486 76),Z4254,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1341,(R Z5276 u100 100),Z1341,Z1341⟩,⟨(R u108 Z2223 108),Z6230,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3162 127),Z7046,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z722 u70 70),Z4714,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u32 (R u26 Z1512 26) 32),Z5417,(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R Z2396 u102 102),(R Z6563 u118 118),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3295 127),Z7244,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z961,(R Z4841 u72 72),Z961,Z961⟩,⟨Z1912,(R Z5764 u100 100),Z1912,Z1912⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6755,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3633,Z7596,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z3992 u72 72),Z7839,(R u1 Z201 1)⟩,⟨(R u32 (R u24 Z1187 24) 32),(R Z5156 u100 100),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2107,(R Z6075 u70 70),Z2107,Z2107⟩,⟨Z3012,(R (R Z6944 u70 70) u118 118),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z556 79),Z4348,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1390,Z5308,Z1390,Z1390⟩,⟨Z2300,Z6302,Z2300,Z2300⟩,⟨Z3209,Z7112,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z748 79),(R Z4765 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5453,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2477 u44 44),(R Z6622 u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3397,Z7274,Z3397,Z3397⟩⟩,⟨⟨(R u24 Z987 24),(R Z4879 u72 72),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u38 Z1933 38),Z5823,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u116 (R Z2696 u100 100) 116),(R Z6816 u118 118),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,⟨Z3684,Z7646,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3704,(R Z7658 u118 118),(R u65 Z19 65)⟩,⟨(R u116 Z1005 116),(R Z4885 u72 72),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R u38 Z1938 38),Z5844,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u49 Z2707 49),Z6822,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4010 u72 72) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z5178,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2125,(R (R Z6094 u70 70) u118 118),Z2125,Z2125⟩,⟨(R Z3017 u90 90),(R Z6971 u70 70),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4368,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u26 Z1398 26),Z5314,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2328,Z6336,Z2328,Z2328⟩,⟨Z3219,Z7127,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z753 79),(R Z4771 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5469 u100 100),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u108 Z2493 108),Z6640,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3454,(R Z7288 u118 118),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,Z7705,(R u1 Z37 1)⟩,⟨Z1063,(R Z4902 u72 72),Z1063,Z1063⟩,⟨Z2009,Z5978,Z2009,Z2009⟩,⟨(R u63 Z2821 63),Z6862,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4048 u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1285 u90 90),Z5204,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2156,Z6136,Z2156,Z2156⟩,⟨Z3071,(R Z6995 u70 70),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z647 79),(R Z4580 u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1469 u31 31),Z5349,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2352,Z6456,Z2352,Z2352⟩,⟨(R u127 Z3249 127),Z7162,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4792 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5498,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2530 113),(R Z6714 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3519,(R Z7393 u118 118),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z88,Z3860,Z7748,Z88⟩,⟨(R u24 Z1089 24),Z5080,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2036,Z6028,Z2036,Z2036⟩,⟨(R u116 Z2891 116),(R Z6892 u70 70),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4216 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1302 26),Z5241,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2180,Z6198,Z2180,Z2180⟩,⟨(R u116 Z3115 116),(R Z7021 u70 70),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z703,Z4672,Z703,Z703⟩,⟨Z1497,Z5400,Z1497,Z1497⟩,⟨(R u38 Z2368 38),Z6535,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3267 63),Z7226,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z927,(R Z4811 u72 72),Z927,Z927⟩,⟨Z1817,Z5640,Z1817,Z1817⟩,⟨(R u49 Z2551 49),Z6740,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3593,Z7569,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z154,Z3884,Z7799,Z154⟩,⟨(R u24 Z1130 24),(R Z5117 u100 100),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),(R Z6058 u70 70),(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨Z2977,(R (R Z6915 u70 70) u118 118),Z2977,Z2977⟩⟩,⟨⟨(R Z510 u90 90),Z4298,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1366 u31 31),Z5294,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u108 Z2271 108),Z6246,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3175,Z7095,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z732 15),Z4732,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1534,Z5439,Z1534,Z1534⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6576,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3319,Z7250,Z3319,Z3319⟩⟩,⟨⟨Z969,(R Z4848 u72 72),Z969,Z969⟩,⟨(R Z1920 u102 102),(R Z5773 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2635 113),(R Z6762 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3644,Z7629,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,Z7672,(R u65 Z23 65)⟩,⟨(R u116 Z1012 116),(R Z4889 u72 72),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R u38 Z1942 38),Z5850,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2743 113),Z6830,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z250,(R Z4024 u72 72),Z250,Z250⟩,⟨(R u32 (R u24 Z1200 24) 32),Z5183,(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2134,(R Z6099 u70 70),Z2134,Z2134⟩,⟨(R u63 Z3024 63),(R Z6975 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z608 76),Z4460,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u32 (R u26 Z1407 26) 32),Z5320,(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨Z2338,Z6404,Z2338,Z2338⟩,⟨Z3226,Z7131,Z3226,Z3226⟩⟩,⟨⟨Z758,(R Z4777 u72 72),Z758,Z758⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5481,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u108 Z2498 108),(R Z6667 u118 118),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3465,Z7322,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3765,Z7717,(R u1 Z41 1)⟩,⟨Z1072,Z5061,Z1072,Z1072⟩,⟨Z2016,Z5986,Z2016,Z2016⟩,⟨(R u127 Z2840 127),Z6868,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u24 Z359 24),Z4140,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u26 Z1290 26),Z5209,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u108 Z2165 108),Z6156,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R (R Z3095 u44 44) u52 52),(R Z7002 u70 70),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z658 79),Z4624,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1479,Z5362,Z1479,Z1479⟩,⟨(R u38 Z2356 38),Z6472,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3253 127),Z7176,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4796 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1771,Z5503,Z1771,Z1771⟩,⟨(R u113 Z2534 113),(R Z6724 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3547,Z7424,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3864,Z7755,(R u65 Z115 65)⟩,⟨Z1093,Z5084,Z1093,Z1093⟩,⟨(R u38 Z2041 38),(R Z6034 u70 70),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u49 Z2920 49),(R Z6897 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4236,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1306 26),Z5255,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2189,Z6212,Z2189,Z2189⟩,⟨(R u63 Z3127 63),(R Z7033 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z710,Z4692,Z710,Z710⟩,⟨(R u32 Z1502 32),Z5408,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2381,Z6543,Z2381,Z2381⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7230,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z948,(R Z4832 u72 72),Z948,Z948⟩,⟨Z1831,(R Z5668 u100 100),Z1831,Z1831⟩,⟨(R u113 Z2575 113),(R Z6746 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3614,Z7587,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z3978 u72 72),(R Z7813 u118 118),(R Z165 u12 12)⟩,⟨Z1171,(R Z5128 u100 100),Z1171,Z1171⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),(R Z6063 u70 70),(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨Z2992,(R Z6922 u70 70),Z2992,Z2992⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4306,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1375,Z5300,Z1375,Z1375⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6254,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3195,Z7100,Z3195,Z3195⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4755 u72 72),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5444 u100 100),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6595 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3351,Z7256,Z3351,Z3351⟩⟩,⟨⟨Z973,(R (R Z4863 u72 72) u100 100),Z973,Z973⟩,⟨(R u38 Z1926 38),(R Z5783 u100 100),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u116 Z2682 116),(R Z6777 u118 118),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3654,Z7636,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3724,(R Z7687 u118 118),(R u65 Z27 65)⟩,⟨Z1045,(R Z4893 u72 72),Z1045,Z1045⟩,⟨Z1977,Z5854,Z1977,Z1977⟩,⟨(R u38 Z2756 38),Z6841,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨Z268,(R Z4032 u72 72),Z268,Z268⟩,⟨(R u26 Z1236 26),Z5193,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2142,Z6108,Z2142,Z2142⟩,⟨(R u127 Z3049 127),(R Z6982 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z612 76),Z4484,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1429,Z5325,Z1429,Z1429⟩,⟨Z2343,Z6414,Z2343,Z2343⟩,⟨(R u63 Z3232 63),(R Z7143 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4781 u72 72),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5487,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2510 49),(R Z6695 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3495,(R Z7341 u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,Z7734,(R u1 Z45 1)⟩,⟨(R u24 Z1077 24),Z5069,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2028,Z5992,Z2028,Z2028⟩,⟨(R u127 Z2849 127),(R Z6879 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z375,Z4172,Z375,Z375⟩,⟨(R u26 Z1294 26),Z5215,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2172,Z6170,Z2172,Z2172⟩,⟨(R u108 Z3100 108),(R Z7009 u70 70),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z671,Z4640,Z671,Z671⟩,⟨Z1483,(R Z5380 u100 100),Z1483,Z1483⟩,⟨Z2360,Z6490,Z2360,Z2360⟩,⟨(R u127 Z3257 127),(R Z7200 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z902,(R Z4801 u72 72),Z902,Z902⟩,⟨Z1787,Z5507,Z1787,Z1787⟩,⟨(R u113 Z2538 113),Z6731,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3569,Z7449,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,Z7765,(R u65 Z126 65)⟩,⟨Z1107,Z5090,Z1107,Z1107⟩,⟨(R u38 Z2045 38),(R Z6039 u70 70),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2947 113),(R Z6904 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z459,Z4246,Z459,Z459⟩,⟨(R u26 Z1310 26),(R Z5273 u100 100),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u108 Z2217 108),(R Z6226 u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3152 127),Z7042,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z719 u70 70),Z4704,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u26 Z1507 26),Z5414,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2390,Z6555,Z2390,Z2390⟩,⟨(R u127 Z3291 127),Z7237,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z952,(R Z4836 u72 72),Z952,Z952⟩,⟨Z1871,Z5698,Z1871,Z1871⟩,⟨(R u49 Z2610 49),Z6751,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3619,Z7591,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R Z3985 u72 72),(R Z7828 u118 118),(R (R Z190 u72 72) u100 100)⟩,⟨(R Z1180 u88 88),(R Z5153 u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2096,(R Z6070 u70 70),Z2096,Z2096⟩,⟨Z3003,(R Z6935 u70 70),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z550 79),Z4324,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1387,Z5305,Z1387,Z1387⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6286 u118 118),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3200,Z7107,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z745 79),(R Z4761 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1551 u90 90),Z5450,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2469,Z6614,Z2469,Z2469⟩,⟨Z3372,Z7264,Z3372,Z3372⟩⟩,⟨⟨(R u24 Z981 24),(R (R Z4867 u72 72) u100 100),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u38 Z1930 38),(R Z5787 u100 100),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u116 Z2691 116),Z6792,(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3680,Z7643,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3756,(R Z7695 u118 118),(R u65 Z32 65)⟩,⟨Z1052,(R Z4898 u72 72),Z1052,Z1052⟩,⟨Z2002,Z5872,Z2002,Z2002⟩,⟨(R u38 Z2773 38),Z6847,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4040 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1277,Z5200,Z1277,Z1277⟩,⟨Z2146,Z6128,Z2146,Z2146⟩,⟨(R u127 Z3061 127),(R Z6988 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4560 u100 100),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1447,Z5345,Z1447,Z1447⟩,⟨Z2348,Z6448,Z2348,Z2348⟩,⟨(R u63 Z3238 63),Z7154,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4786 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1726,Z5492,Z1726,Z1726⟩,⟨(R u113 Z2526 113),(R Z6710 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3501,(R Z7360 u118 118),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3831,Z7741,(R u65 Z69 65)⟩,⟨Z1082,Z5073,Z1082,Z1082⟩,⟨(R u38 Z2032 38),(R Z6022 u118 118),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2859,(R Z6888 u70 70),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z424 1),Z4194,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1298 26),Z5220,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u108 Z2176 108),Z6190,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u116 (R u108 Z3111 108) 116),(R Z7015 u70 70),(R u116 (R u108 Z3111 108) 116),(R u116 (R u108 Z3111 108) 116)⟩⟩,⟨⟨Z691,Z4657,Z691,Z691⟩,⟨Z1493,Z5394,Z1493,Z1493⟩,⟨Z2364,Z6518,Z2364,Z2364⟩,⟨(R u127 Z3261 127),Z7218,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z914 u90 90),(R Z4807 u72 72),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1812 u100 100),(R Z5614 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2547 49),Z6736,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3578,(R Z7484 u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,Z7781,(R u65 Z130 65)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),Z5098,(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2049,(R Z6052 u70 70),Z2049,Z2049⟩,⟨(R u113 Z2956 113),(R Z6908 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z489 76),Z4256,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1343,Z5288,Z1343,Z1343⟩,⟨(R u108 Z2224 108),Z6231,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3163 127),Z7047,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z723 u70 70),Z4716,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u32 (R u26 Z1513 26) 32),Z5431,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨Z2397,(R Z6564 u118 118),Z2397,Z2397⟩,⟨(R u127 Z3298 127),(R Z7246 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z964,(R Z4843 u72 72),Z964,Z964⟩,⟨Z1913,(R Z5765 u100 100),Z1913,Z1913⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6756,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3637,Z7604,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3998 u72 72),(R Z7851 u118 118),(R u1 Z206 1)⟩,⟨(R u32 (R u24 Z1190 24) 32),Z5173,(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2108,(R Z6079 u70 70),Z2108,Z2108⟩,⟨(R Z3013 u90 90),(R Z6945 u70 70),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z557 79),Z4352,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1392,Z5309,Z1392,Z1392⟩,⟨Z2318,Z6304,Z2318,Z2318⟩,⟨Z3210,Z7114,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z749 79),(R Z4766 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5465 u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2478,(R Z6623 u118 118),Z2478,Z2478⟩,⟨Z3417,(R Z7276 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R Z994 u52 52),(R Z4880 u72 72),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R u38 Z1934 38),Z5827,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6817,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,⟨Z3686,Z7648,Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3706,Z7659,(R u65 Z20 65)⟩,⟨(R u116 Z1006 116),(R Z4886 u72 72),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u38 Z1939 38),Z5847,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u49 Z2719 49),(R Z6827 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4012 u72 72) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z5179,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2130,(R (R Z6095 u70 70) u118 118),Z2130,Z2130⟩,⟨Z3018,(R Z6972 u70 70),Z3018,Z3018⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4440,(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R u32 Z1399 32),Z5315,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2329,(R Z6342 u118 118),Z2329,Z2329⟩,⟨Z3222,Z7128,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z754 79),(R Z4772 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1659,(R Z5470 u100 100),Z1659,Z1659⟩,⟨Z2494,(R Z6647 u118 118),Z2494,Z2494⟩,⟨Z3456,Z7289,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R Z7710 u118 118),(R u1 Z38 1)⟩,⟨Z1069,(R Z4903 u72 72),Z1069,Z1069⟩,⟨Z2010,Z5980,Z2010,Z2010⟩,⟨(R u63 Z2826 63),Z6863,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4128,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1286 u90 90),Z5205,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2159 u44 44),Z6139,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z3092 u44 44) u52 52),(R Z6997 u70 70),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4582 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1470 u31 31),Z5350,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u38 Z2353 38),Z6458,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3250 127),(R Z7168 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4793 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1762 u100 100),Z5499,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2531 113),(R Z6719 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3524,(R Z7397 u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,Z7750,(R u1 Z91 1)⟩,⟨(R u24 Z1090 24),Z5081,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2037,(R Z6030 u70 70),Z2037,Z2037⟩,⟨(R u116 Z2902 116),(R Z6893 u70 70),(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u65 Z441 65),Z4224,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1303 26),Z5243,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2181,Z6200,Z2181,Z2181⟩,⟨(R u108 Z3116 108),(R Z7023 u70 70),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z704,Z4676,Z704,Z704⟩,⟨Z1499,Z5401,Z1499,Z1499⟩,⟨Z2377,Z6538,Z2377,Z2377⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7227,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z938,(R Z4812 u72 72),Z938,Z938⟩,⟨Z1819,Z5647,Z1819,Z1819⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6741,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3595,Z7571,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z160,Z3885,(R Z7801 u118 118),Z160⟩,⟨(R u24 Z1133 24),Z5119,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R Z6059 u70 70),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u26 Z2978 26),(R Z6916 u70 70),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z512,Z4300,Z512,Z512⟩,⟨Z1369,Z5295,Z1369,Z1369⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6248,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3177,Z7096,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z734 15),(R Z4751 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1535,Z5440,Z1535,Z1535⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6586,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3320,Z7251,Z3320,Z3320⟩⟩,⟨⟨Z970,(R (R Z4860 u72 72) u100 100),Z970,Z970⟩,⟨(R Z1922 u102 102),(R Z5776 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2636 113),Z6763,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3649,(R Z7632 u118 118),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,Z7677,(R u65 Z24 65)⟩,⟨(R u116 Z1016 116),(R Z4890 u72 72),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R u38 Z1943 38),Z5851,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2744 113),Z6832,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4026 u72 72),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u32 (R u24 Z1202 24) 32),Z5186,(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2135,(R Z6100 u70 70),Z2135,Z2135⟩,⟨(R u63 Z3025 63),(R Z6978 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4462,(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨(R u26 Z1409 26),Z5321,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2339,Z6408,Z2339,Z2339⟩,⟨(R Z3227 u118 118),Z7133,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4778 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5482,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u108 Z2499 108),Z6671,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3488,Z7333,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3771,(R Z7728 u118 118),(R u1 Z42 1)⟩,⟨Z1074,(R Z5063 u100 100),Z1074,Z1074⟩,⟨Z2024,Z5988,Z2024,Z2024⟩,⟨(R u127 Z2841 127),Z6870,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u24 Z365 24),Z4144,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u26 Z1291 26),Z5210,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u108 Z2166 108),(R Z6162 u118 118),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R Z3096 u44 44) u52 52),(R Z7005 u70 70),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z659 79),Z4628,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1480,(R Z5374 u100 100),Z1480,Z1480⟩,⟨(R u38 Z2357 38),(R Z6486 u118 118),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3254 127),Z7181,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4797 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1772,Z5504,Z1772,Z1772⟩,⟨(R u113 Z2535 113),(R Z6727 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3563,Z7433,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R Z7757 u118 118),(R u65 Z116 65)⟩,⟨Z1094,Z5085,Z1094,Z1094⟩,⟨(R u38 Z2042 38),(R Z6035 u70 70),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u113 Z2940 113),(R (R Z6899 u70 70) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4238,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1307 26),Z5256,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R Z2210 u44 44),Z6218,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3128 63),(R (R Z7036 u70 70) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z713,Z4693,Z713,Z713⟩,⟨(R u32 Z1503 32),Z5411,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2384,Z6544,Z2384,Z2384⟩,⟨(R u63 Z3272 63),Z7231,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z949,(R Z4833 u72 72),Z949,Z949⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5669 u100 100),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u113 Z2576 113),Z6747,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3615,Z7588,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z3980 u72 72),Z7814,(R Z167 u12 12)⟩,⟨(R Z1176 u88 88),Z5135,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2083,(R Z6064 u70 70),Z2083,Z2083⟩,⟨Z2994,(R Z6925 u70 70),Z2994,Z2994⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4308,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1376,Z5301,Z1376,Z1376⟩,⟨(R u108 Z2280 108),Z6255,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3196,Z7103,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z742 79),(R Z4756 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5446,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6598,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3352,Z7258,Z3352,Z3352⟩⟩,⟨⟨(R u24 Z975 24),(R (R Z4864 u72 72) u100 100),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u38 Z1927 38),(R Z5784 u100 100),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u116 Z2684 116),Z6778,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3656,Z7639,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,Z7688,(R u65 Z28 65)⟩,⟨Z1046,(R Z4894 u72 72),Z1046,Z1046⟩,⟨Z1998,Z5856,Z1998,Z1998⟩,⟨(R u38 Z2761 38),Z6842,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨Z300,(R Z4034 u72 72),Z300,Z300⟩,⟨(R u26 Z1238 26),Z5195,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2143,Z6112,Z2143,Z2143⟩,⟨(R u127 Z3051 127),(R Z6983 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z618,Z4488,Z618,Z618⟩,⟨(R u76 Z1430 76),Z5326,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2344,Z6436,Z2344,Z2344⟩,⟨(R u63 Z3233 63),Z7144,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4782 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5488,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2514 49),(R Z6696 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3496,Z7342,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,Z7735,(R u65 Z63 65)⟩,⟨(R u24 Z1078 24),Z5070,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2029,Z6004,Z2029,Z2029⟩,⟨(R u127 Z2850 127),Z6880,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z406,Z4176,Z406,Z406⟩,⟨(R u26 Z1295 26),Z5216,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u108 Z2173 108),Z6184,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z7010 u70 70),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨Z688,Z4644,Z688,Z688⟩,⟨Z1490,(R Z5381 u100 100),Z1490,Z1490⟩,⟨Z2361,Z6492,Z2361,Z2361⟩,⟨(R u127 Z3258 127),Z7215,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z903,(R (R Z4803 u72 72) u100 100),Z903,Z903⟩,⟨Z1789,Z5508,Z1789,Z1789⟩,⟨(R u113 Z2540 113),Z6732,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3572,(R Z7451 u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R Z7768 u118 118),(R u65 Z127 65)⟩,⟨(R (R Z1123 u70 70) u88 88),(R Z5092 u100 100),(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,⟨(R u38 Z2046 38),(R Z6043 u70 70),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2952 113),(R Z6905 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u26 Z478 26),Z4248,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1311 26),(R Z5274 u100 100),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u108 Z2218 108),(R Z6227 u118 118),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3153 127),Z7043,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z720,Z4708,Z720,Z720⟩,⟨Z1510,Z5415,Z1510,Z1510⟩,⟨Z2393,Z6556,Z2393,Z2393⟩,⟨(R u127 Z3292 127),Z7238,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z953,(R Z4837 u72 72),Z953,Z953⟩,⟨(R u38 Z1873 38),Z5701,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6752,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3620,Z7593,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z194,(R Z3986 u72 72),Z7829,Z194⟩,⟨Z1181,(R Z5154 u100 100),Z1181,Z1181⟩,⟨Z2104,(R Z6071 u70 70),Z2104,Z2104⟩,⟨Z3005,(R Z6936 u70 70),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z551 79),(R Z4332 u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1388,Z5306,Z1388,Z1388⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6290,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3201,Z7108,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z746 79),(R Z4762 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5451,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R Z2475 u44 44),Z6615,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3376,Z7268,Z3376,Z3376⟩⟩,⟨⟨(R u24 Z982 24),(R Z4877 u72 72),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u38 Z1931 38),(R Z5788 u100 100),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u116 (R Z2694 u100 100) 116),Z6806,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,⟨Z3682,Z7644,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3758,Z7698,(R u65 Z34 65)⟩,⟨Z1053,(R Z4899 u72 72),Z1053,Z1053⟩,⟨Z2004,(R Z5955 u70 70),Z2004,Z2004⟩,⟨Z2775,(R Z6854 u118 118),Z2775,Z2775⟩⟩,⟨⟨(R u79 Z340 79),(R Z4042 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1280,Z5201,Z1280,Z1280⟩,⟨Z2153,Z6130,Z2153,Z2153⟩,⟨(R u127 Z3062 127),(R (R Z6990 u70 70) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4568 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1452,Z5346,Z1452,Z1452⟩,⟨Z2349,Z6452,Z2349,Z2349⟩,⟨(R u63 Z3241 63),(R Z7156 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4787 u72 72),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1736,Z5493,Z1736,Z1736⟩,⟨(R u113 Z2527 113),(R Z6711 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3505,Z7366,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,Z7744,(R u65 Z70 65)⟩,⟨Z1086,Z5075,Z1086,Z1086⟩,⟨(R u38 Z2033 38),(R Z6023 u118 118),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u24 Z2874 24),(R Z6889 u70 70),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u1 Z426 1),Z4196,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1299 26),Z5221,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u108 Z2177 108),Z6194,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u116 Z3112 116),(R Z7016 u70 70),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z692,Z4660,Z692,Z692⟩,⟨Z1494,Z5395,Z1494,Z1494⟩,⟨(R u38 Z2365 38),(R Z6526 u118 118),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3263 127),Z7220,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z915 u90 90),(R Z4808 u72 72),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1813 u100 100),(R Z5615 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2548 49),Z6737,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3579,(R Z7488 u118 118),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z139,Z3881,(R Z7792 u118 118),Z139⟩,⟨(R (R Z1127 u70 70) u118 118),Z5099,(R (R Z1127 u70 70) u118 118),(R (R Z1127 u70 70) u118 118)⟩,⟨Z2050,(R Z6054 u70 70),Z2050,Z2050⟩,⟨(R u113 Z2958 113),(R Z6909 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z496 76),Z4262,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R Z1362 u31 31),Z5290,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2235,Z6232,Z2235,Z2235⟩,⟨(R u127 Z3164 127),(R Z7051 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4720,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u32 Z1514 32),Z5435,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R Z2398 u102 102),Z6566,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R Z3316 u96 96),Z7247,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z965,(R Z4845 u72 72),Z965,Z965⟩,⟨Z1917,(R Z5770 u100 100),Z1917,Z1917⟩,⟨(R u113 Z2632 113),Z6757,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3639,Z7608,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4000 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u32 (R u24 Z1191 24) 32),Z5174,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2110,(R Z6086 u70 70),Z2110,Z2110⟩,⟨(R Z3014 u90 90),(R Z6959 u70 70),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u76 Z594 76),Z4356,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1393,Z5310,Z1393,Z1393⟩,⟨Z2319,Z6310,Z2319,Z2319⟩,⟨Z3213,(R Z7116 u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z750 79),(R Z4767 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z5466 u100 100),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R Z2479 u44 44),(R Z6624 u118 118),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3420,Z7277,Z3420,Z3420⟩⟩,⟨⟨Z998,(R Z4881 u72 72),Z998,Z998⟩,⟨(R u38 Z1935 38),Z5839,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u116 (R Z2698 u100 100) 116),Z6818,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,⟨Z3697,(R Z7650 u118 118),Z3697,Z3697⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33077 ok33077)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s36872 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 765703203366191142) (lf 57349)) (node (lf 88859811084653856798556166) (lf 819749693805658128) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125358554259650) (lf 1116988373153349678) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040927463) (lf 6567707497755597504520) (lf 16040927463) (lf 16040927463))) (node (node (lf 9740205152083120300036) (lf 3506553) (lf 7674737340853250474026) (lf 9740205152083120300036)) (node (lf 129204361715851) (lf 6715371533333206204444) (lf 129204361715851) (lf 129204361715851)) (node (lf 8781650092566125297862) (lf 1135043453861691488) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911023) (lf 7305757404690416893960) (lf 16040911023) (lf 16040911023))) (node (node (lf 1946329093) (lf 1116985077504344104) (lf 7305793456577180106802) (lf 1946329093)) (node (lf 1089973376418857106) (lf 8855211866882985787432) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14295916741) (lf 1004411579561197604) (lf 14295916741) (lf 14295916741)) (node (lf 8389615707) (lf 7305712375291212873748) (lf 8389615707) (lf 8389615707))) (node (node (lf 12684861595) (lf 136350381572168) (lf 8560199085085080240196) (lf 12684861595)) (node (lf 11585104750433446281258) (lf 837764095133827116) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 139103053766869) (lf 1004406083345154104) (lf 139103053766869) (lf 139103053766869)) (node (lf 3162371) (lf 801730896981262372) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597575) (lf 3162451) (lf 7674674288259443916838) (lf 1597575)) (node (lf 22542605918217) (lf 963865983540641808) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453701) (lf 1116992771199860790) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129453998121) (lf 6936714436824497684488) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11611119755) (lf 107213658325008) (lf 891813885987192880) (lf 11611119755)) (node (lf 59927477723173) (lf 7895981168451274506268) (lf 59927477723173) (lf 59927477723173)) (node (lf 6510223433) (lf 891817738707189768) (lf 6510223433) (lf 6510223433)) (node (lf 132507124957392) (lf 891787500258377736) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1761431) (lf 878301994572759086) (lf 7305793459875714990136) (lf 1761431)) (node (lf 466981) (lf 9150404808059149271080) (lf 466981) (lf 466981)) (node (lf 16577650899) (lf 1004406082137194534) (lf 16577650899) (lf 16577650899)) (node (lf 8389501021) (lf 7453331363877431509012) (lf 8389501021) (lf 8389501021))) (node (node (lf 188431) (lf 116561319559252) (lf 1044943972449714246) (lf 188431)) (node (lf 499771) (lf 9150539918246993887276) (lf 499771) (lf 499771)) (node (lf 1827031) (lf 891817742196850748) (lf 1827031) (lf 1827031)) (node (lf 3490065) (lf 7674647265562168016932) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 7748569350945473429542) (lf 13221568645)) (node (lf 57727649128457) (lf 113254932742160) (lf 57727649128457) (lf 57727649128457)) (node (lf 99740291233317385788735498) (lf 1080977167783411784) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080992019110461608) (lf 8560036922513145774088) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11745222791) (lf 10939531280) (lf 936856480001851440) (lf 11745222791)) (node (lf 131403384938639) (lf 819740900531290140) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 860285395295158292) (lf 1728595) (lf 1728595)) (node (lf 1024121) (lf 7305649324896429572116) (lf 1024121) (lf 1024121))) (node (node (lf 1220745) (lf 1116988373153112110) (lf 8117504242315940200504) (lf 1220745)) (node (lf 135802102669491) (lf 9150512894450206359592) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139091) (lf 122606955888682) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007727) (lf 8560181044298291658772) (lf 1007727) (lf 1007727))) (node (node (lf 8191210140627507527822) (lf 131954482479200) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 139100906021037) (lf 819750796135940142) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876131) (lf 1004423676336767044) (lf 1876131) (lf 1876131)) (node (lf 3326245) (lf 7674692301558441803812) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355786375) (lf 3178861) (lf 801734199408476202) (lf 13355786375)) (node (lf 8560118005452542083208) (lf 1117009263874179088) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7315628113) (lf 1135043453861691464) (lf 7315628113) (lf 7315628113)) (node (lf 8389533805) (lf 990866690986606600) (lf 8389533805) (lf 8389533805))) (node (node (lf 5570224147) (lf 783718705078321192) (lf 1044949469739221040) (lf 5570224147)) (node (lf 7583703085) (lf 981870487116922908) (lf 7583703085) (lf 7583703085)) (node (lf 8043744303020015894674) (lf 105013293449236) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781943) (lf 7231889370199221420052) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698127515) (lf 927843788759089210) (lf 7674755365147364638780) (lf 14698127515)) (node (lf 466985) (lf 6715398563727063498796) (lf 466985) (lf 466985)) (node (lf 53332555816989) (lf 127556167467056) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958079) (lf 6789149506826970382372) (lf 1958079) (lf 1958079))) (node (node (lf 1466531) (lf 1080949679992307728) (lf 1466531) (lf 1466531)) (node (lf 1441222253529727008) (lf 1135002771931070510) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 893029) (lf 1004423677142073424) (lf 893029) (lf 893029)) (node (lf 3244337) (lf 891802893421166628) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 90119) (lf 3162439) (lf 882796790993518630) (lf 90119)) (node (lf 127005338443943) (lf 954857684640038928) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630279) (lf 9298276001523035996206) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 7305577260705321746440) (lf 16040911047) (lf 16040911047))) (node (node (lf 1138699) (lf 3391869) (lf 936842188229836842) (lf 1138699)) (node (lf 8633913990596238000266) (lf 7822176177757792567324) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092016033906830) (lf 1004384089891045384) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856913457) (lf 8560136001704948105224) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14295408787) (lf 878297596391964716) (lf 8560181060790966075442) (lf 14295408787)) (node (lf 3825623061) (lf 6862972514117985091624) (lf 3825623061) (lf 3825623061)) (node (lf 14832804037) (lf 945860936114782244) (lf 14832804037) (lf 14832804037)) (node (lf 16980599027) (lf 801722104780570644) (lf 16980599027) (lf 16980599027))) (node (node (lf 12684894365) (lf 963883583041880142) (lf 936856481880997956) (lf 12684894365)) (node (lf 103916399648923) (lf 954857684640268332) (lf 103916399648923) (lf 103916399648923)) (node (lf 138553297944788) (lf 1004411580903374904) (lf 138553297944788) (lf 138553297944788)) (node (lf 3285391) (lf 891802890870849572) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 3342675) (lf 7453331373773036159014) (lf 1597587)) (node (lf 57727649128487) (lf 1116988373152940048) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535120453641) (lf 1080966172667084858) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807751456828358694338600) (lf 7674584199774221926408) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11543855236) (lf 107214061027344) (lf 990893079265738800) (lf 11543855236)) (node (lf 11611234469) (lf 9150359765465805717532) (lf 11611234469) (lf 11611234469)) (node (lf 6510223377) (lf 990896930509520904) (lf 6510223377) (lf 6510223377)) (node (lf 1990771) (lf 8560226073697495678984) (lf 1990771) (lf 1990771))) (node (node (lf 14429642887) (lf 954870335063883822) (lf 8117450199120411656248) (lf 14429642887)) (node (lf 499733) (lf 8855274917277769089064) (lf 499733) (lf 499733)) (node (lf 9076798001593970114710) (lf 1004418176765280294) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672121417788) (lf 8560136008302017871892) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319055) (lf 981902379597906006) (lf 936859780415881290) (lf 1319055)) (node (lf 4094124061) (lf 8855419034664868462636) (lf 4094124061) (lf 4094124061)) (node (lf 12986944728738600452128) (lf 990896933999181884) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3293463) (lf 6936804524210208047140) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 8560280133385698639910) (lf 11074183301)) (node (lf 92919941079177) (lf 6443040784) (lf 92919941079177) (lf 92919941079177)) (node (lf 981897982089117834) (lf 1080980466318344264) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1925227) (lf 7305676339897124077576) (lf 1925227) (lf 1925227))) (node (node (lf 26939175854089) (lf 136350381572112) (lf 107759387836464) (lf 26939175854089)) (node (lf 1071961176664227982) (lf 7822257242551085383708) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 50033618214931) (lf 860290892853379092) (lf 50033618214931) (lf 50033618214931)) (node (lf 2023543) (lf 8117306064141126238228) (lf 2023543) (lf 2023543))) (node (node (lf 1515681) (lf 100066497462326) (lf 990893080339775544) (lf 1515681)) (node (lf 135801968418983) (lf 9150539916047970631720) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139035) (lf 122607894986800) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105591) (lf 8560199058696801173524) (lf 2105591) (lf 2105591))) (node (node (lf 6509830173) (lf 138551552344160) (lf 6509830173) (lf 6509830173)) (node (lf 138551150198956) (lf 837765193034842158) (lf 138551150198956) (lf 138551150198956)) (node (lf 1892515) (lf 122608700719172) (lf 1892515) (lf 1892515)) (node (lf 3309863) (lf 7305793448880598712356) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355901063) (lf 3375473) (lf 828755797172748330) (lf 13355901063)) (node (lf 32438747504683) (lf 1117010363385823248) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535523139655) (lf 8855401042256591503444) (lf 44535523139655) (lf 44535523139655)) (node (lf 1957999) (lf 7305712368694143107080) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 92369916067880) (lf 1044956066809086000) (lf 10403094675)) (node (lf 62125695639569) (lf 1134992876326617116) (lf 62125695639569) (lf 62125695639569)) (node (lf 1744981) (lf 860280998322323492) (lf 1744981) (lf 1744981)) (node (lf 8121032761) (lf 846758097833033748) (lf 8121032761) (lf 8121032761))) (node (node (lf 14698111115) (lf 1080966176089964602) (lf 8117504244514963456060) (lf 14698111115)) (node (lf 12416639145) (lf 7822203208151649861676) (lf 12416639145) (lf 12416639145)) (node (lf 6241869853) (lf 1004403883919212594) (lf 6241869853) (lf 6241869853)) (node (lf 8658067553) (lf 8117315080136474017828) (lf 8658067553) (lf 8658067553))) (node (node (lf 125905692598437) (lf 783718697226534928) (lf 125905692598437) (lf 125905692598437)) (node (lf 565315) (lf 7896161322331974303790) (lf 565315) (lf 565315)) (node (lf 827429) (lf 1044950575089516626) (lf 827429) (lf 827429)) (node (lf 3359035) (lf 8560199067492894195748) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3424585) (lf 91266713255974) (lf 1106053)) (node (lf 6715398561535624495238) (lf 1080958476085461008) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98531217821732469624815622) (lf 1080963973643829302) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 8117233999950018412552) (lf 15503777959) (lf 15503777959))) (node (node (lf 1269899) (lf 3383707) (lf 882803388063301680) (lf 1269899)) (node (lf 33538393350187) (lf 9150341751067296202780) (lf 33538393350187) (lf 33538393350187)) (node (lf 7583965263) (lf 105012487651336) (lf 7583965263) (lf 7583965263)) (node (lf 62129722499121) (lf 7674728314962298044424) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14295408773) (lf 107213927219244) (lf 7231970454783723536440) (lf 14295408773)) (node (lf 499763) (lf 783718700582027304) (lf 499763) (lf 499763)) (node (lf 990909030104334484) (lf 105014367191076) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846315739) (lf 7453313349478921994260) (lf 16846315739) (lf 16846315739))) (node (node (lf 121508719730837) (lf 1080977171206242382) (lf 1044942872938086468) (lf 121508719730837)) (node (lf 138001260109995) (lf 1116987273641525292) (lf 138001260109995) (lf 138001260109995)) (node (lf 1135028616763703452) (lf 1004418177973239864) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3350935) (lf 990882084149395492) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3473751) (lf 7674728331454972461094) (lf 2483101701)) (node (lf 31339370061861) (lf 963870381587218448) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729259970569) (lf 9298113878533520130106) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404841) (lf 738665112927502344) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1171471) (lf 107214866432016) (lf 891816085010481200) (lf 1171471)) (node (lf 1433647) (lf 7822203199355556839452) (lf 1433647) (lf 1433647)) (node (lf 62127843385361) (lf 122604674187272) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577880275) (lf 1044909887589253128) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237141) (lf 95663954444323) (lf 7748524324844804292664) (lf 1237141)) (node (lf 30239992635415) (lf 981877083783888936) (lf 30239992635415) (lf 30239992635415)) (node (lf 2040021) (lf 860285396771553322) (lf 2040021) (lf 2040021)) (node (lf 140754468946108) (lf 7674728321559367811092) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 1269903) (lf 1117010368419266646) (lf 8560235120479169036368) (lf 1269903)) (node (lf 499741) (lf 1135001672419639340) (lf 499741) (lf 499741)) (node (lf 843877) (lf 122608163848252) (lf 843877) (lf 843877)) (node (lf 3522845) (lf 7674674287159932289060) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1006706695) (lf 3260771) (lf 846770192460939306) (lf 1006706695)) (node (lf 128104447402121) (lf 954876376337989648) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436432453) (lf 1080981565829988424) (lf 5436432453) (lf 5436432453)) (node (lf 7181262891) (lf 801715503818473480) (lf 7181262891) (lf 7181262891))) (node (node (lf 10035389081661512728584) (lf 954870333855924252) (lf 1044943972181000240) (lf 10035389081661512728584)) (node (lf 62125695688749) (lf 85768350007324) (lf 62125695688749) (lf 62125695688749)) (node (lf 120410953392339) (lf 1004411578487455764) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986667575) (lf 6936723450620822208532) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946378259) (lf 100066497658934) (lf 7674728343549600366652) (lf 1946378259)) (node (lf 9076653869361651826838) (lf 9150566937645734903848) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 122608834625584) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056439) (lf 8560226080294565445652) (lf 2056439) (lf 2056439))) (node (node (lf 1319069) (lf 1135043458626453624) (lf 1319069) (lf 1319069)) (node (lf 1564859) (lf 9150422825756193669166) (lf 1564859) (lf 1564859)) (node (lf 1990851) (lf 1044943978019749958) (lf 1990851) (lf 1990851)) (node (lf 3195179) (lf 8117450188125295378468) (lf 3195179) (lf 3195179)))) (node (node (node (lf 22541129293831) (lf 3506545) (lf 8560136020396645777450) (lf 22541129293831)) (node (lf 102816082665643) (lf 131948912312336) (lf 102816082665643) (lf 102816082665643)) (node (lf 131405666967755) (lf 1135023662652194900) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449731119) (lf 7231952413996934955016) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161207443) (lf 963877533915988008) (lf 7231952437086679138354) (lf 14161207443)) (node (lf 3959873587) (lf 6715389554328785485864) (lf 3959873587) (lf 3959873587)) (node (lf 5704933445) (lf 1004400584444756004) (lf 5704933445) (lf 5704933445)) (node (lf 16712130745) (lf 936830091722620948) (lf 16712130745) (lf 16712130745))) (node (node (lf 51131384569877) (lf 116561319460936) (lf 990895279363031100) (lf 51131384569877)) (node (lf 136351858475176) (lf 9150368781461153497132) (lf 136351858475176) (lf 136351858475176)) (node (lf 53332555767837) (lf 1004410480989077554) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056889) (lf 6567806592340562624548) (lf 1056889) (lf 1056889))) (node (node (lf 8412490009117514285188) (lf 954855485616750608) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1614019) (lf 9298113871936450363438) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 1044957723861254236) (lf 15369543845) (lf 15369543845)) (node (lf 3375425) (lf 8560226089090658467876) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 6936804525309719674918) (lf 1597573)) (node (lf 8486322024707295297670) (lf 837765192095219728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 963883583311200390) (lf 8855392018564662329398) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66527500754985) (lf 6272631650169745866760) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13624270987) (lf 107213658325027) (lf 1044932977064558640) (lf 13624270987)) (node (lf 59927477723179) (lf 6862963500321660567580) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535523123217) (lf 860290892048072712) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507192074449) (lf 882780301003620360) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10256777044238822162438) (lf 1080971124496269356) (lf 7748479288848530505784) (lf 10256777044238822162438)) (node (lf 4094107685) (lf 6863008542915004121128) (lf 4094107685) (lf 4094107685)) (node (lf 12618104422856248672326) (lf 1004400584578973734) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16846119099) (lf 8560117993903508357140) (lf 16846119099) (lf 16846119099))) (node (node (lf 270359) (lf 963886881576763476) (lf 8560226107782356140102) (lf 270359)) (node (lf 9224227824150620029082) (lf 8855364991469339918380) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778331) (lf 105015709368376) (lf 778331) (lf 778331)) (node (lf 3293449) (lf 6936777502612443775012) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3473755) (lf 882796793678037030) (lf 4630814725)) (node (lf 57728185999397) (lf 1135007169977434128) (lf 57728185999397) (lf 57728185999397)) (node (lf 6107553867) (lf 9298276008120105762874) (lf 6107553867) (lf 6107553867)) (node (lf 136904835899561) (lf 7231871349203642138632) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5301739535) (lf 113262784528400) (lf 1044938474622779440) (lf 5301739535)) (node (lf 11142328842871013425166) (lf 9297942725255005323292) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 16107839694) (lf 1004393986301149204) (lf 16107839694) (lf 16107839694)) (node (lf 16309182643) (lf 6567779561946705330196) (lf 16309182643) (lf 16309182643))) (node (node (lf 10805747849) (lf 1080959579020197934) (lf 8117477220718175928376) (lf 10805747849)) (node (lf 11437512781245968695318) (lf 1134999473396187176) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 67626072694859) (lf 882810541734133802) (lf 67626072694859) (lf 67626072694859)) (node (lf 140754468700348) (lf 882786898073387028) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 1564823) (lf 1080983770423492698) (lf 8560280157574954451026) (lf 1564823)) (node (lf 8389107741) (lf 6863008546213539004462) (lf 8389107741) (lf 8389107741)) (node (lf 1892581) (lf 1004417079266902084) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 828752498637864996) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4765048839) (lf 3211625) (lf 990885382684278826) (lf 4765048839)) (node (lf 128105521160329) (lf 1135020364117164048) (lf 128105521160329) (lf 128105521160329)) (node (lf 7315480645) (lf 136347495694408) (lf 7315480645) (lf 7315480645)) (node (lf 16846250155) (lf 891787497708060680) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035389090458612408328) (lf 1116999920441557020) (lf 990902974870536240) (lf 10035389090458612408328)) (node (lf 7583703087) (lf 954848889352650780) (lf 7583703087) (lf 7583703087)) (node (lf 120410953375891) (lf 945860935041040404) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130743) (lf 747678909252026388) (lf 16712130743) (lf 16712130743))) (node (node (lf 6107389979) (lf 1116992774085738550) (lf 7674737350748855124028) (lf 6107389979)) (node (lf 3825655849) (lf 1134999473396383784) (lf 3825655849) (lf 3825655849)) (node (lf 1810525) (lf 122609505796144) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 8560280123490093989908) (lf 2023663) (lf 2023663))) (node (node (lf 417827) (lf 819740897712504848) (lf 417827) (lf 417827)) (node (lf 3825606689) (lf 963865983540854830) (lf 3825606689) (lf 3825606689)) (node (lf 7315726437) (lf 1004423676739420234) (lf 7315726437) (lf 7315726437)) (node (lf 3391789) (lf 7674737337554715590692) (lf 3391789) (lf 3391789)))) (node (node (node (lf 40134926016521) (lf 3252619) (lf 7674728333653995716650) (lf 40134926016521)) (node (lf 129205167038635) (lf 1135039055815114768) (lf 129205167038635) (lf 129205167038635)) (node (lf 131405532717255) (lf 9298239996915272777818) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194287) (lf 7748461248061741924360) (lf 16175194287) (lf 16175194287))) (node (node (lf 7748434236364146507923) (lf 92365419733032) (lf 7674692309255023198258) (lf 7748434236364146507923)) (node (lf 133603213598867) (lf 7822194198753371848744) (lf 133603213598867) (lf 133603213598867)) (node (lf 51132995510293) (lf 1004406082002976804) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712016057) (lf 81371108605972) (lf 16712016057) (lf 16712016057))) (node (node (lf 10478164998020239958042) (lf 6443040835) (lf 8560181070686570725444) (lf 10478164998020239958042)) (node (lf 33539064422427) (lf 8855256905078282829868) (lf 33539064422427) (lf 33539064422427)) (node (lf 8389369941) (lf 1044940128856637490) (lf 8389369941) (lf 8389369941)) (node (lf 17249050873) (lf 7305676355290286866468) (lf 17249050873) (lf 17249050873))) (node (node (lf 30239724216359) (lf 1080956277062172688) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 8855419035764380090414) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 127558314983528) (lf 7047274567) (lf 7047274567)) (node (lf 3506497) (lf 8560280132286187012132) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 90117) (lf 3260741) (lf 801731996492890150) (lf 90117)) (node (lf 88859811120682653817520134) (lf 837764092583575568) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 116561454579844) (lf 1135002771931267118) (lf 116561454579844) (lf 116561454579844)) (node (lf 16577798375) (lf 6789068426640514777096) (lf 16577798375) (lf 16577798375))) (node (node (lf 11342520455) (lf 3539321) (lf 8560181056392919564330) (lf 11342520455)) (node (lf 6862972516324592599178) (lf 6862945485923151052828) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8191291231262545068174) (lf 9298276037806919712880) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040714415) (lf 7453331357280361742344) (lf 16040714415) (lf 16040714415))) (node (node (lf 5704491029) (lf 1116999921246863400) (lf 7674728338052042227762) (lf 5704491029)) (node (lf 8929061901273685835922) (lf 9150359772062875484200) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14295916693) (lf 909832139095752740) (lf 14295916693) (lf 14295916693)) (node (lf 8389615675) (lf 7674647256766074994708) (lf 8389615675) (lf 8389615675))) (node (node (lf 14832345243) (lf 136352529055816) (lf 909834884116725828) (lf 14832345243)) (node (lf 11585104750433446281242) (lf 8855274919476792344620) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 121510733455517) (lf 882810542673657912) (lf 121510733455517) (lf 121510733455517)) (node (lf 3187075) (lf 828752495148138532) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204363) (lf 3227987) (lf 8560118003799113007142) (lf 1204363)) (node (lf 57727112241189) (lf 981880382318559248) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259987013) (lf 9150666024534118629430) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500509225) (lf 7231862342004387381256) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11611119749) (lf 94568939094032) (lf 909828284765110320) (lf 11611119749)) (node (lf 11068316686594672508964) (lf 8043555121041219354652) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 7583965257) (lf 1004411577682149384) (lf 7583965257) (lf 7583965257)) (node (lf 140753663541456) (lf 7674755336560062316552) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 12282159251) (lf 95668450951214) (lf 7453367412465659838520) (lf 12282159251)) (node (lf 466965) (lf 9297978760649094119464) (lf 466965) (lf 466965)) (node (lf 16577650887) (lf 1004410480183771174) (lf 16577650887) (lf 16577650887)) (node (lf 8389500989) (lf 7674692292762348781588) (lf 8389500989) (lf 8389500989))) (node (node (lf 10551960966120767406094) (lf 1080980471888609364) (lf 7748569370736682729546) (lf 10551960966120767406094)) (node (lf 4094124077) (lf 9298113870836938735660) (lf 4094124077) (lf 4094124077)) (node (lf 1827023) (lf 1004411581171810364) (lf 1827023) (lf 1827023)) (node (lf 3522833) (lf 8117369123332002562084) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1220741) (lf 3440993) (lf 8117504232420335550502) (lf 1220741)) (node (lf 57728185999369) (lf 116553870278672) (lf 57728185999369) (lf 57728185999369)) (node (lf 129207314800843) (lf 1117005965339246664) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117020816129425576) (lf 765686706665242632) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 13892706439) (lf 13087014928) (lf 945863679390810160) (lf 13892706439)) (node (lf 855780147877691534) (lf 8855256896282189807644) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 50033618231379) (lf 1004400583371014164) (lf 50033618231379) (lf 50033618231379)) (node (lf 991317) (lf 7453223277486374420500) (lf 991317) (lf 991317))) (node (node (lf 1515669) (lf 1116999921649516590) (lf 8560226100085774745656) (lf 1515669)) (node (lf 101717107859607) (lf 9298086847040151207976) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439131) (lf 105015306240048) (lf 121510733439131) (lf 121510733439131)) (node (lf 974959) (lf 891794097328144404) (lf 974959) (lf 974959))) (node (node (lf 1318945) (lf 136350381572192) (lf 1318945) (lf 1318945)) (node (lf 139100906021021) (lf 8855256906177794457646) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925351) (lf 1044942878508122180) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 8117414159328276348964) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 6936804527508742930474) (lf 11208351879)) (node (lf 1044936279962468488) (lf 1135023662652096528) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7315628101) (lf 954876377143345230) (lf 7315628101) (lf 7315628101)) (node (lf 7584194605) (lf 1044909887320358920) (lf 7584194605) (lf 7584194605))) (node (node (lf 5570256915) (lf 878297596123529256) (lf 114356457701424) (lf 5570256915)) (node (lf 62125695672337) (lf 9298140883638609985564) (lf 62125695672337) (lf 62125695672337)) (node (lf 8929188018558074372242) (lf 122605479493652) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577650871) (lf 765693307761541140) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550627475) (lf 954870335869190202) (lf 8117477222917199183932) (lf 12550627475)) (node (lf 991289) (lf 6862972516317008347180) (lf 991289) (lf 991289)) (node (lf 6241869909) (lf 12818677808) (lf 6241869909) (lf 6241869909)) (node (lf 9445859000902036996286) (lf 6936723459416915230756) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1351717) (lf 1116978477548142608) (lf 1351717) (lf 1351717)) (node (lf 1441222253529661472) (lf 7822347324439237607470) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 7315693637) (lf 1044949475577888848) (lf 7315693637) (lf 7315693637)) (node (lf 3359031) (lf 7674755351953225105444) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155655) (lf 3211591) (lf 936839987327270950) (lf 155655)) (node (lf 100616656707719) (lf 963864884028997648) (lf 100616656707719) (lf 100616656707719)) (node (lf 47834058006599) (lf 837769592691966006) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911015) (lf 7453151213295266594824) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033385995) (lf 3416479) (lf 1044928579286925354) (lf 5033385995)) (node (lf 8633913991695749628042) (lf 8043537106642709839900) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1712209) (lf 860277697908342792) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 846751503984590856) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117108525670547) (lf 837764099630121004) (lf 909824988512075826) (lf 117108525670547)) (node (lf 466995) (lf 783718698971414568) (lf 466995) (lf 466995)) (node (lf 14832803989) (lf 1004418176631062564) (lf 14832803989) (lf 14832803989)) (node (lf 16980599019) (lf 6936804515414115024916) (lf 16980599019) (lf 16980599019))) (node (node (lf 14832378013) (lf 981897981551394894) (lf 8117513256112264724548) (lf 14832378013)) (node (lf 138001394393267) (lf 963864884029227052) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510666338460) (lf 909832140437930040) (lf 121510666338460) (lf 121510666338460)) (node (lf 3293443) (lf 909817289648767012) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 7674692302657953431590) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 1135002771930857488) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259986953) (lf 1135009369000837178) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205487591464) (lf 7748371176069194350600) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 11544002698) (lf 100066497314832) (lf 1044936275599491120) (lf 11544002698)) (node (lf 12684992683) (lf 9297933718055750565916) (lf 12684992683) (lf 12684992683)) (node (lf 7583965201) (lf 1004423672310235144) (lf 7583965201) (lf 7583965201)) (node (lf 942163) (lf 936823496532164616) (lf 942163) (lf 942163))) (node (node (lf 14429905047) (lf 963877534318641198) (lf 8560172056890246201400) (lf 14429905047)) (node (lf 303125) (lf 9150422822457658785832) (lf 303125) (lf 303125)) (node (lf 16711868629) (lf 1004423674323501094) (lf 16711868629) (lf 16711868629)) (node (lf 139105067049149) (lf 846758101054357524) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1564833) (lf 117660831187030) (lf 8560280153176907939914) (lf 1564833)) (node (lf 8389107771) (lf 9298140892434703007788) (lf 8389107771) (lf 8389107771)) (node (lf 12987084341976450695200) (lf 1004423675799896124) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3391773) (lf 7231952429390097743908) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 990883184735125542) (lf 13221666949)) (node (lf 128104447402149) (lf 131948912115728) (lf 128104447402149) (lf 128104447402149)) (node (lf 1053955576127045770) (lf 1117009263874179144) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8255283307) (lf 7674611221371986198536) (lf 8255283307) (lf 8255283307))) (node (node (lf 44531361898505) (lf 136352529055760) (lf 909835981346619440) (lf 44531361898505)) (node (lf 8781505959233624260750) (lf 837755299040804892) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020456222141603906) (lf 1004406080929234964) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147479) (lf 8560027921910960783380) (lf 8121147479) (lf 8121147479))) (node (node (lf 1515657) (lf 107214598111286) (lf 1044936275868319800) (lf 1515657)) (node (lf 7010591510958326464662) (lf 9298113868637915480104) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407855819) (lf 105015977410608) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105583) (lf 909808495837659156) (lf 2105583) (lf 2105583))) (node (node (lf 270353) (lf 1117024659922944112) (lf 270353) (lf 270353)) (node (lf 138551150198940) (lf 7822257252446690033710) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990891) (lf 1004418178912763974) (lf 1990891) (lf 1990891)) (node (lf 3326247) (lf 7453367401470543560740) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13356032135) (lf 3408241) (lf 7231970447087142141994) (lf 13356032135)) (node (lf 90068884532267570048622626) (lf 1135024762163740688) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 100949364644900102929465358) (lf 8855419056655101018196) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211023) (lf 8560090965708674318344) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013707411) (lf 107213658587176) (lf 120953527566384) (lf 12013707411)) (node (lf 7583703057) (lf 9298239962830412316700) (lf 7583703057) (lf 7583703057)) (node (lf 51132995625029) (lf 1004396186398179364) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259417144) (lf 882786895388868628) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14698373275) (lf 1116999922454822970) (lf 8560226102284798001212) (lf 14698373275)) (node (lf 136901614297257) (lf 7895990184446622285868) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725718605853) (lf 860290894866645042) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056893) (lf 8560036937906308562980) (lf 1056893) (lf 1056893))) (node (node (lf 125905424130181) (lf 837761893560287248) (lf 125905424130181) (lf 125905424130181)) (node (lf 581699) (lf 954858784957300782) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 1044957723190165586) (lf 6778560549) (lf 6778560549)) (node (lf 3391803) (lf 909817291930681380) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 6789203551122010554406) (lf 1138821)) (node (lf 8486322024707362447522) (lf 1116987273641295888) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 98531217821735768159698950) (lf 1116992771199664182) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266164902) (lf 8559955857719852957704) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1400971) (lf 3408255) (lf 936846584397054000) (lf 1400971)) (node (lf 59926672416811) (lf 9297915703657241051164) (lf 59926672416811) (lf 59926672416811)) (node (lf 5436465169) (lf 122604673695752) (lf 5436465169) (lf 5436465169)) (node (lf 62129454063665) (lf 7748515291257270468616) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 954848892909928580) (lf 1080958476085461027) (lf 7305757431078695960632) (lf 954848892909928580)) (node (lf 3422855189) (lf 8855220874082240544808) (lf 3422855189) (lf 3422855189)) (node (lf 1761367) (lf 122606553235492) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 7674674278363839266836) (lf 16846315707) (lf 16846315707))) (node (node (lf 14832607389) (lf 1080977173353726030) (lf 7674755370644922777670) (lf 14832607389)) (node (lf 138001260109979) (lf 1135001672419442732) (lf 138001260109979) (lf 138001260109979)) (node (lf 138553297895580) (lf 990896933730746424) (lf 138553297895580) (lf 138553297895580)) (node (lf 3482023) (lf 1044925280483147812) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 7748515307749944885286) (lf 4630585349)) (node (lf 26940786647049) (lf 100062001020944) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874249) (lf 9298140900131284402234) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915945) (lf 747672308155727880) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1140973579) (lf 10939334672) (lf 909830483788398640) (lf 1140973579)) (node (lf 26941189349415) (lf 783712103512260636) (lf 26941189349415) (lf 26941189349415)) (node (lf 62128917192721) (lf 860277698713649172) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880243) (lf 6125057704176870785044) (lf 16577880243) (lf 16577880243))) (node (node (lf 12416376969) (lf 95668451147822) (lf 8560181064089500958776) (lf 12416376969)) (node (lf 65424633258023) (lf 92365419773992) (lf 65424633258023) (lf 65424633258023)) (node (lf 16644751572) (lf 860288695306485802) (lf 16644751572) (lf 16644751572)) (node (lf 1153060609606779068) (lf 7748515297854340235284) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1564827) (lf 1135024766928781398) (lf 8560280156475442823248) (lf 1564827)) (node (lf 1024061) (lf 9150666019036560490540) (lf 1024061) (lf 1024061)) (node (lf 942183) (lf 1004411581708681284) (lf 942183) (lf 942183)) (node (lf 3359007) (lf 7748461263454904713252) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1543577607) (lf 3309923) (lf 882798990016774186) (lf 1543577607)) (node (lf 101716168319113) (lf 113256140750864) (lf 101716168319113) (lf 101716168319113)) (node (lf 6241787979) (lf 119853210615880) (lf 6241787979) (lf 6241787979)) (node (lf 16040943819) (lf 828737101985349640) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389090457605750792) (lf 963877533110681628) (lf 108858899480624) (lf 10035389090457605750792)) (node (lf 3288719401) (lf 1080949679992668188) (lf 3288719401) (lf 3288719401)) (node (lf 133605361361107) (lf 909832138022010900) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130803) (lf 7231871355800711905300) (lf 16712130803) (lf 16712130803))) (node (node (lf 3959660571) (lf 107214598307894) (lf 8117450201319434911804) (lf 3959660571)) (node (lf 9076653868811560468630) (lf 9298140890235679752232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 111063492804656) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056431) (lf 936830093601931284) (lf 2056431) (lf 2056431))) (node (node (lf 303139) (lf 756690501989793808) (lf 303139) (lf 303139)) (node (lf 1564855) (lf 9297996778346138517550) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 108864469827654) (lf 1990819) (lf 1990819)) (node (lf 3244331) (lf 8560172045895129923620) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40133315338247) (lf 3539313) (lf 846770195682263082) (lf 40133315338247)) (node (lf 96218878664843) (lf 136347495694352) (lf 96218878664843) (lf 96218878664843)) (node (lf 114912858300559) (lf 9150666041026793046100) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194347) (lf 7305739390291907379208) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013756563) (lf 981891932425502760) (lf 7305739413381651562546) (lf 12013756563)) (node (lf 102816619585683) (lf 6862963506918730334248) (lf 102816619585683) (lf 102816619585683)) (node (lf 46734814781461) (lf 860288694903832612) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249018089) (lf 945837291111579668) (lf 17249018089) (lf 17249018089))) (node (node (lf 10478020867438799962132) (lf 117660831105096) (lf 1044938474891575356) (lf 10478020867438799962132)) (node (lf 1531963) (lf 9297942734051098345516) (lf 1531963) (lf 1531963)) (node (lf 8389402717) (lf 891817741525762098) (lf 8389402717) (lf 8389402717)) (node (lf 8657969249) (lf 6789167521225479897124) (lf 8657969249) (lf 8657969249))) (node (node (lf 1026913085091496068) (lf 963862685005709328) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1630403) (lf 963865984212058158) (lf 1630403) (lf 1630403)) (node (lf 127558718357668) (lf 120959097733212) (lf 127558718357668) (lf 127558718357668)) (node (lf 3408193) (lf 936838889694953508) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3440975) (lf 7231952430489609371686) (lf 1138823)) (node (lf 1384489) (lf 95662343831568) (lf 1384489) (lf 1384489)) (node (lf 1035941177349128326) (lf 9150539923744552026166) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500738633) (lf 738665108900970504) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11476885643) (lf 107214597963811) (lf 97863783039024) (lf 11476885643)) (node (lf 33538393350181) (lf 774704902646890524) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192783) (lf 1004406080123928584) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419314385) (lf 7674737322161552801800) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1237139) (lf 1116987276527599660) (lf 8117414170323392626744) (lf 1237139)) (node (lf 4094107669) (lf 819747495990444072) (lf 4094107669) (lf 4094107669)) (node (lf 12618104422856248672278) (lf 860288695038050342) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298289549712696230074) (lf 828743702544842772) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270351) (lf 981901280086278228) (lf 936857581392625734) (lf 270351)) (node (lf 9224227824150619963546) (lf 8043735273822407524396) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778327) (lf 122607895412792) (lf 778327) (lf 778327)) (node (lf 3326217) (lf 7231925407792333471780) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122437) (lf 3490139) (lf 7674737338654227218470) (lf 1122437)) (node (lf 57727112224777) (lf 102259413696528) (lf 57727112224777) (lf 57727112224777)) (node (lf 7181393995) (lf 954876376337989704) (lf 7181393995) (lf 7181393995)) (node (lf 136905372803241) (lf 7305658325498614562824) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5301985295) (lf 116561319460880) (lf 103361341259824) (lf 5301985295)) (node (lf 96218744414351) (lf 7600878299267658596380) (lf 96218744414351) (lf 96218744414351)) (node (lf 16107839694) (lf 860280997248581652) (lf 16107839694) (lf 16107839694)) (node (lf 1126035163082014898) (lf 6789140490831622602772) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 12416458901) (lf 1080971124630487086) (lf 8560199078488010473528) (lf 12416458901)) (node (lf 11437512781245968597014) (lf 7822347321140702724136) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 104576584825608357357961242) (lf 1004410480452206634) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056887) (lf 7453376399873705295892) (lf 1056887) (lf 1056887))) (node (node (lf 1826967) (lf 1117012567442522202) (lf 1044956067077619804) (lf 1826967)) (node (lf 4094009373) (lf 819750794525327406) (lf 4094009373) (lf 4094009373)) (node (lf 1925349) (lf 945863686705791044) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 7231970443788607258660) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9597689991) (lf 3228009) (lf 1044928579018031146) (lf 9597689991)) (node (lf 828755251310133384) (lf 981901273039798288) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7315628107) (lf 138546787385416) (lf 7315628107) (lf 7315628107)) (node (lf 15772246187) (lf 909801896485978120) (lf 15772246187) (lf 15772246187))) (node (node (lf 1204243) (lf 1135014318951071772) (lf 111057922768944) (lf 1204243)) (node (lf 62125695688721) (lf 8855392004271011168284) (lf 62125695688721) (lf 62125695688721)) (node (lf 133605092909203) (lf 1004418175557320724) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880279) (lf 6567806583544469602324) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537361555) (lf 1116999922186387510) (lf 8117459208518689669180) (lf 10537361555)) (node (lf 8120639543) (lf 9150666016837537234984) (lf 8120639543) (lf 8120639543)) (node (lf 53332555817045) (lf 122609640030256) (lf 53332555817045) (lf 53332555817045)) (node (lf 2023647) (lf 990873289130475540) (lf 2023647) (lf 2023647))) (node (node (lf 1351843) (lf 85766739034128) (lf 1351843) (lf 1351843)) (node (lf 8657510449) (lf 95663954657326) (lf 8657510449) (lf 8657510449)) (node (lf 860261) (lf 1044946177043005514) (lf 860261) (lf 860261)) (node (lf 3359023) (lf 7748524313849688014884) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9740061023700435124228) (lf 3375481) (lf 8117450191423830261802) (lf 9740061023700435124228)) (node (lf 129204227498123) (lf 1135043453861691408) (lf 129204227498123) (lf 129204227498123)) (node (lf 113813078204559) (lf 9298276025712291807322) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943823) (lf 8560117987306438590472) (lf 16040943823) (lf 16040943823))) (node (node (lf 1220629) (lf 107213658783784) (lf 8117414167024857743410) (lf 1220629)) (node (lf 837769598262853778) (lf 7895981175048344272936) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6241820693) (lf 882810541331480612) (lf 6241820693) (lf 6241820693)) (node (lf 1153058410315186360) (lf 6789203541226405904404) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10537361557) (lf 13087014984) (lf 891820485607211076) (lf 10537361557)) (node (lf 32439015923739) (lf 9150404810258172526636) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820701) (lf 105015306715186) (lf 6241820701) (lf 6241820701)) (node (lf 17249050865) (lf 7674611236765148987428) (lf 17249050865) (lf 17249050865))) (node (node (lf 56628003282983) (lf 1116985074618007568) (lf 56628003282983) (lf 56628003282983)) (node (lf 5704851525) (lf 9150566940944269787182) (lf 5704851525) (lf 5704851525)) (node (lf 7047274535) (lf 6051198663690790535176) (lf 7047274535) (lf 7047274535)) (node (lf 3522881) (lf 990882085223497764) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 286725) (lf 3293509) (lf 828753594659766310) (lf 286725)) (node (lf 100617059377319) (lf 94562832187408) (lf 100617059377319) (lf 100617059377319)) (node (lf 125357547602052) (lf 9150666020136072118318) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638257863) (lf 6936642379230459625480) (lf 15638257863) (lf 15638257863))) (node (node (lf 11342520453) (lf 3187075) (lf 891806191956049962) (lf 11342520453)) (node (lf 8633913991695816810658) (lf 756690504137375772) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8781650092566125297806) (lf 105013293342740) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8855513644349823500462) (lf 7674692286165279014920) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182981046450943836164) (lf 1135014319756378152) (lf 8560172053591711318066) (lf 10182981046450943836164)) (node (lf 4094107699) (lf 9297933724652820332584) (lf 4094107699) (lf 4094107699)) (node (lf 121510330785989) (lf 1004413778584485924) (lf 121510330785989) (lf 121510330785989)) (node (lf 8255266875) (lf 7748434233061047418900) (lf 8255266875) (lf 8255266875))) (node (node (lf 10805813397) (lf 138551552344136) (lf 8117504248913009967172) (lf 10805813397)) (node (lf 11585104750433446215706) (lf 9297996777246626889772) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 139103053766813) (lf 1004410481391730744) (lf 139103053766813) (lf 139103053766813)) (node (lf 3195139) (lf 846766893926055972) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335435) (lf 3277139) (lf 828753598149492774) (lf 1335435)) (node (lf 31339370061863) (lf 95663954444304) (lf 31339370061863) (lf 31339370061863)) (node (lf 40136939708425) (lf 9298276005921082507318) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751488355205487820840) (lf 7305649318299359805448) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 94568470102148) (lf 107213926793232) (lf 936849882931986480) (lf 94568470102148)) (node (lf 11068532865974057410602) (lf 774704904257503260) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 5436416017) (lf 1004413776705437704) (lf 5436416017) (lf 5436416017)) (node (lf 1153054011731804368) (lf 909801898767892488) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14429642899) (lf 107214061240366) (lf 7674728341350577111096) (lf 14429642899)) (node (lf 4093943829) (lf 837761894499958824) (lf 4093943829) (lf 4093943829)) (node (lf 14430036119) (lf 1004411579695415334) (lf 14430036119) (lf 14430036119)) (node (lf 8389369917) (lf 7748479269057321205780) (lf 8389369917) (lf 8389369917))) (node (node (lf 1319067) (lf 1117009268907638868) (lf 8117504252211544850506) (lf 1319067)) (node (lf 4094124061) (lf 8855401020266358947884) (lf 4094124061) (lf 4094124061)) (node (lf 53332555735073) (lf 1004413780195098684) (lf 53332555735073) (lf 53332555735073)) (node (lf 3178773) (lf 8560090981101837107236) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1351813) (lf 3473761) (lf 8560226090190170095654) (lf 1351813)) (node (lf 89464347826477860678582280) (lf 117653516124176) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 120410416439435) (lf 1135020364117164104) (lf 120410416439435) (lf 120410416439435)) (node (lf 1117024664621465768) (lf 6936741458422261956616) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 13892968591) (lf 131952334995472) (lf 990899676335603760) (lf 13892968591)) (node (lf 1071961176664260774) (lf 9297978754052024352796) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 63227757764691) (lf 860288693830090772) (lf 63227757764691) (lf 63227757764691)) (node (lf 1024085) (lf 7674584206371291693076) (lf 1024085) (lf 1024085))) (node (node (lf 12416458889) (lf 1135002774548742190) (lf 936849884811231288) (lf 12416458889)) (node (lf 135802102669479) (lf 954855486422417448) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139083) (lf 122607492284464) (lf 138003542139083) (lf 138003542139083)) (node (lf 14093889000144529899614) (lf 7674755343157132083220) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 2214830097) (lf 136352529055840) (lf 2214830097) (lf 2214830097)) (node (lf 139100905906333) (lf 9150404811357684154414) (lf 139100905906333) (lf 139100905906333)) (node (lf 1990887) (lf 1044957722250641476) (lf 1990887) (lf 1990887)) (node (lf 3211559) (lf 8560136017098110894116) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355835527) (lf 3309933) (lf 7231952432688632627242) (lf 13355835527)) (node (lf 1044936279962452104) (lf 117654187327504) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1495245659191197764) (lf 8855392031758801862734) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 8389500973) (lf 74774038839304) (lf 8389500973) (lf 8389500973))) (node (node (lf 5570453523) (lf 878301994170105896) (lf 990907372917112880) (lf 5570453523)) (node (lf 3288670225) (lf 1080949679992864796) (lf 3288670225) (lf 3288670225)) (node (lf 8929206032956583854226) (lf 860278799299035172) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9150697582724241866934) (lf 801722100888240148) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698111123) (lf 102265520914490) (lf 8560199080687033729084) (lf 14698111123)) (node (lf 8120639529) (lf 783720897994670124) (lf 8120639529) (lf 8120639529)) (node (lf 51133398294557) (lf 14966161456) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105473) (lf 7231871364596804927524) (lf 2105473) (lf 2105473))) (node (node (lf 88255274378863047984037892) (lf 1134992876326060048) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441222253261226016) (lf 927837187193028654) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 7315693605) (lf 122609506025552) (lf 7315693605) (lf 7315693605)) (node (lf 3424567) (lf 7748542328248197529636) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155659) (lf 3293511) (lf 990883183661023270) (lf 155659)) (node (lf 127005875314855) (lf 981879282806915088) (lf 127005875314855) (lf 127005875314855)) (node (lf 47834057990151) (lf 8855274924974350483510) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781959) (lf 7674512142180183867400) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033517067) (lf 3506557) (lf 828760191729549360) (lf 5033517067)) (node (lf 1417261) (lf 756690505747988508) (lf 1417261) (lf 1417261)) (node (lf 5436465225) (lf 1004392885984198664) (lf 5436465225) (lf 5436465225)) (node (lf 62129722695729) (lf 7305793433487435923464) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10537312389) (lf 954870334929666092) (lf 936846586276347954) (lf 10537312389)) (node (lf 4094058533) (lf 7822203205952626606120) (lf 4094058533) (lf 4094058533)) (node (lf 14295802005) (lf 990896932388569124) (lf 14295802005) (lf 14295802005)) (node (lf 16980599003) (lf 7231952420594004721684) (lf 16980599003) (lf 16980599003))) (node (node (lf 12684861589) (lf 113260637192270) (lf 8560235113882099269700) (lf 12684861589)) (node (lf 103916399583387) (lf 94564443029548) (lf 103916399583387) (lf 103916399583387)) (node (lf 1135028616763703452) (lf 1004413779926663224) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3318163) (lf 936838887815643172) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3408215) (lf 8560136018197622521894) (lf 1089541)) (node (lf 57728185999399) (lf 100060390408208) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874309) (lf 954865382027067450) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205353373736) (lf 8117306057544056471560) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 94568470102148) (lf 107214597963792) (lf 101162317971504) (lf 94568470102148)) (node (lf 12684992677) (lf 783712101901647900) (lf 12684992677) (lf 12684992677)) (node (lf 62128917192777) (lf 1044940126038065160) (lf 62128917192777) (lf 62128917192777)) (node (lf 942131) (lf 8117513223126915891208) (lf 942131) (lf 942131))) (node (node (lf 10134659209) (lf 981880387217866798) (lf 882806689282687032) (lf 10134659209)) (node (lf 1499191) (lf 927833887450136616) (lf 1499191) (lf 1499191)) (node (lf 1761493) (lf 122606687453222) (lf 1761493) (lf 1761493)) (node (lf 141304224522429) (lf 7305793440084505690132) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1826977) (lf 1080981569252753494) (lf 990902975944425546) (lf 1826977)) (node (lf 68723570860061) (lf 1080958476085887020) (lf 68723570860061) (lf 68723570860061)) (node (lf 106390194929471084095471648) (lf 1044940129527726140) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3473693) (lf 7305739405685070168100) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221798021) (lf 3162467) (lf 1044926380263669798) (lf 13221798021)) (node (lf 101716168335497) (lf 136347495497744) (lf 101716168335497) (lf 101716168335497)) (node (lf 1053962173196812426) (lf 1135023662652096584) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315742795) (lf 8560054936911655288840) (lf 7315742795) (lf 7315742795))) (node (node (lf 44533509398537) (lf 138549404860432) (lf 936857579513495600) (lf 44533509398537)) (node (lf 3288719405) (lf 8855274910680699322396) (lf 3288719405) (lf 3288719405)) (node (lf 102158438002440724053245970) (lf 882810540257738772) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147447) (lf 738671709997269012) (lf 8121147447) (lf 8121147447))) (node (node (lf 828750302433935496) (lf 927848737836482614) (lf 7305793462074738245692) (lf 828750302433935496)) (node (lf 9076653869361651925158) (lf 981877084186689576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 107764957872176) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105567) (lf 7748569341049868779540) (lf 2105567) (lf 2105567))) (node (node (lf 6509830161) (lf 1117024662070427760) (lf 6509830161) (lf 6509830161)) (node (lf 1135011022429847708) (lf 837765194645454894) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1925315) (lf 990900782491205702) (lf 1925315) (lf 1925315)) (node (lf 3424553) (lf 7674728330355460833316) (lf 3424553) (lf 3424553)))) (node (node (node (lf 7305658333200028598407) (lf 3457393) (lf 7453331375972059414570) (lf 7305658333200028598407)) (node (lf 90068884478223274941366282) (lf 1117012562409111568) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100949364644900102929432590) (lf 9298140914424935563348) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584210991) (lf 801715507710803976) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161191059) (lf 927848736896958504) (lf 127550597431344) (lf 14161191059)) (node (lf 91882494582086001678942224) (lf 9298275991627431346204) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6241820755) (lf 105014366699556) (lf 6241820755) (lf 6241820755)) (node (lf 16712130793) (lf 891794094777827348) (lf 16712130793) (lf 16712130793))) (node (node (lf 8043618171440365453450) (lf 113260637044808) (lf 936852083834486844) (lf 8043618171440365453450)) (node (lf 16711622839) (lf 783720899605282860) (lf 16711622839) (lf 16711622839)) (node (lf 6510321749) (lf 1004406082942500914) (lf 6510321749) (lf 6510321749)) (node (lf 8658034801) (lf 747687705345048612) (lf 8658034801) (lf 8658034801))) (node (node (lf 774711505958748292) (lf 92363808899088) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 614467) (lf 8855392014166615818286) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 122609640243282) (lf 15638241477) (lf 15638241477)) (node (lf 3440955) (lf 7748569349845961801764) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 8560090982201348735014) (lf 1204357)) (node (lf 8486285992611741450374) (lf 1135001672419213328) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118211393151111) (lf 927841585239539766) (lf 118211393151111) (lf 118211393151111)) (node (lf 1908841) (lf 666607518889443336) (lf 1908841) (lf 1908841))) (node (node (lf 1663115) (lf 3473791) (lf 945853783786012720) (lf 1663115)) (node (lf 33538124898341) (lf 6420241642551826022428) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750412361) (lf 860285394489851912) (lf 53331750412361) (lf 53331750412361)) (node (lf 111225898279995991998988336) (lf 8117450172732132589576) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1237015) (lf 1080958479508570156) (lf 7453331383668640809016) (lf 1237015)) (node (lf 417829) (lf 9150368779262130241576) (lf 417829) (lf 417829)) (node (lf 47834326425623) (lf 122606686961702) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846250203) (lf 7748461254658811691028) (lf 16846250203) (lf 16846250203))) (node (node (lf 8117414157133615939732) (lf 1117005970372755534) (lf 7748569368537659473990) (lf 8117414157133615939732)) (node (lf 7010609527555859234970) (lf 7822347323339725979692) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1826911) (lf 1004423675531460664) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 90167201628196) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 8117450189224807006246) (lf 2483200005)) (node (lf 57727649128485) (lf 1080963973643681808) (lf 57727649128485) (lf 57727649128485)) (node (lf 12101532530700077023240) (lf 1135009369001033786) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 136905372803301) (lf 6789149491433807593480) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1140973575) (lf 13086818320) (lf 936852081955274800) (lf 1140973575)) (node (lf 11142049619144025096206) (lf 8855220867485170778140) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 16107839694) (lf 1004392886789505044) (lf 16107839694) (lf 16107839694)) (node (lf 16846315731) (lf 6272631656766815633428) (lf 16846315731) (lf 16846315731))) (node (node (lf 1237129) (lf 95663954616366) (lf 891813888537444408) (lf 1237129)) (node (lf 11437233557518980268054) (lf 1080956277062434856) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1794139) (lf 860290894329774122) (lf 1794139) (lf 1794139)) (node (lf 1153060609606779068) (lf 8117450179329202356244) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1826971) (lf 119857706958938) (lf 990906274479308880) (lf 1826971)) (node (lf 4094009373) (lf 9298239971626505338924) (lf 4094009373) (lf 4094009373)) (node (lf 942187) (lf 909834889686761540) (lf 942187) (lf 942187)) (node (lf 3440927) (lf 8117396144929766834212) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617319431) (lf 3342691) (lf 891806189405732906) (lf 2617319431)) (node (lf 128105521160357) (lf 1080977167783411728) (lf 128105521160357) (lf 128105521160357)) (node (lf 7315529803) (lf 1080983764853276744) (lf 7315529803) (lf 7315529803)) (node (lf 16040943787) (lf 846751500763267080) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389090458612408334) (lf 981891931620196380) (lf 936859778536783920) (lf 10035389090458612408334)) (node (lf 26941189333009) (lf 1116978477548503068) (lf 26941189333009) (lf 26941189333009)) (node (lf 120410819158163) (lf 1004413777510744084) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130791) (lf 7748380189865518874644) (lf 16712130791) (lf 16712130791))) (node (node (lf 6107144219) (lf 1080963977066709046) (lf 8560172059089269456956) (lf 6107144219)) (node (lf 1515577) (lf 1080956277062631464) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 122609103093808) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056415) (lf 8117513229723985657876) (lf 2056415) (lf 2056415))) (node (node (lf 319523) (lf 774704900767711248) (lf 319523) (lf 319523)) (node (lf 1564847) (lf 927837185985019950) (lf 1564847) (lf 1564847)) (node (lf 8929278100447367282850) (lf 122608834936902) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309867) (lf 882795694166409252) (lf 3309867) (lf 3309867)))) (node (node (node (lf 22541129293829) (lf 3277173) (lf 7305793452179133595690) (lf 22541129293829)) (node (lf 129204361732267) (lf 138546787385360) (lf 129204361732267) (lf 129204361732267)) (node (lf 131405666967751) (lf 9298239993616737894484) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194343) (lf 7453313342881852227592) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161240211) (lf 92365419511843) (lf 7674674294856513683506) (lf 14161240211)) (node (lf 133603213631667) (lf 774711499716657192) (lf 133603213631667) (lf 133603213631667)) (node (lf 5704933397) (lf 1004403882979688484) (lf 5704933397) (lf 5704933397)) (node (lf 141303956185273) (lf 990873288056373268) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10478164982626875818004) (lf 119859854393416) (lf 7674737355146901635140) (lf 10478164982626875818004)) (node (lf 33539064487979) (lf 819749695013699628) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321693) (lf 1004411580500721714) (lf 6510321693) (lf 6510321693)) (node (lf 1056881) (lf 6936741473815424745508) (lf 1056881) (lf 1056881))) (node (node (lf 1026915284114751620) (lf 981877083783626768) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663171) (lf 8855401021365870575662) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 122610311331932) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 8117513238520078680100) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 7305739406784581795878) (lf 1204359)) (node (lf 26940786663461) (lf 927837185984806928) (lf 26940786663461) (lf 26940786663461)) (node (lf 1035945575395639430) (lf 8855401025763917086774) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642313) (lf 6567779555349635563528) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624369291) (lf 107212852920336) (lf 846777889042399280) (lf 13624369291)) (node (lf 59926672416805) (lf 7600833263271384809500) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750412305) (lf 882810539452432392) (lf 53331750412305) (lf 53331750412305)) (node (lf 1153054011731804368) (lf 8117459179931387346952) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1237127) (lf 1116999921515298860) (lf 8560136028093227171896) (lf 1237127)) (node (lf 499769) (lf 7822239234749645635624) (lf 499769) (lf 499769)) (node (lf 12618104422856248573974) (lf 1004403883113906214) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2072701) (lf 7231970434992514236436) (lf 2072701) (lf 2072701))) (node (node (lf 221207) (lf 116554675683363) (lf 8117513257211776352326) (lf 221207)) (node (lf 9224227823600260169882) (lf 954857685445673004) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778319) (lf 882810542942093372) (lf 778319) (lf 778319)) (node (lf 3375377) (lf 7305712384087305895972) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 7674755353052736733222) (lf 10000343173)) (node (lf 31339370061833) (lf 1080966172666970128) (lf 31339370061833) (lf 31339370061833)) (node (lf 6107521035) (lf 963883575726948424) (lf 6107521035) (lf 6107521035)) (node (lf 1117024664621465828) (lf 7674593206973476683784) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11745222795) (lf 117660831105040) (lf 891820483057057840) (lf 11745222795)) (node (lf 131403384971431) (lf 7822239228152575868956) (lf 131403384971431) (lf 131403384971431)) (node (lf 16107839694) (lf 105013292957716) (lf 16107839694) (lf 16107839694)) (node (lf 1024115) (lf 6936714443421567451156) (lf 1024115) (lf 1024115))) (node (node (lf 1319061) (lf 1116988373152940067) (lf 909828287046959160) (lf 1319061)) (node (lf 101717107957927) (lf 927833888658145320) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357895706) (lf 1044940128319766570) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056879) (lf 7674737328758622568468) (lf 1056879) (lf 1056879))) (node (node (lf 1564815) (lf 1135026965952036954) (lf 1564815) (lf 1564815)) (node (lf 8389107741) (lf 7822239238048180518958) (lf 8389107741) (lf 8389107741)) (node (lf 1990885) (lf 1004418178778546244) (lf 1990885) (lf 1990885)) (node (lf 3227941) (lf 7305757420083579682852) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134560903) (lf 3309929) (lf 93465736511530) (lf 10134560903)) (node (lf 1044936279962468516) (lf 116554675683344) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6241787973) (lf 1117024657037197384) (lf 6241787973) (lf 6241787973)) (node (lf 1126030764498567338) (lf 936823494652854280) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 3422724115) (lf 774711505823563816) (lf 945870276460675120) (lf 3422724115)) (node (lf 3288703017) (lf 9298113862040845713436) (lf 3288703017) (lf 3288703017)) (node (lf 133605361344659) (lf 1004423673115541524) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880247) (lf 6789167512429386874900) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537361547) (lf 1135014320695902262) (lf 8560181066288524214332) (lf 10537361547)) (node (lf 3825655849) (lf 9298239969427482083368) (lf 3825655849) (lf 3825655849)) (node (lf 6510321755) (lf 120959097602096) (lf 6510321755) (lf 6510321755)) (node (lf 2023615) (lf 1044916484659019796) (lf 2023615) (lf 2023615))) (node (node (lf 1368227) (lf 927827290380009488) (lf 1368227) (lf 1368227)) (node (lf 1441184869865881632) (lf 1080959575597318190) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 7047258181) (lf 1044957722653294666) (lf 7047258181) (lf 7047258181)) (node (lf 3408175) (lf 8117459195324550135844) (lf 3408175) (lf 3408175)))) (node (node (node (lf 79791760605864921497911300) (lf 3424633) (lf 8560172049193664806954) (lf 79791760605864921497911300)) (node (lf 102816082649227) (lf 6346436651858344083484) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532717199) (lf 1117024657037197408) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943791) (lf 828737105475076104) (lf 16040943791) (lf 16040943791))) (node (node (lf 1946329107) (lf 1080956280485314600) (lf 8560136024794692288562) (lf 1946329107)) (node (lf 1089973376620322978) (lf 8043555127638289121320) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5704818709) (lf 1004410480049553444) (lf 5704818709) (lf 5704818709)) (node (lf 2056315) (lf 6936777493816350752788) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186389) (lf 131952334995528) (lf 7674755369545411149892) (lf 103914386186389)) (node (lf 67623924949035) (lf 9297978762848117375020) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718556701) (lf 122607492759602) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249018097) (lf 8560054952304818077732) (lf 17249018097) (lf 17249018097))) (node (node (lf 56628540203047) (lf 1134999473395925008) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115941660810297348) (lf 9298140893534214635566) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798631) (lf 6124985639985762959368) (lf 7986798631) (lf 7986798631)) (node (lf 3547567) (lf 1044925280752042020) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548869) (lf 3342661) (lf 846767993437683750) (lf 548869)) (node (lf 96218610196615) (lf 927836086473162768) (lf 96218610196615) (lf 96218610196615)) (node (lf 1026937276495052932) (lf 9298239972726016966702) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257831) (lf 7231790284410349322248) (lf 15638257831) (lf 15638257831))) (node (node (lf 92368171745412) (lf 3219847) (lf 8117504234619358806058) (lf 92368171745412)) (node (lf 8633859947400709554314) (lf 7600815248872875294748) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8781650092566125265038) (lf 860268901815189512) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1974385) (lf 8117414143935113560072) (lf 1974385) (lf 1974385))) (node (node (lf 10537312403) (lf 783720904101576748) (lf 882803390747803698) (lf 10537312403)) (node (lf 3825623077) (lf 6715398561528040243240) (lf 3825623077) (lf 3825623077)) (node (lf 117112149942421) (lf 1004417077119418404) (lf 117112149942421) (lf 117112149942421)) (node (lf 8255135803) (lf 8560090972305744085012) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506840682645) (lf 954876383787122766) (lf 8560226106682844512324) (lf 121506840682645)) (node (lf 103916399648939) (lf 927836086473392172) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053717661) (lf 891817741928415288) (lf 139103053717661) (lf 139103053717661)) (node (lf 3219847) (lf 882795691481890852) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597579) (lf 3293523) (lf 7231970444888118886438) (lf 1597579)) (node (lf 26940786663433) (lf 1080959575597105168) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874311) (lf 102261024423994) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807456308923179341512744) (lf 7453223270889304653832) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10470113412) (lf 95668450738192) (lf 945857082320945200) (lf 10470113412)) (node (lf 103915460059301) (lf 8855211860285916020764) (lf 103915460059301) (lf 103915460059301)) (node (lf 7584096337) (lf 1004417075240370184) (lf 7584096337) (lf 7584096337)) (node (lf 140753663492304) (lf 8117504215927661133832) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 12282159239) (lf 927848737299611694) (lf 7748515317645549535288) (lf 12282159239)) (node (lf 499749) (lf 837761896110571560) (lf 499749) (lf 499749)) (node (lf 16577650839) (lf 1004413778718703654) (lf 16577650839) (lf 16577650839)) (node (lf 68726792364093) (lf 8117414150532183326740) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1319063) (lf 1135023667417153620) (lf 8560226109981379395658) (lf 1319063)) (node (lf 8389107771) (lf 981879283209945132) (lf 8389107771) (lf 8389107771)) (node (lf 12987084341976450695248) (lf 1004418178241675324) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3326229) (lf 801730900873592868) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1613957) (lf 3490145) (lf 936839989206581286) (lf 1613957)) (node (lf 101716168335525) (lf 119852807815184) (lf 101716168335525) (lf 101716168335525)) (node (lf 1053962173398212802) (lf 116554675683400) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1117024664621449384) (lf 7231889363602151653384) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 927837190347636870) (lf 131954482479120) (lf 1044942872669356080) (lf 927837190347636870)) (node (lf 1071961176664260750) (lf 837755297430192156) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 63228026200147) (lf 1004403881905946644) (lf 63228026200147) (lf 63228026200147)) (node (lf 13724936103172049240148) (lf 7748371182666264117268) (lf 13724936103172049240148) (lf 13724936103172049240148))) (node (node (lf 1319049) (lf 1135014320159031342) (lf 8560280143281303289912) (lf 1319049)) (node (lf 100617327796375) (lf 8855392010868080934952) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733373595) (lf 105015708942384) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105595) (lf 8117477200926966628372) (lf 2105595) (lf 2105595))) (node (node (lf 270365) (lf 138549404860512) (lf 270365) (lf 270365)) (node (lf 103916332482716) (lf 9297978763947629002798) (lf 103916332482716) (lf 103916332482716)) (node (lf 1892547) (lf 107764958199876) (lf 1892547) (lf 1892547)) (node (lf 3227943) (lf 846766897147379748) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208417415) (lf 3285391) (lf 7453313361573549899818) (lf 11208417415)) (node (lf 1400875) (lf 1080981565829988368) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 963886874932985940) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623630630956) (lf 7231925392399170682888) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10134659219) (lf 878304193193394216) (lf 115455969345584) (lf 10134659219)) (node (lf 7583703081) (lf 1116978477548699676) (lf 7583703081) (lf 7583703081)) (node (lf 8929206034056095482002) (lf 1004393987374891044) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 828743699055116308) (lf 2039929) (lf 2039929))) (node (node (lf 12550627467) (lf 107214866743354) (lf 909830486070214716) (lf 12550627467)) (node (lf 8120639529) (lf 7600842279266732589100) (lf 8120639529) (lf 8120639529)) (node (lf 8389369947) (lf 860288695843356722) (lf 8389369947) (lf 8389369947)) (node (lf 8658067569) (lf 7674593222366639472676) (lf 8658067569) (lf 8658067569))) (node (node (lf 95119098552453) (lf 774711497837576208) (lf 95119098552453) (lf 95119098552453)) (node (lf 1597507) (lf 9150512897748741242926) (lf 1597507) (lf 1597507)) (node (lf 827461) (lf 1004423677276291154) (lf 827461) (lf 827461)) (node (lf 3506487) (lf 8117477209723059650596) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 1044926379994775590) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 94564442800144) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217785703672605851654) (lf 100062001168438) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781927) (lf 7748299118475156291592) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171595) (lf 3359103) (lf 846774590507466800) (lf 1171595)) (node (lf 26941055131685) (lf 8855193845887406506012) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510223439) (lf 1004393985495842824) (lf 6510223439) (lf 6510223439)) (node (lf 70926084186161) (lf 7453367386077380771848) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14295474325) (lf 94568939520044) (lf 1044932977333436466) (lf 14295474325)) (node (lf 4094058517) (lf 8043564134837543878696) (lf 4094058517) (lf 4094058517)) (node (lf 121510330671253) (lf 1044940127917113380) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980598971) (lf 7305739396888977145876) (lf 16980598971) (lf 16980598971))) (node (node (lf 14832345237) (lf 113262784675918) (lf 8560280149878373056580) (lf 14832345237)) (node (lf 138001394393259) (lf 1080958476085690412) (lf 138001394393259) (lf 138001394393259)) (node (lf 138553297944732) (lf 945860937456959544) (lf 138553297944732) (lf 138553297944732)) (node (lf 3326211) (lf 945846087204601892) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 846767996659007526) (lf 1409359877)) (node (lf 57727112241161) (lf 927841584031383568) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120437257) (lf 8855392020763685584954) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803303) (lf 8560027915313891016712) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11544002692) (lf 102265520603152) (lf 882808885621522480) (lf 11544002692)) (node (lf 103365704237220) (lf 7600842270470639566876) (lf 103365704237220) (lf 103365704237220)) (node (lf 53331750363153) (lf 105012488142856) (lf 53331750363153) (lf 53331750363153)) (node (lf 7718199347) (lf 8560280116893024223240) (lf 7718199347) (lf 7718199347))) (node (node (lf 12416376981) (lf 981891932828155950) (lf 7674737348549831868472) (lf 12416376981)) (node (lf 31339772796967) (lf 954855485617012776) (lf 31339772796967) (lf 31339772796967)) (node (lf 2040023) (lf 122606955397162) (lf 2040023) (lf 2040023)) (node (lf 140754468946140) (lf 7453367392674450538516) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1269911) (lf 1080981571400237142) (lf 1044946171472969802) (lf 1269911)) (node (lf 499757) (lf 1116987273641721900) (lf 499757) (lf 499757)) (node (lf 12987084341976450596896) (lf 105015977803836) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3490077) (lf 7453313358275015016484) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3195235) (lf 828755793683021866) (lf 1105927)) (node (lf 128105521160359) (lf 138546787188752) (lf 128105521160359) (lf 128105521160359)) (node (lf 8634058124478159274122) (lf 117654187327560) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742763) (lf 765686710691774472) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035244966473436872712) (lf 107212853280796) (lf 945864778902454320) (lf 10035244966473436872712)) (node (lf 26941189365777) (lf 9297996768450533867548) (lf 26941189365777) (lf 26941189365777)) (node (lf 102158438020455122562727954) (lf 1004410478975811604) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986798679) (lf 747678905225494548) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269787) (lf 981891933365026870) (lf 7453367414664683094076) (lf 1269787)) (node (lf 9076653869361651925142) (lf 8855419032465845207080) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 122608700391472) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105535) (lf 8117504222524730900500) (lf 2105535) (lf 2105535))) (node (node (lf 794657) (lf 1135039060579942512) (lf 794657) (lf 794657)) (node (lf 138551150084252) (lf 8855274920576303972398) (lf 138551150084252) (lf 138551150084252)) (node (lf 1925283) (lf 1004423676470984774) (lf 1925283) (lf 1925283)) (node (lf 3162411) (lf 7748515306650433257508) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3482023) (lf 7674692304856976687146) (lf 1122313)) (node (lf 90068884532266470469812234) (lf 1135026961187029008) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912858300615) (lf 1080980466318442580) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449960495) (lf 6936804508817045258248) (lf 7449960495) (lf 7449960495))) (node (node (lf 12013723795) (lf 954870334661230632) (lf 6936804531906789441586) (lf 12013723795)) (node (lf 1466419) (lf 6420241649148895789096) (lf 1466419) (lf 1466419)) (node (lf 51132995624981) (lf 860285396368900132) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775456441) (lf 909808493555744788) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1286173) (lf 113262784528456) (lf 8560280145480326545468) (lf 1286173)) (node (lf 16711622825) (lf 8855220876281263800364) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057749) (lf 882810542271004722) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658034785) (lf 765702099828031524) (lf 8658034785) (lf 8658034785))) (node (node (lf 1026915284316102818) (lf 927833887449874448) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 680003) (lf 9150539919346505515054) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 1044956072647655516) (lf 15638241445) (lf 15638241445)) (node (lf 3350935) (lf 8117504231320823922724) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 801732000385220646) (lf 1335429)) (node (lf 8486322021408760414342) (lf 819750793317302288) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035945575865442498) (lf 954863183003811894) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66527500755017) (lf 6125057697579801018376) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11476787339) (lf 3506559) (lf 990889780730806320) (lf 11476787339)) (node (lf 59926403964965) (lf 6715389547731715719196) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843434569) (lf 860288693024784392) (lf 62127843434569) (lf 62127843434569)) (node (lf 111225898279995991730552880) (lf 8560172030501967134728) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5838921751) (lf 1080958476085649452) (lf 7674692312553558081592) (lf 5838921751)) (node (lf 417813) (lf 9297942731852075089960) (lf 417813) (lf 417813)) (node (lf 65426781003799) (lf 860285396503117862) (lf 65426781003799) (lf 65426781003799)) (node (lf 16846250171) (lf 8117396136133673811988) (lf 16846250171) (lf 16846250171))) (node (node (lf 270363) (lf 1135020368882270286) (lf 8117504250012521594950) (lf 270363)) (node (lf 9224227824150620029098) (lf 927836087681400876) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794719) (lf 1044940129259290680) (lf 794719) (lf 794719)) (node (lf 3211529) (lf 6789203550022498926628) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 8560172046994641551398) (lf 4630683653)) (node (lf 31338833158153) (lf 1116992771199516688) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663051) (lf 9298239979323086733370) (lf 1663051) (lf 1663051)) (node (lf 132506789388457) (lf 6936723444023752441864) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3154255887) (lf 113260637044752) (lf 990895278289027120) (lf 3154255887)) (node (lf 11142328842871013457934) (lf 9150368772665060474908) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1712334) (lf 860278798225293332) (lf 1712334) (lf 1712334)) (node (lf 16846315699) (lf 738671705970737172) (lf 16846315699) (lf 16846315699))) (node (node (lf 1515671) (lf 107214061436974) (lf 7674755362948341383224) (lf 1515671)) (node (lf 11437512781245968695334) (lf 1116985074618269736) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 51133398278219) (lf 1004406082405629994) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104999932092) (lf 8560172037099036901396) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 1237135) (lf 119859854442586) (lf 1044949470007853136) (lf 1237135)) (node (lf 8389107757) (lf 9298276000423524368428) (lf 8389107757) (lf 8389107757)) (node (lf 106994141370981130044981282) (lf 1004413780731969604) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 8560118002699601379364) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764803079) (lf 3178857) (lf 936842186350526506) (lf 4764803079)) (node (lf 128104447385737) (lf 1117005965339246608) (lf 128104447385737) (lf 128104447385737)) (node (lf 6241738821) (lf 131948912312392) (lf 6241738821) (lf 6241738821)) (node (lf 16846250187) (lf 882780298319101960) (lf 16846250187) (lf 16846250187))) (node (node (lf 82209907429036952849072136) (lf 107212853477404) (lf 945866977925742640) (lf 82209907429036952849072136)) (node (lf 3288719377) (lf 1134992876326420508) (lf 3288719377) (lf 3288719377)) (node (lf 133605361377491) (lf 1004417076045676564) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130775) (lf 8560036929110215540756) (lf 16712130775) (lf 16712130775))) (node (node (lf 3959644171) (lf 1080971125167358006) (lf 882808888305942588) (lf 3959644171)) (node (lf 466999) (lf 1116985074618466344) (lf 466999) (lf 466999)) (node (lf 9224371956382669815962) (lf 114362027737136) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056383) (lf 8560235087493820203028) (lf 2056383) (lf 2056383))) (node (node (lf 352291) (lf 783712100156669968) (lf 352291) (lf 352291)) (node (lf 4094107697) (lf 954858784151896110) (lf 4094107697) (lf 4094107697)) (node (lf 1876069) (lf 1004417079669555274) (lf 1876069) (lf 1876069)) (node (lf 3326251) (lf 7453376408669798318116) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40133315338245) (lf 3309941) (lf 7453367404769078444074) (lf 40133315338245)) (node (lf 102815948431499) (lf 1117024657037197328) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912858267791) (lf 1135026961187078234) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194319) (lf 7674674271766769500168) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161436819) (lf 92369916264488) (lf 828760195219259442) (lf 14161436819)) (node (lf 133602945163411) (lf 7600833269868454576168) (lf 133602945163411) (lf 133602945163411)) (node (lf 6241820741) (lf 860290893927120932) (lf 6241820741) (lf 6241820741)) (node (lf 17249018041) (lf 1044916484390125588) (lf 17249018041) (lf 17249018041))) (node (node (lf 85837127663781805736280084) (lf 6443040803) (lf 8117459212916736180292) (lf 85837127663781805736280084)) (node (lf 33539064487963) (lf 819749696624312364) (lf 33539064487963) (lf 33539064487963)) (node (lf 68725987057693) (lf 990896933328093234) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056865) (lf 7231889378995314442276) (lf 1056865) (lf 1056865))) (node (node (lf 1368103) (lf 92365419511824) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 9150548926545760272430) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 127556167499880) (lf 7986815079) (lf 7986815079)) (node (lf 3473729) (lf 945846088949710884) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335431) (lf 3490127) (lf 7453313359374526644262) (lf 1335431)) (node (lf 31338833174565) (lf 954858784151683088) (lf 31338833174565) (lf 31338833174565)) (node (lf 8486466157489704943750) (lf 1080963973644025910) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642281) (lf 6789140484234552836104) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624500363) (lf 92369915805712) (lf 882806686598234160) (lf 13624500363)) (node (lf 59927477755949) (lf 7822194192156302082076) (lf 59927477755949) (lf 59927477755949)) (node (lf 62127843434513) (lf 1004410478170505224) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663541480) (lf 8560181037701221892104) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1499287) (lf 819750800632234030) (lf 846777892263657528) (lf 1499287)) (node (lf 3825508373) (lf 819747497601056808) (lf 3825508373) (lf 3825508373)) (node (lf 14430134471) (lf 860290894061338662) (lf 14430134471) (lf 14430134471)) (node (lf 68727731888189) (lf 7305757411287486660628) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 221199) (lf 116554675683395) (lf 8560280150977884684358) (lf 221199)) (node (lf 1548349) (lf 8855392013067104190508) (lf 1548349) (lf 1548349)) (node (lf 1827035) (lf 1004410481660166204) (lf 1827035) (lf 1827035)) (node (lf 3457297) (lf 7453286336677250744356) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 909818391442309158) (lf 11074084997)) (node (lf 57728186064937) (lf 1135009369000722448) (lf 57728186064937) (lf 57728186064937)) (node (lf 50033081278475) (lf 113256140750920) (lf 50033081278475) (lf 50033081278475)) (node (lf 9150666052579048063144) (lf 8117315064743311228936) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13892706443) (lf 119859854393360) (lf 909834881834975280) (lf 13892706443)) (node (lf 131403384971407) (lf 7896026204447548293148) (lf 131403384971407) (lf 131403384971407)) (node (lf 1966289) (lf 122605479002132) (lf 1966289) (lf 1966289)) (node (lf 8389599317) (lf 7231862348601457147924) (lf 8389599317) (lf 8389599317))) (node (node (lf 12416360585) (lf 1116988376039227438) (lf 7748569360841078079544) (lf 12416360585)) (node (lf 101717107957911) (lf 8855364989270316662824) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 105014769844266) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007735) (lf 8117459186528457113620) (lf 1007735) (lf 1007735))) (node (node (lf 1826959) (lf 131952334995552) (lf 1826959) (lf 1826959)) (node (lf 103916399599773) (lf 7896026214343152943150) (lf 103916399599773) (lf 103916399599773)) (node (lf 1876163) (lf 990899682979577924) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 7453331372673524531236) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3342697) (lf 6789203553321033809962) (lf 11208302727)) (node (lf 1044928033423917192) (lf 1080980466318344208) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7315529797) (lf 1135039055815114824) (lf 7315529797) (lf 7315529797)) (node (lf 8389501035) (lf 945830694041813000) (lf 8389501035) (lf 8389501035))) (node (node (lf 5570207763) (lf 878296496611885096) (lf 990906273405468720) (lf 5570207763)) (node (lf 3288702993) (lf 963856088607408156) (lf 3288702993) (lf 3288702993)) (node (lf 8929206034056162730178) (lf 1044940126843371540) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577781975) (lf 6936741465019331723284) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550643867) (lf 107214866546746) (lf 891816087560699964) (lf 12550643867)) (node (lf 8120639543) (lf 9298275998224501112872) (lf 8120639543) (lf 8120639543)) (node (lf 68725987057755) (lf 122610311200816) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958111) (lf 747687701318516772) (lf 1958111) (lf 1958111))) (node (node (lf 1400995) (lf 85768349646864) (lf 1400995) (lf 1400995)) (node (lf 1441222253529727024) (lf 1116988373153153070) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 7047258149) (lf 122609103372362) (lf 7047258149) (lf 7047258149)) (node (lf 3506479) (lf 8560181053094384680996) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9740205152082650513412) (lf 3449251) (lf 882798992701292586) (lf 9740205152082650513412)) (node (lf 129205167055019) (lf 6420223628153316507676) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405532684431) (lf 1135039055815114848) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911055) (lf 7231970428395444469768) (lf 16040911055) (lf 16040911055))) (node (node (lf 46731190509587) (lf 1080971124227833896) (lf 846774593728774194) (lf 46731190509587)) (node (lf 1089971177395601554) (lf 774711501327269928) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14832804051) (lf 891817740586237988) (lf 14832804051) (lf 14832804051)) (node (lf 8389615731) (lf 7231925398996240449556) (lf 8389615731) (lf 8389615731))) (node (node (lf 121506572230805) (lf 131954482479176) (lf 8117477227315245695044) (lf 121506572230805)) (node (lf 11584825526706189451290) (lf 7822257251347178405932) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 8389369885) (lf 860290895269298232) (lf 8389369885) (lf 8389369885)) (node (lf 141304157634800) (lf 765702103854563364) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 88858040197222780681601030) (lf 783720896249823248) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125908377182341) (lf 1080959575597514798) (lf 125908377182341) (lf 125908377182341)) (node (lf 6912794663) (lf 666607514862911496) (lf 6912794663) (lf 6912794663)) (node (lf 3178821) (lf 6936741474914936373286) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p36872 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dc27152dd8b2e1ddc2d5924707c54b6e1fa865b0ba90e661e88398a5b306940d7814c8faf1fbc3eb52d7835a06ec0a652d5a58e4b4e0e881af03294b4607684e4a59f017c10b52cd8b3e168426f52cb8c1e182c3b152c984e20e5a963c1d102994b161fb80ed09c53fd6387839889d73fd476384eb1d913fd627c84f31fe948ee3bd923aa5870fdc27152c18bf2015c31492bf80fe4af642e8799907a1e6295dc11f06a14ae61f9860508354ade0ee860704254ad605b82b887370f441cd52b387a21c3c1cd52b18cb6027c14442c987aa0b22957c5dd0c514ab616292ab8d0219f42ea52a9886217741fe52a797be0b5c52652a583ae023413752a383b60ab40fa4805907a2012950c5f1009a07ca94fc04503d907d602281f48f4f1fbc3d3529d809a02ba94dcead09e23a5294cc5bb0b7a1c6a8f5c61123d54a5e0818176a52b12cc0e69293816e1e4a948c76b07c14a3e2cb8773096616b2001c0a10006018c015528d8bde3f52945cf870d223f32944d25d0ef21d8a943c3f30b46168420f46ef8dde1bd43b15285811a09b2941c6630cc22ec2940c1db009207ca93fc5e90bc23f5293ec233044e3d9293dcf870442402293cc5e10bce462293bc0f709cd49d63cb8800a4e717bc057527187e60194062841ea4df0cf48f542f7805647cc17b834ea4db0114057526b812a1122934c16102ba1122933c02b02b60702932c7f10fb722443ed52639d6e088476741758b2e16b40ba92619082497e44587aaa4bb1c2c38485d4a4b73e3480582211cb907c63298684815f076c0f840ab8156004c057421583ba085292cc095089547ae0ee91eaa4af438c22c90d4a4ab195c2258447004a1c442ea4ea39d223aac22c8ea2a4a7067c06a52518e1a161439a44858b460314242524f812a1132926c58524970f1400352498b2e073c92185ad248f1fe4423c849108d49161ae9243839e0f92920c04301ce00aa91fc70702b20e0a91ec3d10e2e48ee3398762a473167c1e887190ec548de35c80f705fd48d62ff8059082148ce0e9807d110f1eec3cbc8870f2d48c633c86a2a45f015c03f522d8e1e1d8a915c77b0e5d48a62df85b90835489e052817b030a070290ec38d03812186902886090c721e4431520d831202928fec6e302560d3a8e2c6b70e320c025a1c6770d45202e33c82c890131c342a941ef8bde07ba3e8c09301491f1631e87c38dda1bcc3b1478787ea1e1a353c607049e0d0c03382168d431a843a586a68f0f196c04f844a8e73447c123902e81cf03a407381c0880b076c12381ec80030324000840500623e52202c40500664322065d1fd0f85000606480b7019601dc03a80b9016200c401780011d6e0004404920c890b1a0c242473787aa0b1a161c5a30d061222001c17b030a02840e080e70005001e39b87470e71000e0ee80a7005605ec0c291c480030b0c2028033005e3bac0ed8033005a487414682a91a9a353c82980030fa21e1c3e2880b0002001c8048b43217a05ec0c280a107e601ac0e080e700554876019802d015e02a40c78095242b4314905c45b217d21a62d184848f9747c40e042c3880a0b0a3c8c7910f9510162f883f1005a1012406c83d10190b0e019802f058621a477542c3806600b415682a92416485490e81f7058521a6019802d015e02a40c7809523fe17bc901845b231d202601692188f071d1434b888f112221a2002c7831011000600280010bf60802911c80923fb221442b47cf910a1f3a001c0050006193c1364b43806600b40028003218240248fe828d055a0aa486490530c9e09b43e887871016001c85e8b432445489622d90c4a4470ab485781db03e6091c18e909e9687184403590af219235340ed81e9042a0b1c391874b0ea611d43988b42a0ef04840e048258c9e193483b47898f122092003c007000248862fc840e90b31e1c42c521f8c5216cc363521d8066482c0ed802d218e402412581f2a4371e1c405521987e21434201521787e217c4202520d806600c47c3478d8f1a1f52161cd4d05862c2c18e920ca42b48048575213910e1f12908c3f10bda101240ac3d505851e363c68814a41f1f1444387d0a41b431c12a909ea41717bc2f890c6a4131434903c3f1080d481644287c2a40717bc2f89180a4030fc420247d390f21f4a8ffc1db03e947f601680aea3f703b42818112a3f303648fbc8450f3f21bc3cf51f5824a04a401551f3824e048c01551f1823a046c01551ef8e1a05842a951ed816e0b5c06b51eb80d6085a8f4c4a70ee6166405b81cd0b5a1e4e42287930f3e03528f3c0eb05fd2c861b1835706c22c828f2c1dd05760a0a8f1c6930d22452a8efc4631d4d475e0ae8161089907963a7874d02fe061c0e041d383a607928e6c1dd0b8a0bd410c51cba3be472c8eb4319a39a478c18283191f41478e87c83071f8147863a7874704ee0e6a8efc31d23bd476618e91d8a3970c2c1908f989277472c49d82d7118d475e8eb91df86220c9c7cb51dd85b2476e1758a18a3b30c9c7c151d79f520c54877468ba3ae1a4434590b8a3af42ec3499172a3ab473c8e891d398ae12a452551d1894212942468a52a39f128c2538491187d473687a8fb1061a445a8e5c2d905d622a28e4c74f0e9a471e03191c580ce07028e1c2d905d628a28e0c043022546fe14c829f05423dba8dec1cf07c1) (ReplayFast.packedGroup 6 0x48dc1ce47018cc21d9c2bf81550e0210e439487ef0a794dde0ac870707094dd605881c0a6e7056429e537185e60d2a9b7c05f0429494e9298178a6db181c10a536ba6a60f8a9b4c1610aa94d9e335846aa6cb01e406b488d8c2210723f7c7ef11194cde99b8694a6c705ac38c8554a6c30e141338736a6bf15cc2d3535d838e4d529add35126b31fe442385aea6af07242ba934ca6ab1dd41f153538f421fe29a8c77707c54d3e01f81f2a69b1ddc1f1934ba48e16b29a4c77702a64d029a3c84124be05e29a2c86d0d2d4d0e04a80aca68305e493085aca67f19ac99ec40b08d94cee3fd8872a67300fc9645337a66216ba99ac40b08694cce9608086a663211c438532f8cf21cda996c6830e6d4cae3028642a6530ab494f53278bda1002992c0d70f461a5a991d1f701ad4c861178f92a63f1fe442392faa61320143d947d78fae1ed2982c049259317bc0f952c180b601740e052bb8f161eca8fcc4b323f24a3a956c1a310a14aa606a86950f471e8c43952858cee1a9293ec03f03d949ee2788eeaa4ab1f440529245817a205291dc6790589489e07b86b906014886008801d0225487e2f087288007010c001520d87aa4c128f6c043244d0bde1e982f6a3d3176c90f48978aba47a2163c1dd058d20b6365882c912b0f4c95d489387aa4ab2448c42b258105d60e48174911f0774984488ba4fa49ea2d5c76f0b5513be2cc84ee911300cc95448858e1648ea43fc3d5259121e6328928490eb0fac910486f8eee4912424c03b241920f61fa9254907700ec043426b83ae09aa137c1d704dd09b60eb826c88830fb422047fd839647b22d6c5970b5910461f5841084070754101420183aa08020ffc1d503fd13361f784cc881f0fac207441387d6104a265c3ef099514f62cc853c88d7167423547fb8ffa1fea3d1c7fd0f45068e42481a28f5f21243d748179092205a40fc849103d1fbe424883a8f4321243d0400f8fde003a3e0c7ef0f811e6e3f7879a823320f408c478b907a1e2a413c83d104d21b6437886c903b21bc40e481390de204a417c87f105d204643f881090cf222c4444837911620da3f5c88b0fd51f6644587d8909f2244427478f91221e3a41ac891106920ae448882a9033224440c47e991221fa23f1c8910fc5215643388748fc321e43f047b7910a1eda3c0c8850f01208644288208e8b22543a2485391261d12428c8970e89213e44787448b6f21442db484d909e16da3dbc84d0b6d1ed642a85b68f67214c2db41a38f6e068a3d4c7b503451e3e3d981a282331ea408c400f8f1e003a3c5c78b001d1e163c2800e8f031e0400747ab8392165c2d6884111161eac0a981770e0620fc44887e9062e0e0a29dc5990a7514662cd85188a37166c28d451d8b361472236c59d08d9133e1f784cea63b165c2d545a78b2e169a2d4c5970b514bee0e792fa880f0fc420348098b3e2022967c1dd259d4b6e0ef92da9feb0f447fa52d187ee4b42946c5ed251949be308926e83eb076c0fa529f83b64a7a947c1cd251d490e3bb9242a54b1944952526987ea49a2935c3f524d549de35c9276a49f0fd4927522980c248a28e2c1e1238907be0ed81eea4b30fd492c523587d648d2405c3d510154c6e0239200a41317b490451ef8b0a47ba202c049080948660259218858b0f5416242cb87aa0b2a0f9c1db03e507b60ed81ec8913168c244428383be0a0a143c1df050d0a160ef82848a9f167c2a7440387e2100a200c3f10801113e1fa844e88930fd4224444787ea111a8f3c1e123cd120e2d184828903168c24044878b46121a1a6c3d306990d461e9835086a70f4c1a944df87ee137a1cec3d107390e5e1e88396872b0f441ca421783ba085a109c1dd042508660ee82188513077c14451e5812e479217dc1e105f50bfe0f082fe89cf0fdc27344e187ee1382108c1dd042110761f9841c8a531684294434b87a60d2a1a7c3d3069d0c0e0f0830285fb078417e430183c20c02145c1df0515107e1f9841e88370fcc20d441787e6105a20cc3f30831112e1fa844a889b0fd422644e587ee13922abc59f0aad154e2cf85528aa3167c2a845558b3e15528ebc3f523ad4c0e1f99302a5fb0db497e52cd87ee4b32958c1df25614a860ed92a0a46f078491b51fd87a647f298cc04724211a9e0ee86a6a62f19e4352531580c60852989c4fd1f550b1e10882170c160b1a988c17d03814c3e01b83fc8f9b21fc3e64833909220ca3f2c87f0fc94c3633c869ea617084410980110b7207ca984c06326020852983c60f0c0e1bea982c76305820702981c06b0c22107a980c0c1017a00aa1fec3e907f94bfe2e3802104294bf61e986d9023e0d3a97dc5970eee16aa8f0c16723c140ce1d292f689c70fdc2714ed5a5f63b5427e9032a5f713d42788ed2a5f30ed497bc57125b94bd62dc80aea5e7071c1d2815302ed463627e84f5231920b63b7859b09de130c41a88371122222c41f882d0b56066428d52e58ede15c497287b18392212c0bb87fd0f614b760e792dc89df056438384c30a7513ae2758fcf1d7e13bc7e845af8b2e16ba203c041080d4bc62d08532a5df181c32152ed8cea19cc2ea52eb87a6047c1a552e982b600aa973c84310fb21fc43e52e58b2e07242b885aaa5c7181c31f529d8be24a72970c7490ea21cba271c6b909c54b7e3bd873089c7)) (q (ReplayFast.packedGroup 6 0x536602b94d0a9af534444448878856015c44354d587a20f54a5054d38d1a189aa50c09529415346403879b00fd533e44381d2a99b1e6403f54c9996e4c6c2f883d507a616e410c83d10b7a0074181801108065324677850d29970c5c65954c9862a1434660c32b1981531e32787b6a98b005490354c38b86112aa60c5c5060552fe06f86ab0999221e443807e9b2f343c1238d96a97b486c3c254bb850634c2a5cd3e123a230fc2498a48a96f0f4c1ea94b58c2201ac10c54b38b86006c10c54b18036029a0bbd3f702ed52be2378786a95b14fc92754ab80c21072a54c3d107a6524607b86b9060548262f6948c9a3f012c9044d1b90c6199a68bc3d107aa5272672c04d0be2481a65bcd17196e33941948d1e99cb52446728d1b0eae0f443a782ad294f0f1c0c9872ea94b06e40d5814c9a37524467283d1055a0f2268bc3d307a250a468b94a51a360f44a488ce5055a0f1a68dc3d307a250a468b87570e9e346ca5281910e5e0f2268dc3d307a250a468b8d1b292233940f492a3294b0c4468f54a3812a029aa50c65b05155246a4883151a2d527e0c791c0a93b024c141549b885617e4a4cc0570821522e2f681b90356522aa4bc4230bf24abaa4ac51f2927181420e549187a20f4ca14832b196d523e1e883d305fa0bec2de801503e55226a448370a91b0104900548ba40e522c025814ca91717b420354898e9e1d740a186fa9a37522468b8317061632dc0a18d1aa9130f441e982fd05f650a42de8015196e07cc1958ce4a90f0f4c1ea805f042152161d99290a9071c0c4275481874e045c36882f106ae0ce494887e30fe14df63ba81cb05d64df29cdd39b03a551fe2e2841b09b551f60ef81dd0589136e26d8528a8f71df431d869e8d671adc35954798d9a0bc41ad83368e531c0c39454779e260cac7d8541780564c04a0b489785b6225aa3ac737059209d410485d4a86319b425882db0d2d4f3e05d93ce90631d243ac869e9057073405c94310b5d1cf605c88311056207441f846d0e7a519aa39c16b0e32154aa38d35307c951be0a98703070551b61e092b2a8d71ddca3351c98e9647241645469839a12749fa5467839a12bc2d754658da2045c19d54638aee05e23f6c7e50fd951868688425218d517e8768eb104663ff2a2ec2371f25516ea2d945d1f6e08cc855545d848208ec7c1545b9ca639ec11a8e1ea483024c0ef9240a507516c9418baca68f4d1c98e545ba506199463f54598c3a2d5207ac12b0a5103c607a80f103812b8e2b985750aba2b8aa2bc5730aea15b456e54558c6e1a82a29c3d102be0702a28c15f0735513e3a386a2868f47341a35401850e19eca00544d8d060314243541d822e50729bbc3a304d24ddaa25d429239551261c2944707c54d4613483a30e0e05649a88385288f1fac3f95445a88a31f42518c58a88b129c2508c5ca887024c14353dd87864f72a20c1cf26a14f8624784a9094229027fac15f1fe9191e1ab8a368acb05542b292968c8b19142dc8646a4a707143d087af24a54ed60e284a90f264ed2954c15f27c11f9e3b981cd2551068e08b86d103461f9c19c543f8182083c1644111821204440155399839a4e6406b543d80760292a1dc10f0329507e341941ea8734cb425c5437902a06dc1a95435802a02a2a19c65905112b9e2b9857f15cd50c6235942f903a2112a16c34b0dba0c02a15c2f1070550a607582faa84f02e405b8be6a84b139c2885423a6020b22a10c3f707ea1542a0fc0c5059150763688338a74b4e9440d541b8e921d2ca095419808602923d5c5770f55505e1398736822b1fa43c78383022a0bbc1a7541590b22132a08c205058a20543ac9410a82708141649411836e0d42a07c1f906b24012a06c271265b0314996540b8f161f52a04c8591001501e03781f70c2a098aa02c71704f20e6a9e6c3d1279900f601e92c10055500e0208402a803196c434534d839e4d3292bd25721814ffe0f6926d002616ec14353e984ee4fa29fec82f10854fee41b8840a7f34e341f153f78f5e1fe29fac0b901a94aa633580b925514fce3bd9230a7e31d4c9bc53efa70e20ac9f6c83f0b5d4fae0908528a7d30bcc01553e780be00aa9f2c8470b594f8e2f78642a7c309c495953df82b605740154347868e0bfa992c62100f24c929eec15f25654f6e3a487510e694f660838194a7af1dac1db93aca7ab1dac1d3937ca7a71b6c3b153d188724f3e338846aa79b1c4c1cc86b38d661d8a9e5c671056d4f2602491fea78f18a49e2c8590f754f0e8eb8488a783196414553bf8e2e0e6a9dec27126f206c495953bb8f3e21142d453b9816e0b5c06a53b7809205329dac5770ed216b29d9c2710e8e1d2c1cd81b126f14a5616d9294a7631d4c1cd53af839e1ddc2d750778b4241da9d6c1cb05be4df29d5c61526194ea60e5937c9027204c42253a7821a041c01553a5905e14729b0c0b1033e4d829d1c04708054e8640a82c90cfa0a229cfc19f26f94e760bc925f108216a29cdc7c1100d4e668fb85aea72f1f6c3ce5395836e05329c9c707087214f29c8c2750cb94e3e8f98350a71b1fe43d78178a71702ec23653898e32155a3f7c7ef0a514e1e20586d1022e14729c2c4b305d64d329c1c11f069d4e0616b80b726f94dfe02180a6a6fb0f8c9a980d4a6f71c4c0b182f907394de613887368fdf) (q (ReplayFast.packedGroup 6 0x32a46b9804f0eae1d843a78caf198a32ec95182550e62332465e8cdf0d3e1c8c159868d180d32be1e883d305f60bf42de85cb07aa008c14586a9291e32a40648caf25460ca46ce4cafa54613f41f4804f03aa0ca46bf8d3504a609543278c991b5a22242fd9308995335cc6e38ce109fa32a46578d98996f0aa468b4caf87a20f4c17e85bd254636bc1eb8d6299530fa402783d107a60bf4a4785cb0436094c12a8d33195e37dc6b18d3f00aa22242fd82b30ffe321690282008193179c2f08dc6801717a465b8d7319520cac00540af803602a2005c3d107a6337c17e94a919b202bc66286ab09e20bbc37c8cbd0b9634cc65d85bd0b8a33146428039009e075410e82b3051e074c3dc87bd0f9e481441087e110f2334c927863d0c8614d43438259099e132c1768c870016038c0e580c9034607fa057c355015d01ee0e9807b0f7d35ce1e883d3285134ce1e883d529cd32de1e883d3285232a4a54832b19b213c401c83e9009e088c65b8c8700aa10c4a6b4cb7829602ba656c0150046029a654c3d107a650a41958ccc994301f495e8626992f1a4c3134c91859a4d42645c8570c4d21362fc8626815f0c841958cc4809f32dca6480af009d1f06212922e815f0f4c1ea92b7049e094405794a4882348bc93a83fc815f02bc1e983d50c0e08642088d4d00360044053818d07ae3672208c3d307aa181c10c801b00224adc10d8251049652dc20887c109ee0c8468647c18bce21340198c8b07fa201c3e080a9014e0a340c681d319ee0f5c6764c8b884a37342318dd2909b32a42318cae88230f4c1ea860704320074008818f0a16044a03dc79900f5076601983fd24ea01f2057c3d307aa181c10c801b00224adc1278d83014e0f4c1ea92b7049e02bc0c78d9308c63662057c3d307aa4adc12782512949013ea648cb7296e322ca4394db015e013c426821b048e360c6c394ed07d232442fc8d6703b232b420886490d5a1eda208d4b71b0e325c02b8005082207646c1803307d21ab46998cc50f6e328428981d9192e52dc6c380571b0600cc1f483d307aa022400d8023043217143c080e51b1e140c9614cad90ae32b2699c6ad03b20fa406e84fd07fa1ffc00287b70f020224650c3d107aa0a2c6c38d33081e1944233844b1b150c1632887d72549013e0ee83d307aa4c2ca43804f29da328464a82ad060a3262650c04f29da52dc6508d73055a365a6d0c3d107a628f41788a349b2f0c146d04ca1994200cca6d80af043633fe37488909943013ca768d6f055a0c146ce484d83ba0f4c1ea930a809f02bca6d94b31942091c0278d391a9a360c3b0874f0eba1bec3748dc70d3e1a341498bb2809f52dca438c91109a32841238cff0066086c1e983d500fe013c10c85b903e932861e983d5042200446504cffa90e325c0dc81ab19fe4edc6f4948729ba52dc6488ca104364abc42e880507fa13f46cb4de9a90e00b401b8d97990e47fc2de948906163252650c3d307aa4bd41094c91884610c4650484d8f36217ca43884d006600dca6e8c87080a325c67f92af047e3242426c79b10be201c1fe884d1b2d37469db91fe909b13a4a4394b7037206ac1e983d50b72084c10c821b048e07ac00e8cad029a21340894cad9b32361c2fc94de909b06e40d5814d031e32b4231884d1ab932b627b8df2909b1a34374862c815f536ca4394b707a60f546e18dd1195a00cc212884d015e1e6c6cb88070b720ff410984f709fa13c412381eb1bde337c6f4921b23f502bea5b8dd1290e32b4212805700660f4c1ea80af0b72530410940afa96e3744a438cad084a015c01980af2983086c03f4d97a90e02bc1238d9723fd486e0dc81ab031e05326cbc1b903564eda057c3d307aa084400880ae909b37dca6d8dc329de34f40eb94b71ba2521c656842500ae0fa41e983d50c9e365ca79821b0422084ca60801b0b8617d46bc84591bb6112c2268467081e486c42686af08c637a429f8dee9b2f370ca5b8dd1290e32b4212805703c60f4c1ea8795000a11646ed82ad29c636b41098d9729da0c146bc54f3a96e3744a438cad084a015c019807ea9df53546ed84591bed52ce1e883d307aa0a14a598282a9b7536c6e185e31bed536e2ec85dd1b8d521e12494869917532464594db0bbe177467d54db9b8617ac6874c8ba992322c65b54bb85ae2bbaa44c3d107a603ac1814cff8dd2325a645d4ed29ea322c68783151af1322ea7694b707a652ec67f8d1119de108c356830b062e53cc6798cb31916536c10d9488a97753b4a5b83d307aa0c5401c8d731af6108ca5d8211043653bc0e9829d1a8553d667d83151add536e2fc81d907d2116468194d519d2193ca6d87b2a9e71d843a7875d290e093434f8ced19e61bec34686e918b953c60c980a6a9830f441e983d50422084c00e94c0a9df086c2fc87bb10b2189c3468d42a97752ec2e1803907a20f5400d805f05163254698823b110e0a5c0e954bb80720f441e983d50426086410d801b00be325444381d3051a0a5ca5d54ed87a20f4c1ea94eb85fa0bec2e2801d043153a614582ae9bc7378c6e154e781260a2aa72c193055d538e2e185f524b2119c2074de39bee1d843a7869f08be12fc6f154e1860e360aa6fcd871a8e108ca6954dda96e0f4c1ea85f50bf2086402f8ca0a9b700cc21594cd80ae5332443c033110d) (ReplayFast.packedGroup 6 0x1aac3568ce324ee014a2cac5b31a020cac69285950b8a18545fe83150642014c66e833d23cd16ce69285950b7209249a745958c2a37ac2ca80530b6633742fb8d010c330c8c18245f78b2a014c2d9832119b916566f58d2500be06ec3ad82ef029633741a7821704920c1c680408196aa125459f40518c2a17d42fd85f900a2323c6f5808117fa17dc0298595028633722fbc5f50bf617e40288c8f1afa16ce6f58d48810317ec2fc8051191e17d469285b3195609249a785bd06460ca418b8cdd0102014a2d9c313063e014c6a08cdc8b2b185418383091aa902063af81bf1a4a368c19e82ff05fa00741c387370431014630a8d8919aa17e42fd8d751b6610c401985f70b6216cc2ca859f09fa0c5c1fe87ff100e200c41087a70f36215402994cb19c6037c2668105099e05bc0aa80510c321b1c38e856b0b1e373a029c5a10b463472028c08100fe071402980510f5214726c4c5f90bf635f26bac5f90bf635d46beccdd0c2a0c841918d549aeb185466a85f5194617e42fd832b195634946afc247254135561828caa9a9334946a0c24d00be34d2694cda32606348268ecd7526063462671c5a10b4634a49818dca994716842d18416991f16842d18ca32606323a66ec5a10b4636249818d1c99af48143ca4cd582862ff2655c5a10b464c7a64bc1d705220acc43c4c83831a4702407c79b101d2ff65fe8ce298f70cf417e4c798bbe08d464b4bfd8b3e168c5fe84551be2335a5fed26b19a90c1629b8ce30a6e0c145fe8cce860b37e41824bfd8a6e168c2cf926b08b233525d5c50b0b1514de182818f0b3e162c28583048a0f07348fc440583ae1764a6343058eaa1d343978cdd060a141c3908725080a36c2283cdf50e4636ac202c2ad031a0f3a1f6c2ff07390c1666e8c6d0ebe1d543a681b50d3e10145d583ed060a37d415682a90d1a36ac1cd83a1186d0fb63af81bf0b3e31e4154873729bd0c165d5828d0b42167c5fe868d29b60ab415494b71b6235046ef853703ae0fb41fb92770a0e4fe46be8dc90d520dd42ee83049757167c2d18d651abe116c9358d54880b1d7c3a6869f18da1d6c2cf84050df62eac6418d490dd231ec6404c8399061a346cd86e905c22eda641cbab0b3e31e45fec55d18fd2eae6fa8d5f1b2a1a343748c82880b01243af81bf080a4f240f682c90bae16ec2de85f10436094c9fc8bab1bea357c6958dc11956379c3468055086213c45da8c07059e07625d5c1bf0ebe0b242cf85a3088e53bc5d585370aba4a0a29bcddf0a6e37b25d5cbab18f20b445fe54ef9aaa116c6b24cdd99ba338c2cf85a324d6116c66a4625a82a189263dc55d18f533be1598ceea9b716842d185fb0bf234b2a62c5fb00aa08bc1004dd58bbe074a696cdd5260634b298fc5fb0bf2339e67393031a0113260e78777263e0f92206c4c9081a1e029ccc49d01724e626d9c5a10b4617ec2fc8d239a464c0c6d953f98b42167c9fc4dcf8b42168c2fd85f91a564c0c6e752cd81d60c02943c0590bfe103a6fcc50929b537c63af874d0b461a7c25a4ddd89c24b3400e85c5250d371697386ea8f5320bc3d44c6da96e37746fc8c6d08b237126f5c061250d31b663694ef29b531b6a7794c51bd637e4a5b8ddd0eaa1d342cf8df10e5e13b429b872118d953bea5b8ddd1bf2142422d8df0a98b14042cf85a109c24b342de94c4a9db16842d1939ea9c7142420053d58b8a0bfa283c50727a9101e2808406a9bf0b645fe54dd8b3e168c04f865b089d485e0269216a9b7167c2c4858b0eaa1d34a6bc1930e61534e43e86eaa99716842cf93b6a99316842cf85a3082e10642e1801b089d4f2e05d93caa9831d7c3a6869ea96f167c2d1926aa9531dcc259928f26634cc434b54a7833216baa44c77507bd4d169a287f6a90f0acc10053f981da139a9eac5a10b3e03b427053b787ee49da669c62719a601f29cfc06108314d462bf84ab038a1d9c1dc82eb273e4fe2985c71902d60e6a97ac1dd03b60972446c06b111948b63bd922ca55f0da41a852a58482534a93ac33d239a0bfa90dc0590401387632086430cee1bba6fbc6071a6937ce6f98315062e37ea6f9ce01065638726f7c7590d3937a6386854e9ba7196c2264dcd8292365e09b81c09b2716240b085929b1f16242c98d8b82c2155a6c3c32d05fd35ce2fc842b00ae103a69ac33d042d34ce38787308f231e443da4d118bf210ac3144ce199c2074a687c33d05fd343604e809f073503d637180f49a1316ec2dc846f0836340e00d844a99ef09dc0b3839499df080417687e10f8d33a610e81d299c3484c3dd4cc190ee002c18a8cc099bf008c0544cd9838e4fe2357c2ab1a2d039607286af099d334e16d82009977015403f4cb38df218f2657c77107c921de0058cef10ee33cc0a194ca995314dc2674877861633ba432c1cb27a903263c888068017002c0648ca92952342467d83d107a60f5417d942905fa036c0118cb30b8a1aa42e585bd051633a4657887707960f240c988651a1a1c8468848779a1233ec659875707a21d3c38e94a710cb13cc1468d110c9e32ec1f4804f03aa219443b87b30cce1b1c2fd86870dce18f46874cbb89e6209c267853508b2493c6814caf99660ca467b4ca99ae60f4c1e882fd0b7a32a419192a3063a3322654c3d107a60bec17e85bd0b960f54011828b291e)))) (q (q (ReplayFast.packedGroup 6 0x40fa885c5bd0b7616e43a994c7067a0bfc00e816304320af41cd4ed987422e0a736d4f51cda18542de85f31db2097c020903f22153b6673686150be616f42dd8ed922173f1c18883291f4e4b347664ed98ea6011ca7790169cdb1d4c2f8824704a607aca8694ff0d263b647718e6ca0c31b143618bb6a07f1d4c771d511202d39b62de903f1dc60c441948e6d259a3852825c5bb0b7211c49588685248a112a771c5bd0b76338ca85904b22160c441949061259a3b8a885c2b3192e483ca62504b86220ca488592cd1e9540fe1888329221a4b347a94ed98ea616f42dd875f208e40e476c9515207e115c825901701260a1c05682bf02be062c1cc9453067e544e07782fea02f0e6ca28816701593b661888329202e4b3476c550d8ea61d2c39881eb04a617c410d83550bae455c39c8e8b08620154a86916d0d2603345da86c503b15436a8690732a23024c054550d856653ec3e387d310f202a404a9166a9eb4a7ca7a868d2a0608a4120950d053e0a4c7b194c91ee95436a8687530e96543e39894daaa1b052c71055038ea61d2c398950ca9eb4a7ca818fc70ea61d2c11482411eda53247bf829129e9540ea8795029917335c90282e31915335e019843100aa531466b807caa1f4a7c1d78fc6aa074a7c7e385bb0ea61d2ca8787352a060e8457995132a21545e9398e30aa2b1d4c2388d0d0895544e04982870d062bdc3c38feb08722bf42c280aaaa233db47bf839b056606c440a8aeeaa073f1c2de85bb0ea653247bf950328de2bcc1ba8fa6aa1f4a7ca848fc6aa1b2c043328b5caa1711c492c550987662c12a79cb05074e2bcc0af94f2a9f310c421194f91d15541e813842d171d5416030841aa9eb1cc4a7a5503a98e0e6c19e950181e60bfaa7fc7530e961cc4a7ec3b3176953eea628d7d1d160164a7cd15f245311d491454c98b7616e4a6454f7809207b2a7ac5bb0b7238c402f8d35298e0b9ca6f54f3960a0ee453e54ef857a510aa6fcbb5074e2e0a669c0550ffe201c40092050f36216466954db8e462ed2a64c2bd042a006c14354c78ea60e5c1cc82bd28ff026c1435475857a0a12a37c5bd0b720cf469a801d0605518e0ad80f8a8bb517414f8291211151768b6829320dd000e0ee800280f700c403d5417a8fa505aa27d2ab28e9068e2cd81a2a7f31d4ca2742f78ba20bda6a0c1cb1a814a962ec92a48e7b126439e482b893a20aa1a3c067068d1f9e24f87e6a7a30724a31538183964e023d5c3ab0f551e4e0e68792967f177459f522d87a248b28e4c0c123914ee605d93d0a72705649c9538583964ee299fc497267d4ce60e693848b57165c2d5420b824e082a673c3b519cd4abe08f92ae89b71b6c26d531f875a51ba954c3c1255122261f4888890f3075c43c51bd8eee46f26f8c03f1be114de07d8536a3df167c8f752f1884e10b47e448dd859a0b4c46e528f87924a0e1e7815f073949dea2d8231047e38ba939c03b0151499629f844ca49301240c88112a3f3039c08951798c02180c3b1516384b617bc1314f01877e3a7e138930a9d37024c746c08f0e6d37e601180150316029a6f8c25724e537b60b085529bcf1d643a986bb25d937762e385bf0c79373e03484189b970074092947e9b6712bc256849514a936ae304841a9b2b01940e04d49894212942518a708417082c1a84c15847a090ca2e4c0f982a12646074d4185ae0f7493292b49a5b36546968d4908563502696cd951a5a3a442138e969b2b36ac6a48d951a8136ae6968e8c9b2b352421991749a8335048c34d49885e35226c4c423085a3f626bec5fb040135d619583151e05355618a832b1e01354618a832b1e0d3526218842523313506219842922f134b66968ea908463a6a696c42d08423a7a695c257267101ee110807a9a531acc1804d279a4e118c22c91629a4f454c22d914e9a4b196c04f85850899348e7a7832b1fdd347633d85d48f270b6c05b84b30f264a3a68ac7772491339e170935c813b02742a3844c99c7024c1444cd58e961d4c3974ca985c20bac5074c8f86560c5c6784b3f88464c3a42ecc6518de127452f47a780be092404347a584e251b2314c491167916ce2de81f28b2b01140f94105805e48ba029c5db0c5221742808ce30a120fc42d984e90b2a323c30a8cd519ba0c1401780fb2542014c12392d680a701342f880531a4a34ac08294c90f4a349c4108ca8820b014c082817123fe0ab43d3485d9a3a168c2d0885d26062cfc1f4862909d216546478889100221642188051254a345242ecb3f07d218a42748595191e2224400885908622172314c61519aa3374182862919ca13f459f462999aa33746728b3f07d21654647888910022164218862910bb014468e92a51aa118a642e8ce30c2a335466e830509ea217467185a30b424c0c2ca8c8f0c52090468a485d8b42167c6ee46298b420fbc31486e70a6518a666a8cdd0b2a323c028874d0eb6185497886fb19ce18a442e88051112339459f4ce799aa33742ca8c8f08622cfc1b792a099bb16842d18ce699ab1854195832119aa337268ec5a10b4634b2655c3c30e652cfe2d085a31a450376075811281b71064008920680a7037c06e80db19c61ae402947a9867a0dc23d3c5a10b4634a2363c6151be1036e2d0859f01b6037c2738ce28bef0634a0c4595a9da16522d9c5a10b3e) (ReplayFast.packedGroup 6 0x12ec7d854f98d06081410392b916ea53d62128faca9e70b645b854df89fa13c476092c51fb52df61738af716fa2bd2409c8130b5d536e0178e22a7cb21ec44187e30ff60cec0cc83e097470e3404d93a096fb102c57d465f88563f82325c65f0c962e8c2f785f103d60e7c3a9874b0eb22df437d8bb306c61dc489586c1176a2eb439781cf237a15643fc845f27c92df632f81eb0c962df45d9929f06d22de43668bb306aa0e7c50894d38ee2072ca64c3e1282b534c3fa465f8cbe17bc3ac874b0df650545db54c78ec21d7c17f82fd071203bc0e0545d839e40fa95ec1b723e2443e04988149cdb06a40c487d11029245e205851c92270b641738aee8c972e8c2f781eb073e1d2c3ac868d0c961bec5d9836312261a343b8836314220b5c0e58b6f07c21a0c3fc8b990f42475437f49138d1a2eb45c781cf086644d2325c1eb17464a7c346836f17660da45bc86cd0c95216e0e791348c971dc434683551226245c1cf85d70cd2284416b81cb16de0f8434187f90fe22e643d0881f0b3a213c32584930dff02e4068464b8c9602e434680cd08da17e421592a510ae216c3db88630dfe199a5d1c1eb174617bc736914b06160c8c8878f5d01d61d4c3a5818d079e4704285872ea0970c8c7ae4e6da57a4a7c736904aa57b4a7c3a9874b06de4af45db54158ea61d2c95ec6c30d82343495e910c9a1b0bac5044ba3974634342f787590e961bec5d987530e961b043618bb5173e4af63978587015545ee215843122f534360f58ba31a19483697d9247237944d63bb935923793d8e95e807c9a1b34345d98e6d8c4a33543608bb49a1b2844172836f16012e8e32f8ba287db1d4c3a583ec974717bc3ac874b0df61a4c35e8683176e12ec5d14bb785d6284a5d1c6e922891ce63a9874b0d7a0fb610282bd0e721cbc0c980a5078e008c04883ec8e730af43a9875f0e961d641e483cf02be062439c920c97432e8c3608ba08cbf07ac5be865f05d61b045094b7d86de4a7a39cd51307391af616c82eb13fd197e3a9874b221a1cbc312c193015507ae312865f03d61af414f87391f8a3ea417082df16fa18e46864b7d853e0a4c7ba85bb01260a1c15e8f63044a540a39cc29f0e961d642f786fb223a0b8473646bd8e96189432f81eb0ea61af45be950f0e961d4c7e28731176a2edc58086390e712ede1b08fa896fb1d2c0f585bb0ea62df45db85ed0e62198416c83d716e63eac341845924b23eba81fcdc50b5d2ede5be81eb07ae3eda5bec74b03d61d4c3ac8fc51f521cc433091350c720b645db8b7306be2df43c8c205255d1af63a587530eb217bc39886fb207e1e420f5c7530e961cc40f5829f29b607ac39186bca7cf1b343755245a48a3f4422d8fcaa48b11642318fe68d7b0a7c3a9874b0e6244320f5c1eb0d7a3f12914c0612571483e34184baa26b0b9c58246bd8bda1af2836c49d17311af62dd86bca0530bac17389e683d717bc94f81eb20da0a7c149902920e141b63a9874b0e6241b2886c2eb142941b694f903f176a1b04825c36f176540fe1758661142940a62dd903f19c5197e312865f0ea61d2c39883af29fe0bac1d98a1499df0ecc5b94c8b8df2191232fd1730bde3f1a312c65f0c4a322c3a9874b0e6233ba736c2df1a1b0d8c53b4cef8d1a0b7c3328a78992f284416b8b6e99171a343a586150ea61d6439886fb0f232ed439cc6c11765197e32f86250e720ebc30a87590e961bec2df85bd0ea6447c374823f0f2207ac185832321fe3cac07592cd05fe082c0158167073609f417082cd18091e461708b5a8cbf189432f87399f8e0f5c7dc465f8e9618542dd85b90ea61d642f887310df6197c10d8cef29fe2e143498d0d2a2a1ce48b1922905b20f5c812912d227a44d402c84231afa1f243e3880d0fa64a1c64b846720d21a1413e92728e731d2c3a98731170a0b641d98e6c8cbf18543ac874b0df61d4c398865f0e721e446458ee396022c0c30e8af49cdb0ec45b98aab057a5142686c3d722892e161d983a1170933be88f86e917660b641ab8b7116f6081444a4c8b845208fc81247918c2a1d643a586fb0cbe1d4c39885bf29920e6c0b3816329e608fc1208e7d007e4f9a39cd4df05ce2c141d38af28cbf447c374823f1605189630a85bb29ea1ce4312829f0526197c6458f748cbf1ce4a7a86250ea617c412381eb1dc60a4c14f85bb0cbe117c907904b08b2338c836465f99c641aa312c68d0c2a1894886865e8d7b3eec22c845f1f7e542c7e0465f8c2a1d4c3a587310be62ed4a6f87210d8a3f0c2848b9e8c4b1a344898917043616ec2eb87530e9617c4123825329fe1cc45da865f0c4a39b435e8d0d2a2a112c3c8868308fa500235ec5d70d1a245c48987530e961cc45da865f0c4a39b48258cee8c4b409c35e86c10bf61892736c65f08b240a474185fb08621af4a0a92a499df16ec2eb8ce30f23197c3468913122e1e4422f95071cfe41ac2fd8055019a33ba3c8ce85205641bc02a85fb0d7a0acc3c88d7c9917024c14382bd24e6097a39cce6d29ea185439c8fc70be60a4402395111efd1ce639c875303d63b8a39cc25306aa16ec922920f075e17c410d85bb0bae455c39c8e8b19c653e42fd90730566322ca7d524584a617c410d83550b760ebc8ab87391d16338c06690730566335a907cce328b94436885825f0076)) (q (ReplayFast.packedGroup 6 0x52c0418dab0f2212e4160464b80760244974943c85831af4341951b0562086c0f185d726060b0412e85ed0c722edc1af91250c9600e46704b83839a16bc39cd1f701a1192e810912f07ff17fc90d42c184a2478c18f81410c95070e34781eb03c6070c5088b8f05ae072c5b7868317321264160826504b6185431c820517662de43b886cd06be3432160ca11171e1a0c25c83550d062e6424c836906de2de45d986cd058218546a042c186de2ecc1b48b790b7a0ffc12f910b17060bf476c82f121f1070e35e8683097253fc35e86832a361a3c0f581e30b7a070c132825b0c7208145db8b7b28ee53bc0218738838753fc35e86832a361a3c0f585bd0b760dbc5db82c103860da4a7790291aea531c17f80bd286953be3a9874b29dd54060c98cd4838718743b683550d7a1a0ca8d81c3034e06a440a8ce32a024c0c366903f195154063a9874b0eb20d4c1c394ef8e621b0488642c1a9fe1af4341951b0b7a1d843af8205058253bc09b8143038254046ba551b8962125c50354ef83a202aa840d1251cee10948974e4ba0f242042128e4aa6070bac50052e581e653ca948c1c707724a4295ec6f90be54a2e01a81d2a4e3040c9724afda47e2bf2814c7610ebe0634a0c812f017a02440e0468fa9be40a434747ab8ed21eaa736d30324e220525bec41b01822052238d50f00d61a0c6d543ed8aae16320f5c1eb08e22df41f69539251600ec2df87610ebe4e84a778251174639b495e952aa9df4e8434184b92742097415e951d00be1a0c2dd85b929de36cc20d84272a5d4a2e12493a1007654a401d95111029483e11f82251ed50fb65be847103d616ec2dc953922c60fb42f685ef2516541c90795212886546a945c5ef0bda16eca7795230b761a0c15e952508be114494543ed84ca01148b185bd07da4e828f1d1e3228a1a348a153a185c24e82a9ec067042d54eea9d8e7b045238d2a9dc241044e408aa9cd4df08e1546ea8d9525084a54baa9bc23d044a385aa9acffd1c6210c47ea55338a12100aa98c3171d693e7676083171f395496a928fd4aa5f3de41498fe09b670b846d9552d812a02a2a6fc2e129bd54ae0e09529817a02a2a93c25324f9548e2f685bb2886546ca8c95212a4610bca92c2931eed54861709520aa474a34718842f1fe554861668bdcaa3f05ac1ce5245a48a3fac7ea84571ff55476a8e8ffcaa1f01ac10a4f7d9c2e08a4717408181022cd220fc6832a1e107a32fd51b0cbe0a4c7be842b1ef154761498f7ca21f02a405e910e819717eca6280cb0c4d546e71882931c3153bea77951894ab0b7c52a848f14e154667f982931ef5545616f848d14a93f667148fd91f99543e95c80111cd92e8e0d88ba3102953ee0348525083953ce1c483009b670b7c5254b7d83d611c45be8db2a7430b7c1668a269b670e7c6d9441fa742107a6d9c35505be292c53881cf059a289c89a86831b65537e16f82dd13f1107e34187610ebe107c938801b2a1d1bfe34691888c971bfc32553a18d061d843af85251b56006c06093a096fb0b8423846ff8d261a447ae464b9ea61a347a8447183d6192c2388b7d171e1a3ca6f839f0eb253cc5d987710dfe185412892af14222de40e5835f0d9a532237fc39f29be1a3ca798bb30ee201bc12e8a1105ae072c5b78683040a2e645bc849906be0f843fc87a10dfd53ce3a587590c721beaa6fc5b929be099412d86390bda2ecc5c783631c3e3eaca7a842f2a0e3ec2a6fcb0129be2ecc1b3864528b5537e1698b6f0d06365c2f68b990b7a16e45c7852f0a622e9420b8b9f0816537c7e44d978e961d6437d4b7d82962df25d4c38706a52df62388b7d1752325c31c8bb306aa18545c7836916f21b343418b99142235063b881cb0932343681f8bac975307ac1cf864b08e22df41aa866904be07dc1b78bb307fe2dbc6a08a1087ff0da45bc825f03ee0d543b087530ebe0b0410382bd07fe070c0e38aa70302365a1ffc6cd0ee20e7c2df83e10fea1fe43f287af066e51e41778b83073a057c0b3816b02c62a9c5d4802b0aca2e7c1ff85f296fb11c4347cb0105ca2842238c64b03d63434347847092270c2c7d0468fa9f616f43ac89130c72094434786bd16f650441a8834d070e048c180491392261a0c32292290a5e05045be8ec106463eb2238c1eb0c963434a7d839f29e618e4a8a847096f70d8c1ab8b7aaa2b0d8c5db44718c7211c47dc54f38c963434489868329f617b42de85b929e61914298852f082e2df4a7a8e251f92537c11e8af8a9eb3eaca7a8e1ea9f71af434194fa8193032459f550f80d24e869d0921d102920363e4880d246953e6a87869129f1543e7fe86931fe534363258d0caa1b14249d1550788ea01ac20d55038122060405654f385ce2bd2945d2591fd5343668686bd0d0640a412c94fa9a1b1af434190290b72540c2f68639176e53cc34894ff0d7a1a0c25e928b082e1b0c2968d0caa071af4814825f040e1a0c6d594ff0cbe1a4434684b91fe1197e7fe865f1c6153fe1758a04a9f7475425e94f329f31a347f854f3a3aa12f47f953e59f9211647eb528b9c524a2c7ecc4251fb11a3e35e868329f511c634785ed1f56096c70f94f327ca1a447d885bb0b721a1423884591f5d4f960fb861529f21b349f286eaa9e7387c12d8b9129e61094341820725723eb2a7dcfb90d22) (q (ReplayFast.packedGroup 6 0x126489755a7838e0ec41f04c97892e52ea5d2cba5092e325a5cacb95092e556a484cb6105a62bc2483c1dd03b6096a46fc6152a29237646f85d511ba241a46fc90905a6237aacecb6105ae2802acdc1cd093a16ba5cad59b0d862e52ac4c56d25f52e5624b8b9d0ce619dc3a98669039e2da45ca80bb0ede0d8cad39589091e16bc41f881908d610dcaae959cab1356248148b88ab4f2a7cad2c5751a81566e5d28bad17662e7c3a9874b06c655c4acd8bb4aae315bcab855a38ae235061b18d40ab4317142e58684906f16749c98707106d556633a8673092e070caac95a105ae241aad0c6750ce6125c0e1955925da567e16b8908ab3b2e5421c8b9aab372e7c2b68d1b2419566626b91eeab2f123c9dc559587620e8454c5591869e0d340938214a8ff0bd41cb947f0731558610c8262aa73048429954ff82a60ea494b53ed8ea61d2c2c3872ea55707740f0834c90a71954a214837906e214a68ec6010c792e9634384970d792e6633f8d1c9233073c9f644978d0619e424b81c3122a246495595930eb22e643c88b790a5a2e942988bb3175a28440e5953927db1ddc1af85af2ac2210a39dc0b908161cf4236851d10321cec9f653a589324e925ccd593092e53fc33c8683175a54e45cc8a11017219a43ac87910a5e2de4ac88b8ea9ff1a0c33c8bad2a7228445cf8bb3039a1dbc2d7884b0ff61d4c3a587590f222de41af91bd0d7e0e7c3988bb4a607006401380aca4cf134c6f64ca9a3e2499a48ec117122d125e24b8ca88d03081c036464b86ae486a24bc1c30d0219f4aca86830cf253fc25e82b1092e564c3ac82eb039e3e74421883f105e1fa440c93030c9614bc48e464b8c9608141b59597069a504420b8a0b05de0bd4133840b267e280c897819f063a0dfa981c2b129fe125c0e78f9d108621f43b995930eb22edc30e95150f224c0aacbc20506d63212acac2eb2ab1281e0f083f70d72175248eca0714024e1c505491b923624742ea4911921e24442ea55938cf21a3a7d2cfa51be5558636881170ea61d6441787e52ac156469d28ba4ab1f3f7c2128fd2ab0b18743118b00aac3146ca0e84c105de1aeaaacc8a51146175293bd277047a516a677c2cd2b05070e0e186792ab20b7c677956296db2db457f555b94260b5c5b85559838619e4677934aaa9b0da410c551996ca0b5c502534baab6283a844d0892a3133be0e186770cf255649a582dd26960b3416f8cef038619e43a587592a9a28a431b9578a697070c33c87530e9656141698361269655845b9534b839e1ddc2b9934b2b1b0d84a42558599de070c33c874b0eb2553431b958505ae55e450955858e961d645b8957986de1bea9afc76926bd5566aac82cd2af133be0e186770cf2561467782dd16cd33beac282dd038619e4ac283650ea61d2c169885b073e1cc4677558b823e4e0c0a6924981d6142c9245589873e0ecc5c283b11556510ca285587818e0702abcc4a12af156160e186770cf2553431b9552ab070b7c50d5581aaae1a82abfc6c30d822d2aabeca07092a2812aacc4a92ab155ee04b828698c331843618c4c988b12842478c44aaf32f6c2478bd4a1130a7484453a5822e4e92abbc43922c14226844828f1fe54e9620586d1274955d627f8556aae70b741668b0aaae30ecc9064b6d85a62db2ab4d56915e955be11a821d1c8155b65c384a1091a2e5aab5d143225e108c8924b8d876640a25c3cb8d091e2e1aab4c2d316c92d9e1698b66aacf123c57b4b6796ce123c5b655658482089c1198f6aaac70b3451255618e62557e1cf885aaabb16149b4555b85ae2db2aacca07091e283aaabc677096d5556254849317c9554e25b86a0aaa31dbc2d743358fc61fa419a82b30701553e9dd80d0a97752ecaa682dd05a627faaa6d4bb13ce0b344f454bb85ca0b7ca5d554b82560d4aaa4c55709fe164aaa3c2331d9555166a88d55085637caaa1c1170a35550625d95248f631ec42d6552f896654baa9fc20504b954e68368a10aa5f126c503552ba4c24c72a94c76f16b53e961208d519f4a3542a92cd751d8a0c5c7d04fa5862e0cac7d2552388423f4a406c80d07fd4e969d2846caa4336247f8551d8aee0ee4906551b8b0e1ccaa8ac35f27cd1af69d086bc892f129c5b68b8d0d06125c5cb4d899b123f32a77cfd304663a5a754cea9048208d471447978f2e1e12754cff104663aa2a63c3af10b550d63bb934b23793e763b985ae9aa335447654d559aaa3e72974c3fb02063cb4703842b1e6d486e1d8885aa3c74e8435e8c96a34310c42158fc8a33738a47e684311fe1070e2e081c2a2172e8c0e05029892a216a160c2c11d553b6607981c09a830ec49064d1b873e1cc2686c16b02c61392670c857240a0ffa642c12b06a121260a5825c8f9732143dc464b85d6281a20fc4af0ede2e0a0f5ceb1232210948d041e39a361ef20e1c1c327421a0c25c85bf03d61a3c0e1884903c64e8414d829d051e020c32586831b6654543e541e3851e0a7414d81e327421a0c25c93a10d0636cca8a841e90930b840e147cb80761d843af916d2112024c15f88490f952dbe8458e4f086241fa20fc5b91d5645b484482bd04be17b420f82c1a31210948cd41c3838601bc1608a11171e0b5c0e58b6f0d062e6405c849901a21e7c422946b17590b060e1868f03d61d6435e94ff0d06) (ReplayFast.packedGroup 6 0x555433495eb2be64e944a18be70eee20ac42d92ed08720ecc5fd9599181101ee4ee93190d0a1a6412a824f04b218541b486730cee295492c8355051a1d4c3a58a3700f628b45178a3320520e7c1d992df147101ee3b886690d9a4f9c4408847103e1c7c296807b14925624521407ba3a229b45128a5314ba4e2c1fd8ea300ae3f34818807b23111c7e3b893e71102211c48e8a49039e1c7c2d7491d8ee24f9c44088330d9a47445368a53123a2992536c77128b928de5268a2914e6295c9f081cf0eee16bc814883f073e0ecc40c8a7b2772494453649dd8d0a18541b48a3713b957a60e686cd2bbb1dbc257903eab6b0f0496f4a3783960b5c33b83550ea6278c51b8aaf073e4b7a557d4c92b6a1b345e04a37946e2ab45598aaf2b5a40a251bd5db0d9a2f04a8e8bc693c70b5caf593e1156e192c5e249dd8c2a28dc1cf867706aa278c4ee95b5146657a44ef4a3786aa185451b4a5987660ec44f24a378cee278c33b875325be2776aee8a3714b2276c4ef902913b929660e3951d29921b345194a3794b228dc53a55ddabba57d41d98a37949e28e44f284950c95278e4f18a3714e64f8432555f785ae250aafac9dd077229629d2d427178a2f7c5f393a517ed57ce16b893eabdf0b5c49252e785b2231255ec2d717851a1655e92e717ba095434286010c7a470c2de83550c2a1d7c3ac84bf1a9257643b781cd0286052409b8369207e5494365923705fa2fd4a29847f0a51578616c8a16a5cf295455e82550d0a180431e95e7238616f41aa86150ebe1d6425f8d492bb21dbc0a18149026e0da4a92923705fa0efc0af9453032a11fc2ac85290b4e4b9caf04c1d882a01b255ec6152bde0d548e195d90ede07345ee84af28ce307481f884b0d9a1fec1b4852d0d86569c55e55efa38657641aa83692bde0b64af989e1076256d2af9d5f105b254744f04c1d86aa0da460e55f194560b6453c4bdd85d62f72aedc1c72bb557be4eb8a172bd3071c36695daabcf579c5254a6794ce2882aecd5e92bb12fd616b8bf4abd30bacaf44bf585d62fd2aecd5d914e1299e16c8a66abdb2fcc2968beaabd70b5c60055e985ae2ffaaf3c2d91435470eaf391c305ae3012af3d1c314ed5796ad389e0983b1dbcaf281cd0b5e210c43e86eb05d63072af2c76f2bc2220442395e3839e16baaf0c6eb27ce28c63658a30abbf294c524840b14c901ee2f2807aabbb577416b95acabbb0ec44ef55db87625322aecc2d91449575e00b8025014d57565ed82d7149152c600894b0aba732b41804bdd85ae2f72ae8c4231099573e2118f0ca9e71d843af875906a60704a798ed98ec21d7c0778ed8ab9b1dd41f055bf84a609241a84813813656fa21ac8130869572e30e8d50ab931dc41f055c79f820c5487c55c5a2da1a348b555c3ab86155a7d3cecd062e3e9a784c3151e1153263b894c8ab87155426a8592ab8317e49525233806248ca60ec6cb0d9a3072adfc655051556f60118300ab77182420b50ef9e160c5c87755b99e8a3d4c22c8f3098871d4c61ec74b0e611c7e61e871f091e310a17bc20b05ed2b3e1d083b107662b3aadbc3a1186a0ef45654d1d83d217ca622c3631825220e3b8877518b91c7e3bb81cf0b2e1d4c3a586690d961bac440887b1106211c42787fb25f60f842ac839f0e3e1cd46224c3d891e30f2342c7610ea61d7c3a591791a3a16ec34255b5a41a56ce2ac8cd4a2c345b48a8845922c156c68a29125226f116489b53f7838e0ec4ad393f702e556be1d883b315d92b361d883a115992bae57582d92b5b0ec41d98ab895d70ec41d98aeaab3b194c225519fa33e10948c754a78ea64b7a48bc1cf1211206e205846d10362064417883f294e245aac9c7610ebe559e048808f03814876254848f13dd295652a95932acd442e3b0875f057a0afc8854e3d8ec21d7c71e957b2439560e0088013018d55f6079838905f555a6032841aaacf2954a5d55598caa0a1a842c2f12839197e32f828f053a422c842842b1c9d541e04d81c094ab125ca8393a10eb21e4434182df05c229dc51a835f05c229546e255078cf219dc24b9267059a541cac182df143a0ebc1b19028aa570a74839550785be2892a3fc17b015950de1808352a7db0ebc81453d18a021aea9a0c1b10739499e16682df14511fb63f6837ea0c715d49a04f678aee54ac9e84e3d8caa0a1235ec6870d79371616f8a708fa301143e84c97992e0a7c1489068992f418c149911e974b0a4c7ba4b958b06499a52aca55298d2db6aa886cb1b892dae0ef81dd03c250da24bc497174a325c31d87590e9655e2095c759041647f40958dab140e14a25b3ce3d04663d9a505c6092a0d242624a840b141616ba46ec6010c81125e24b955b174a19dc5ca852d0eb2237424b87530e964d2ca8c8b6712120da4957820b270655641b191cd10b60e7c3988b84941750bc9c54909892e282c4844b67895e55f2505d55912325672484ca0b05ae2daa46ecba50cee125c5b6890916ce4fb446e4b678a5a2e52484cb672acd237624b95ad0cea19cc0e188dd123224229f6cb950a5a1d6424b867527da052c9b78894a7db125c0e18b950cee19d420b95690c8651fc33a8673092e070c46e836327d951fe98d8d2ca7db19cc3a9848b10b60e7ca3f8b8527da5652ad6cafb05a62daaad5d5251be610a46aa55a98816))))) (q (q (q (ReplayFast.packedGroup 6 0x408a752cea308a2117c7524feb88a2117c7f555398c160852a8dcff308b23f8aa2ec4fd1df14c861118e3499af08bc66b4e9389fa13d48934e0f9d26381c2788e0e9d2713f427a8e929cc74c84731945d1c354c86a8d93211ebd546e11d8221201d529e73182391c35518627a84fd2185517611d82231c65509e76a822f231a3b2a99bcfcf09ea3afa721ce1b052e390a72cce592182509c72b4e59a66e509c2108e58a66f4cdc72e5427885210bc85e53eba1c60a5c82b539d83924e729f3cb5505b22c429d2d3a51cba438421890c0a74b4e9421684331cad4e96731842f218d4dd69ba8e631cb2108c72b5375a8c210ac21890bca6b74fac299506f874a41ba9acd1251cee10c48a153499e6e10bc7095345a68a3a2473f842d1d094d169a28433086245429a2d155085e45aa23cc2bd2ab107c623c81f093c707844f1412b8d7204aa81dc05700aa40ea99bc425219949ee84f90a1084a394a8dfd0c921a61094732505191ae0e944b34295852a414282dcf9320b60a5c87650d188aa117c85f505da0a60a5c7c350559f120a5c82a4bf7a0ba2fdc863842121a1417686090cd0846438214ad1bf20ba0a547ca5051a0a242ec14b8f84a32b07249a451358eea4d149ae511598ba0d7c608506f82a63362831d539029940a6ab5842d084e4482331c7730cc53d5607884e08cc7129c33193369db3187434b4d1b9eaa13c479a4c398eea0f9219bc6cd066d1a563ba869497f749ec7794bf7884e10b485e4bf5a6b2490a5f9d06b1c8a10bc8374be7839e2f963bb935a97b3491ca204bc7a6764d525dfc27102be0efc1cd4bbd84e20f041574bbb874230e25c1c1652b852db60a5825e957b079c0428264955f14246724a7b89161a8219ac7f10fd229a419a4a6b828656aa52bc4a914ad29a60ce838291030bac4404a678b021cba532c5591a81295e0e690629473123c45c420380b2080a394c6610e510c3651c830c946f444488f8459222921ee46182d7126d01ee43d807a922f00ec05348378ac620da03dc07b2bb11c7e175871e91030b5c603471f85ae2fb2325ca5f05b2287a23fc1cd2aa101ee43d89170ede01ec52a87610ebe24ec32592f508fe220405180a103a21c7c8f884a900de020c0158b8302b64dd2440c47f0952245c1b1847f00f6192c44081cd122e1dbc2d788450f3e212c3fd8a3714ae01bc06880b72b4e2ad252bca5514a60992440c2eb08ff01ec32592f51276245c52a87610ebe220405180a103a247c438f80832bce00ac9d3815b0382031c23f8d49097e579c1b181cf226a55ac1cf953303291c7e05192f5014247c43b0875f0e3d22064408363122d220652b81cf122e1dbc2d7884b0ff6579448b807b0c96579c25f861d2285192e48b835506d2220451c864b09521b0436182eb039a1d4c3a582d7226a2fb4603839f2a35192e25482eb05ae192c55a4a37839a28da440c88114af3524af34881922e29943a583550ea622040e791350d860e7c1d98a5f2a3629e2440c76f14ae220442381cf1f39295e1b4830d06aa295a532c917039e0da418683550ede16bc4258a650ff65792532c84310fa295e9f3861d2bcd294e3a9874b055a1cc251cc2eb157928de57591348e3f1c7c9638263003a000a4f1ced900552466132825d0106086248bd1c310f701ecac047398e7216b239dc76f16d91c7e05093a7258d145e16c89d6825703dc272407b80f61d6438f820b25561804334887b0c6e1a6433986770256106c48b92af2706092c503891903960b5c1ed8363284e57ac5fb8be717be4f84205873b1036145c8ca49198a6613a433b81cb05ae2464af78bdb17aa4bb424e91cd226a0e845e449198cee24645f295a92bd924660e584af226a0c9c7d849178c0201ec3ac871f041621ec33b841b02561a6430a8669122e0d8c33b8669122e2464aef94b9225d246633b94b9039e44d4536839f07661b2ca538a6a922f29345148a5714e629a43bb891690f701ec3ac871f04164aac3008a55238618f4aec81e910f62f74257811f270612fc1b1893b123121ee52a86010c7a07a48e1807b06c621ea4eec3211fb121ee8e1861510f52466a3b8043027a03acac9802a90f7579caec84bf12321b2c533852d1a921d4c3a5887b0d821cbcaf849199a9229b243dcfb128ee0c54a4f80eb21e91c7e48c861510f618dc38f836305ae24761ab8bc48e3f19dc38f87530e96072c16b891d1a362aba48ec1cb05ae277448e83b310b61a145e0471f8cee1c7c4f1487ba3860d8c5ee91c32bb21dbca33884310fa185443d93e70d961b0c5fa852d177a0b6c60c49198c8e01ec48c86370d3228da323c3630c8d28de33b867326364964a5c95b09233470c1b1861523860c343668918945f55a429449dd85ae555248ecbc718062f84366835f10f524668e187712bce57640e78d49207d1a16366835f299104ae30086370ce619dc095430dabc228d203dc6850c6e095412c89dd00f60da40a1931906aa0c3243dc1cd2bb90c3633b86990c2a0b5caaa871f061a144c296887b0d862f5a43dc87b0d9a1b0c5de487b8cee55540e595dd299257b41fd8fcd10570c94798430d85ae19dc34c86010c2a105c18695ef1776248c5ed8bd912324bb2186c1cb1fb20c345e08bbf0d965772186c77103961b349f395dd299221ec5f9830d0fc6507238fc67705ae) (ReplayFast.packedGroup 6 0x4aec12c8b0716114aee67d800b29c235ba583cdb5001635bc6a68de107a60f541788b069b7f36ec0058d6f1a9a36d46f08d39199a0f441ea82ad04ae36741ba8b089b773534027821d045233ec6958dc29b6b33341548dc71982010c04983d507a252846da845b2cce36fa666cd171b8e35341e883d307aa34e46f0829316c62d8466694292921333695d8d9d07a60f545b083d116c633346dd949185e235ba6ddc75707a21d3c1e983d5292236ec1e483c709ea1cbc2c38b68a5770f541e88b630eae1d3c1cf83a70e622dca6fac5fb0c4d378602782b31a7137660ea92ba9b833704a5b8dd90b4637d422a84b51bc15a962d085a32d113706a6096a526323702b52c59f0b4649ac6ec84591be95a8e0499272ad43129cb2f569f81be13d4b4ec6ab099d3c1627e84f11e095a6e02380a68f971f2c0e95699a64a0314ac75697aa62491c61c534783924d1ab44c605082d05a60b49688accb00ecb32569595ca12c44ef569389025a1c4345683ad06121ab48c70d0e695a3e2c99472ad1b05ac38c8398ad171814a55568982ca00aab43c1b108f6155ab42c48109061d64b41c1b70a515a060d88556acff1c342ab538982d64e22b3ec7110e2a1752b3dc67710d11b6e30186db0ba959e62528a5c89bf147c27f853f24ca172c26f5677808e528ab3ac045014959ce33b956aace311ecab4566f808a029ab36c28d015559ae01d94a2acd3010cb33c18f014d599604a802aacc7024c0154ce98bd633a2026c04d0be247fab30c57707724ce2b2fc7730b59596e39185e10ccd59669a785b926dd1f5e0eb87d6a86b073ca1a47a7807e1e9ab2bc3d30db21d8ab1dc2df2c75588617287752c41374e04f8dd2ab1f01acb2d51c78c6a18bc2ea4cdf8dae1bea012c01519bd005e00b8025015141f68e38218a0eb595c19583151dfd391e83a907d0856391a8d0d6592342563ab2ec14b02865512b2dc611083559667178e2308463892a19c38f2865595e75f83171f35592633c880b2c920b12b2ac5c30b76190a630c6b305f9312e63086c50d82312ab29d653134e1b0c4e856538d8a1b044d24f4b9eb63ce422b8f4aaca3006c05e82171015593e3c38e8d0895593615580aa8d631ad43588762ac971b6c3b186b50a51592605e8288ac8f4ae4302956900d6202ab22c25503dd590e3038216a6571be49955641849e4bbab1fc70f073958f692787170cb60e6ab1dc1cb2c730edc1f1536585ca072c24c93648703511c1c056378efa48c2b1ac6d50da617523d1c4b10eea1ff43d19430ac6719e4a3d563186da2252b17c36f04b958b636c879098730bac61c55318ee654c2b15c445091158a63bc872eac4f1d0c34b5531839a12cc2d74f71aa623dc2b12c77b0d45137626e8556ac4319b405b900e8e3f17b4903464bac422c4c16b89f88c171c7c32542238446182c11c822d1ebd588e20b95bb2c3318343b155e7aafe58621adc35b061930ae1d98c2a97bb2f74af3562185d60b644f4561f911a0b2434195baac3b043408383d5260207040ae93a6ac3751f4015930100be0b22b0ccb490d8a2d7ab0bc9fb05d62d6ab0ac21d0462408ab09c1dd0595007e00b801f010d1a060418680abfb57f459c561183960f8a615c3a118553b663b68ed8a8e351c406a560f823e05329f3d3e71ea113e686090df09f23bc2b03d6072c1b0bac16f8b9eac1736cc50282eb171d582653b82df1765581e52f82e1141158161d783b317254dae9b580d8ac071714ab45599ab32431427e8ef4ac03021c02d8061090d57fe24f937c844742ac1118f82abfb1b0459b55fb883a019443455f980c2021aafad0c508623982a0ad41507c9012e0258402abe7195c2234a698fea1fc43f287e914d20ce2af6c587000d57ae3a987470d3d57963a987472bbe1a7aaf0d4e7055d51263b88bf5839e2fd21c2c6350c5e497215bc11f06a5065e16683a304d21dd43368197056e066c0cf9448832f1f743ed87eb0fe20e140cb93548fbf4f2c9e7881f0fbd577e318863724b955be31d956b8efa1a929f3cf3108463cf27becf7d27cd5576112823f205940a6ab5902922561084899550f844a08fc822434781de0d1a648c1cf192120b62ad882ca71719c49c554758caa51d26e5c6db1b952e563888b94aa171c34aae4c858dc63212992c6112a1d136e329950a824b049426d4ff587863fd2206c3eb081938762d18e1ca01f12c49924c13a156427c21190a08c17403c10f8f9286bb55bc1b3835c88e3182c238435d86ba304aaeec4751b55088e1119004ab87115489147cd808254ca122c2450f9a1fd2ad8c9af1372130c4d155ab8ca6111aad4cb35094e2ccaa9cc0611b555186210842d22b93b1e02f953897f713c427e8ec68c5351845fd40818102129c314559989f613dc775558986be2c72109c60b04253df616982e717fd1f5e32887d710f1398e7be8e62aadf2cdc1af8b1aaacb394c855822f2009180630085ef0c81556696e8b32aaab399411d8f948d2b1a549aa4b1f963e0d7c5ab533ba156427c2188e528d2b4cec34a52bb80b24aeaa13ced50442509aaa8c1df03b60aba7bed5652ade3df2990c5090e653dae78684f11e2938ce11b8e329c833dac7208e2f1c2e08b470f4e41a64208e410f8e40a6434c8473d4f6baaa2090c11582371ed55546aa88f61045e3edaaa8c23b0442)) (q (ReplayFast.packedGroup 6 0x263c8dc8936a6cf10e49b35725a712163a0bbc1772c21336616f8cd8ae4706d43b1434d8db20d323ebc2b30fad5c860af8394aa9f12a40e6954e9ecf1da47b3571f91e2102c476571d8496085ab8dc5eb03a507662f381d8ae3346e44a142038bfe080ab8bc6fb2e2b1d443984947839651ec4a382d706ae0f924a3c94712861deca8a97138c2a1a7a408c8112e2346e425b4a6d8d920d8c5365335840a50449758271060120460e68777095216bc422879f108621f4408933500de5c4c33c956f27e65c444e886152a2a25741b4941b24615c4eb8783f107e65c4ca3482d72bde251c696877b0c7601ec351571387e20fcc493896f05ae396299ac7fd2e1e4cd43bd93f3124e1a8c6b780b900f6035a99ad70f07e60fdc4a38997130a19e4ab789d12e221854a8a933512ba03d44d957118cf255bc4e8898507e20fcc69686a502961d243c8902906be2572988c2df2621088e9078222acff0fd41fb967eae1f0fcc1fa96fe937b15ac4de88daae1b04fc6a8570b868a085ab84c5970b3a263ab83c8e7271223ca4afc3f507ee257c9c48974ae0b254c07a89aa947346e451c5703915a03d445e489d8ae2156c44e96f9117d5beeb7d89c50ee62732b7dc76d0ede27028d2c459234926f64de89c8a8430fd41fb94210a9e06c43a98736937b15844de4de987ea0fdc6f448d58952124c4c7456b91aa15ac2bb89b691ab235c2af88d4adef073406b879f108a54c28dcc68323714a6e205873d270d46e61f983f5018a12228ced19d05ca0b4c454519d91420b5c4714ead8e6a1d4c34f4563adea5bec2b197030a660fc41f983f723724a6c75696f709e210948ce4eadab3e1be496a83f11d5a0c7489451b9804200648dc863b010d46e60a083f107ee46e48c5d18b09ea3cd28dcc3f307ee46e4211919d09e63cfa8dcd1b909e63d62b81c0070a5e594ab80c3f307ea19dc2444ead87e60fdc278919d084a05047564563adf215b42b189b6adff19dc24056fd8ea24d6ab7dc0270032029ab7cc16128415bde1f883f3231e3a548bbc42b22ed567e1f883f322a6456c2128e86914b567c45282cd1151567e16f959eadeb2344b7a81611336057c4b181b1029e268445d8777039e1c1cb7b8987093a38cab7bc3f307ea122434186771252225c4d142c3818a0b0ab7ac007134e0ecc4d08007134e50844cd83f107ea157c6939170a88f511c91f56f38b7217143178b08ade31b641a693072b215bbe8f5941eaddb0b7c4fb56eb86c62c0ab74c1d128a55b9eb4c8736adcb0b944ea43818e060e02b71cd492b515b86795832b1f8d5b7e193832906223ae2b6ec03f2bf1152e3b1854b2db15b6e58a82d713f55b6635884e4adaf018441d56d585ae2c2ab69c52d0b255b4616b8b10ad9f0d8c90656cd895e5b2e1b1885aad93547454254ab8c1a1b8ca5556c78d822a4ab56c1c90ac21ec2b0ac14b241f585490796acad8b15cc2b68b4aad8754744e948e1913e0b5c4705587aace561a349c5eb0d255b061728a78ad7f27ec16e8a12a0db28448368bacad7b117c22a8fca8dff507cace86fea737278416b8ab48dff1e1c162469380724e6a348c6910d261bfa9cdd39b07f91a468c386912321585e7d8829d2289582674d943c94ef585c17382e514ed2edeb0482e1176d5aee52f82e5168d5ae6a0f8786ab8b1a2cae256b78ea60b126bec2931af9598e0ef806107e600ecb314d7d8566193c6be800904d95ad622f845523015ace29f858ead630b4c1728a1eaa0f172ca8356af85ce0b4c1728a26967b124c59e56adac2a3d841148fb6ad571dec3525615846a5852810c22920415aa633c807aad4f024c157542f8552510a6f7c7491bdd4cfe05c933f285e54c2b33c1c90ac216b2b18c6072a79589e3bd930caa7b047ca9e5613892e1a7aaa5c6e32a9557fe38b839caa0f09d444945458cae151422654e388de563aa70cdd3265a112204cc09908e61122a61c5c50b7a18f2684cd0908de480400880132986106aa62c46f083552462f694e2a81f119c6b953fb8a7e13929e9c315064e0cac77e536b840a0b229a9c4fd22a54cc636c9630a623072c1da936aa5774d4c0695243874a4d7220ac677082a121a65bc2e705d627f241cc2b32989207665b8cc08a7b16849e9446b8b8a16f4321419b88721c1c0ac93930a7a20e40cd881d08d50dfe0a9837e81b3039c08981312621034e069819b01b148963b687f50fee21f443696270dd53dae05c95fe9c67157421c853d8b5a4fec29e4de188b2489239fc73f07051d9e16780b701a91ca63b387289b8f0a0c04b95069b870b941b39242843f087c1108e529b7f38cc8024dbb85b619b43b9953109664cc26dace931ed536762e185cb060256426c1c2d3281d35be31d86a0884f45548a884272299353631986390ba934e63a8839899f717242e0863c999b17242e0863e993b170c2dd863c9773077cb094b09a5da1a7a583c3d307aa0bc45b041ff809e0f441e983d51a9a33346da8d391bc2002c6b78dbb160e327411381ff055a36741ba8bb916120cbc12a8d8283ff35340278dbb160e32741138055001635bc6e38db51a72193c6f08ccd051a33ec2f2803103a61ee43e7920504d60bc40ff4dbb801635bc6a68db51bc2371c1e887610e9e0f4c1ea8dc30d3e1a345e782f117852c1e6dd8d4d1b6a37841e883d51b7e) (q (ReplayFast.packedGroup 6 0x1b042a740e181c202ecb2941599a4e459c8ab845722e104663cb807e81c3009c070801907ee47bc05340e185b603844db80bb13361dec2b692fb108621f42a789b70ede02ec1f983f726b614cc3ac80f50d3e237c4a740e185b6066c05d855d02b21c1c2cc81cf25f620fc42288350f3e4dcc9c9843b0ece46e4b80970f0162122c3c780e112524e1445d40e18e0e056497d883f106a14ec07088450f3e16643bd854f01760f9c1f983f7105a131c299935b01ea1b243a2889b12965c0cb998a6d0c2e186c3fe87b300e604623b3c7070b321dec2a780bb130e20b44a686cd0e89066e16d819b118612dc8dc893710f602ec0e5819b0916153c3b883f307ee14cc07a895306be0f94338c7f90f424e120cdc54f0ee25c3c4c7819b0ce24fcc49b47458ede4bec421883f10fa213ca8a86692e251a26261954285b7153c05d83f307ea0fdc3b3868905b6268c4e089b9105a26bc25f968485b71d9c34491b92df6153c40885990e0e20dcb8289372e52230c3a282db095621b476c897a906f1c1c2cc91b92df6153c1f983f50aba129c2d38847106e214433484bf090120de36586cd2e66225cb8148118176266c4db892f117e15b43c94767adf602ec3b3819b133626dc4dc88bf0ada123c2d382eb108a1e7ca34419b90221574247819a9023153c05d9705106e26823b3c7410cd627044dc81cf091e05647194689adf6153c05d8987131e264c4c58597105a129c2ad8707129a169c3668843108e214443e835f2a2a1a2468a466385c2198a232c3fb08c9153e465854f138a12a405d89a50ada07342d488450f3e1d9c4a191b9132a0b7ca34454f9196204446a854f128523564e284a9017626942b681cd252616a2408c8cb2bee153e2e685bf0ba2171c48d88cb11aa27344e284a9017626942b681cd0b52212c3fd88450f3e210c43e91b9132a236c2a7871d1021153e8dc8995138a232c25480bb134a15b40e685a9107e20d401380190a9e26ec9c980a7177e25aa2a7c3f507ee155c6c9854e91b702ec1f983f72df9235617589c5095202ec4d2856d039a16a4422879f0f26250c8dc94691329234e9118d109023232c05c89c50eee02ec1f983f7130614cc9ad936501ea1d64481895b1022251a3c1c4f11e6114e674a8e9d08463aba05dc539017627144c189110b7e171c3bb95e3108a1e7c46587830ef6234c481864300f24c343fe89428f0714e44658783138a260c48887772bc621143cf81cf0a5a26c44e6933f2e320352469c539119602ec4e2898312221ddcaf188450f3e1c74408938512851e0e29c80bb138a1c7446582eb05ca0b5c4e689031022250a29cc0bb132e14b429c87830176236c4d4881b11a51eb62ee8b3f0bf24c223c1c5390a5a26aa29cc0bb11b60fcc1fa8b8d136e230c46a85390f065c3c4c784392326102c4bd4783817614e43bd8b8d11862354365878303961eb41cf83a10e6a1c3c4b347ad91865c9c3b88363275253249d5887a8f0702ec46d89b711862354b9385590b0e235c25b8155038a46e43c181790f5a1e7c43d80d48f070e7c96f870f20a114e625f80bb171a2704b9496fb1186235446d89b70d96166c01083f100320fcc1fa83f712f6377430e8d2d2332469c8d88087081614e44c78783237201ec24048d591aa2704258897a971b2e342508dc30176236c45f876f0aba169c42587fb1bd2073c6a04de98176009c00c8de89b8702ec01380191b8637a62c380a69b871dbc5c6946710961fec0e680bb1a830d8c3b78007073e0f825c6c0bb139e22d423f884b0ff620fc40c88db12ea1c745c689d11b8623aa5c6c8db12ea1574af783630991274645a91b9102225bc4bf80b926cd273e25488b4936712542568992932f0fc41fb810f12bb161c28848db8b0237a240dc5611a811eae75a83151db515ae8278f83052e42b205dc0bb13a20d8c3b8852d13661b2c1f883f3139226140e7856b10b6578c81f83b110860ca4188862311b61f94a0e8905021e25741b495cf1e1d15ae4cb84ad139d02ee2b5963b0176206c4c189110f5626ec2af83b325ba0b5c465481b8a5a1b2c4b9881b26be236642587fb114b0ecc1b191bc903712bc45e40bb8d8215ac296963b0ed226c44c18911114a19c405d881a914b15acb1d8983114a21143cf88cb2e320b5c0e68983122203523d5c3f507ee4e24b9b896b0f562362488c4af119522963b49467119515ae2b588a50d82250c4e2898323722e344ca48a58ba200a41aa836312860d841ab8903266a256a2b5c3b326062294981856b12220b7cb9c49118ba216fc2e685c712225b3c48d456b804e17341f883f507ee1564288810f0ad64e241449420ae73230c906836311954c0e2e885bf003247fc01483f507ee5ce49c4973706020f2c8e5973b0ab24b7498188d6ae770fc41fb81430a215ce61f883f72e7215644de810f0a215ce696e963b8d822712923c7692c76491cacd499789161254b878996921319c4484500f86ce5472174c2e9201d5cde2c196f891ab122cb8788d4ae6b009c00c80a8ae0b0fcc1fb86cb0d9a5c12b8cc8cb132a02dcb8c5727817202dcb93530382de4c0a4a6c3f307ee253407a8988ae070fcc1fb9702ae670fcc1fb892101ea24aab98c35729095cbe49b82d913815cb684f90a308b242b271dc21d1c755cae3ba82d90d2d5ca6335866d2e4f) (ReplayFast.packedGroup 6 0xcec28a80ba86770064010808702ae009c1f883f305ca49ea07ac02701760fc41f98d2d0df239c407a8e7282af00a447f88e5114223ac0ab848b09325c3c476415782ae146447d415791d602ec29788f111f64a6c22088ec81c702dc16780d680ef00a405d852f0a62125447f88e511e223bc47d81170da2166c4758899004e0f9c1fa83f711424a6c03b8073039a14ec47691b92e02238c05881b10ada16a4421883f108220bc3f2878f10ce147428d868906720cec07185ff098a23cc9c485572cfe239c37e890506ee055c3b494830f16487c33787b2892b02ec29880210052171c10b8563092a165e05d85bf07e200641fb86f9028607cca13456392e201e445d4495817614c424a897b116a273c1728519804e10d224ac02700f2125446188bb044e13242ac889c8a2b16fc00c86f903e6398a261c56d1a29125601383f107e64074212901a888346e48ce443ba372264a21ac77717e9102e155943287b7009c1f883f3224210bc89743799ce6108c73d416f884a10c48994115839e242207ac4211ced00a61bc80bb0db20db497e933107e60fdc07a80270ba200a429883db25fe19e408a897b12e20c041b99571087626146c8922c822b0f6c0108019010e045405d933107b64bfc33c85310efa1b641b692fd023e0f4c01385d100524b1c96b876306024714916838b0b1a26f478b83292b3d045605d85310052006408980bb06da050408a933107b64bfc8dc853125fa0fcc1fb80f5004e174401485bf07e2006418081f302de10d4278840b213d10d601389a1130e4fb4486440b804e0fc41f991211ce23eac119971e82df05bc01483bf293e158a1edc0bb06da1b6440d437986f202ec1b683d9804e02ec1f883f70a6205046da89a286f302ec97e836d07e60fdc07a85d100520fd4298897f022a56c49c48300822b009c1f883f307ee44c489384251cf1022e3688688804f009c05d8115105a0fc41f9808b13821dd4b9488c309620de434b861517ee4dd425e806f237224dc3b381f726620d5c4a943798176022c4619727004e270441684b1039614c44d0852f1356045443883790f4226dc06b84c300de0f621bcc8730ff621ac4338027138204541fa83f72712259c92188d72df2542c2ac89c9074e1ca2045c115105a0fc41f9808b06f23962045c08b2372009c05d8531022a0fc41fb814107b6185431489a3117636ec49443db905a04541f883f317ee0de601384be81171ddc01380bb0a5e045441683f107e626ccaf1884510da022c4d789890cd61a5c30a84bd17ed022e05d8531022a20b41f883f307ee022c4c383791cb205043144379804e12d2045c115105a009c4d983f3081612d48664027817614c41fb852f022a20b41f883f3004e5c3c72c81410c5226844c38999081612548664027891602ec2988115105a0fc41f984b723725c0405881b107b61ddcaf188450f3e009c45d89290ffa01bc03c93750c7623ba013c48b017612dc8dc9701016206c41ed87772bc621143cf84670a5e009c45e93851255009e3bb95e3108a1e7c41f81cf022a2f942cb9735051a20b401385cd07e20fcc1fa83f707f642f485f90c30a2a130c3c7808b20a60a2c1b99389098e4e14497408b811619441bc826f0f1a11021edc0bb0a620fdc2978115105a0fc41fa89ab1342230c1fd90c3098626dc9c4967f12ce21944e443d9822a20b41f883f307ee397c0ced0cf084a430a08ac435105a185c2cc91b92e120f6c1ec835501760f5c1fa83f705ca23b42978531093202e4b8f88f111f623bc39e929b0b5e239441f86d9103211b43a187410a3a14640ce84c3022a5c1a21ac0bb105a185c2cc91b907b60f6445088b90a5e08fc11e88bd1186102c51c84348c2f16648dc83db07b220b405d861723aa20dc17589930a5e58b44284837a37220b48ea80bb1172230c463852f2c5a3e7445e88371159185e2cc91b90c2e02ea2ccc0bb105a24ec8ce8897115214bc495887b0a7651ac41f8819109e249c05c840b08da19a42cc484f909e02ea44bd19d12760f6c1ec80bb105a0b5c29788bd1186242442788b890a3255c4e093ef135d20de9fe9386905b20dc05d88b5105a0bacaf7897f2372185a416c0bb12f614c44b888b5039a14ec5f2882d07662612416c8b5039a14ec3bb85af07ee21444ba895f23de20b2428c71d107e206445a853b0176274449292952b2e25fc4b7884f8cee51ea408c8b5039614ec3bb85af102221144b7879f23721ff4492483786c223aa416d033119d206e3be863b0df50ae633682b8902302e424e93232b351e5e10f8dbe8ecf1ff49cb92b48e8b2f64a3547078ea61cca331c4312105186e8fb87fc8c2f19e42ccc4b72add0ae60fb82b88a9f1b641a8453b895e273a263c3f507ee22fc9c488b0887725cc261895e85b71c3cada419ba1ae116487340e1a1d6378486c40bb8a9e1b0c05d89a1017603844b1819b134e0b6c4d1854f0eda10ec1fb83f52712266c40d88d0887710ec49491b9255226844c3890d039e19ac331443b878605bcb7a89a10ab2129c2d3929511750b6e05d80e112c6066c4d3870f2b6a153c3b880bb07ee0fd407089632712266c48682db11a205542b483b519b222ea16dc0bb121a066c4d383f707ea03844b193891336009c2e683c327ba0a1c8dc898708720b6c16f88ba85b70fd41d790b28337)))) (q (q (ReplayFast.packedGroup 6 0x1b044644335802e0e7c14c835705e20cd48de48e185a6238216ac29905620b54470492784be076c0ee962f003d249614c8017073e1dac9c04923837606fc036492180d2365248fc5732d41027e04f865b050d246e3a3875307e21a721d1c3a317cd24561aa920c92230c5c7cc490d818600aa485c3b526992416253921a92070e740e082bb262923fe16f89ec8667160c199487b8146028443d48fb84aa4a02479c70d0e6123c6048947e91df365c34f462da4b24e22315c5d5110a18f22d8c62d0b6218aa476c6092c31006600c96f291d70064a1148e78032541a472c0191a99238e00c966491bf0064b3e46db80321b6a46dc019161105a600c816891af0064b0d48d580325792468c01927bd233e00c95de870b00641c248cb803258d2463c0192c39230e00c938e917f00648e348bd8032278a45dc01927d122e600c8b98916b00646f348b18032505a456c019289d22a600c93a68223006408848a78032490201ec0190079223e00c888e9143006497648938032224a001c0190005227600c92889137006492e4899803247ca44bc01923e121ee00c91f48057006401545d58032175219cc7f50fe21f943f4833890e700641ea8e9b195250f2435c78729c256ac7464867862e3e02111c14b0445202640483ca90cb06ccb9148518b821724321484f83923d9a2dfc1cb0b7d20de336972a905b00eca78481187824ef210fc21d043d1f9e3868a668f6300e4674473f83965882340c0c10d01174e885873e85ef174c17b478f80725c6a20ac0c308291e360e58c3889bb0924b2c416582ca1372205c09308151e2e00c82b105324c023b3c1c90f611d0e1fc8ea48e7f195471e473d86c6576a17bc6dd05ed1ce69788d888d2b1dc4a8a466fa65a39b2328c7971ebe3e0c1158e1a8c974fac7c6461b85320b5c9738298802f554400b44c38952130a2dfc2d707c916760ed81dd0446052c731437d82a615d49a342cd859a0a621a6c1e103ba0dac1a6437b88b63a521bad1f727090cce0b081d128750cc63b485ae85330a642df861b0e5212ea14cc5bf06620a643378333093a1ca44624299866216fc14c81e103ba077ca3e923b102a1d643348753118a06c45b5839d115e076c0ef81cf06ea228c17083a320ae3e3414b869486eb22ac1ba835710b50dd60ed81df073e0aba14cc331039a16fc14c837b05d62f942df833105320dec17581e103be424c1ba905686f70dcc0ed81df06661ca41bd839f055e19421bdd47d0eb22dac4aa885b06be272c297897d253626b214cc5bf06620a640f081dd03be51f491d88150ea64d044b443338c3607740ef923b13210a660e682eb17ca186c0ed81df073e192c4b08299055e242a14cc1db03be1f9c14c82a11ef50cc62df861b131a1ca44df866b0b3a07840ee81df28fa2054460866f0eb21d4c05881b116d60e744a8896503c207740ef82eb0eea072c849905720160dec1be833106664ab2394c1dd03be48ea34bd63f078d1a260a98a568cdf16fc30d86890cde2302344c5bf0c3612cc24f898c8cdf126c45b4651922a0e8c4b4464b83c2077c1ca839703621d4c5dc461b818a1a0c5dc45bf8b7e005a30bc4af28911746147952a8b8f2e947e345bfabae24cc2df85590b8e17442b9855d128a24b43bd96908ba316fc1e28573128916feaa8839f114e16fc4999435095e248a2e3c5bf0b8d17367e1831521f5171e4998939039e5a5c45345bf83ba0d8c1ab893f2662247a2d4c4a726ad166e666822286731cfc19c45998cfa0b2a2cbc61b28d515b62128033065e080ca6687c88ac7181c12892ce8a77147c446451987320e5428ac6592885131e0c784c5812a4dfa24ac88d29562252220c5eb0bba3e4a21dcef107ef0cac7c643f58cee1df437c86a487e719dc1edc6f907b50fc600c87130e2e471a1f3c5ff1bb10f6e3be869e87b307242ba84a90e710ddeb57864a82af0ecc1d88adc81eb2d14544951d169502eeb5d82eb05ce27c2014c0291cfe10ac8aa4029884a108c74440278bce0ff200cc157004e00642568376804f00a40ab80bb01ea009c1f883f30282052c8148d2b28ed0dde25888c28177009c05d83f107e601bc69686f907b6109489241578032009c4bd88b500ef0734b4b4029817600a403b8531134101de01383f107ee01dc0a581411b6901de4bd80190d0e009c05d83f107e601dc1b7927b2e5e46e425a407792f6006434380270b7e0fc42e388fb0c82188425a91b907f64bfc89585971d2d00a624580190d0e12f48dc8156804310ac890401980ee0f641f983f106ee02ec00c863b1a5a00a401085c706de5c44ab043d986ee0064014802701760fc41f98957118e14bc1b789af138249ec94d843b127501de0a583d90176052c1bb8019004e0fc41f9863b2052304cb88887b091602ec298852f0052009c3bb81cf10b616bc421882f00ee22b445e88bb07421b4434484c680ef0b5c1bb8029124224ac94d80770cee249a1bbc019005202ec01085c712fe18ec1bb8219124a0dbc4bd826300de22d416b881086ef25fc05d963300310cee3be930c82af24ec28c4077803251ec05d401980ee055c19d8441116a00640108087096e03d219dc15700ee008405d83f100320fcc45a808706761be49ba433b804e394a0abc15700ee0cec172881112f50cee00c8021010e055c01485c7042e) (q (ReplayFast.packedGroup 6 0x7543db890f1a25173e1958cd08a1f0cac64443058656333a007c305001d111e0188055044201fa007c00f19f20cac2874305801e0c9c19486188377093c6fb41b584aa06b62f78594832310c46698888801f06441828329011a34dc0eb800e811b0114089875f037e0aa48ff929f0b76091c164942e801f167c2d08113124a06b49db8191060a0ca46d380df0d560fbc63685db00a206d43da81bb193600bc451800f011a52dc6d241bb8b3e16840898925035a4edc0c883050652369c27a86ab07de31b412992a1269e367c2dc87ad1bd6368a0dac64f1b6106b629b8d6d0652330a0c8c5ef022609542ca41138a6e06b43aa81bb036a1d6c6b481131b020c9c1948cf5198e0c142f793c912660d442e79428822706b40898cf50a6e35a41958cc701d6114c0c88dc0822723140d685371ad2114c6e0811319ea0cac66380eb0323142ca4f4113a54606b429b8d6908a637042238cf50be60cac0238cc701d6064408944479b3616ec2f88d850b3e168c22384591b19173e154839a8a6f0c4418b82ef0a1e14dc2e788c1918a2ff229bc1ad0a6e0c544608cf5118b17bc95148c18a6e0c542cd86188a6f06b429b8143118118660d688c48a1f332c0d681431b0106b628786190bde24e40fb893b035a0c2c18e92a306aa01243ad81bb06a234ac0ed8755036a35b40759429073609dc01596a5124506b61aa81bb0a1e186469581ad029924ee1aa81bb0a1e18642f78d2b035a374249cc50f0c3217bc49c81ef2792092c1918cb89273143c30c84531b820c8c185831d127224cc68c92491a4124e62f7875f037e32e4665824b0c0e0a9c0f98737126f004410a46198c32143e2298dc10b3e143c190831d19f206445d5450f86420c8c65a41138a1e044a499c5ef04964a02497c92f006e00cc644492f999e00bc64f492d8c0e5c7247bc5a3097a23da493c6070c8124962cd8536920f08cc65f48b78b3e16842e793b7116e336a356c6ab0d5a241c685490f8c9a193c68294dd19d5241ea658cf091fb168c8ea8ca691f714c41b848f7a3aa3562352c6a518c522be422879f115d23a652d856f14dd23164628cb491c3168ca5c84b71a0d234e01d80a91193006c04348c5828633d2460c31519e922de1958d0a8b9f323c65a83151985114ea5b85cf0b4612d422945cf8ebe1d342e7869e9147015402b80528b9f22dc2d1859f0b9e111c98c88a31bbd22de22d845729824c646e440af802202ba459cdbd299635c2455cbdb0ae62f822e7c74d296e173c4518ddf08ae3722451c46308b636da229c45308c2116c6eb44539bbe114c6f245cf8b76173c2e5931911b5227e3ac947a90a315cc68a47eb8296304a3efcfa706563c22352c49d093e31ba30dc5732869167616b82e51621166e2f788fa85ab526c12188d2859b037c27984cc84d3140499341f9a46e4e2200fc26903b6077416686770b3607e42ce8851003e0b522cec1f90b3607840ee87490b3a0adc49241f98b36078400f92fd0b3a1fac451861b03f223a447b84af0eee22da0fcc29903f201e44a4461b8532227c0fc88aa8b3b0a6415888e085ab398c352848b11ee166c0ed81dd1cc6227c00b839f05aa2f9a2cdc2cd03b607742cd863b124d166e2ce861b053207840ed81dd121e166c1598f61062a404a30dc59d002e0e7c30d88c91302270c3d1c4af10b5186e00b839f0c3622cc46084a12d95186e3d1861b03c2076c3ef8143029637ca3efc017073e076c0ee806f04be18543eec1cb0d091e8e0f081dd06d24baa30dc8ab12b2252414c82d7002e0e7c3b896110ff2211ca3589508b3b0b340f081dd06aa4bd431d92eb06c616721a6c4a9069917061958efa8b3b0d5c4ac459b83c2076c0ef905f062a3dca166c2cd118a1674464859b0b82227c666892c8b83166c16688c50b3a23240f081db03ba170412f813f2b9622ca2e0c59d19f5166e166859d0b8217242cd863d25e9166e0ed81dd0b36227a2cec2cd0532078497e88ab0c361fac3ef81f9121e0dbc44f42cd83c207743d189070b3a25649758369059a24022cec61b0f46005c1cf829903c207743ee92eb06aa0da4666859d11fa072c1ee866d0fee23a443684b11db124b60f081db03ba187cb868e628fbb186c3d187dd12491f7e3f581e103b61f7a495d09312530c547c64907865a186c14c87eb03f2241a492c3711642243a483c61b0fd61f744748925096223f23eec7a30b92170431e82990562076c0ee825f029624623d1c1e103b6077430d92fd0fd61f741b7962f120e243c30a806f0f461f7e19783211f011e8e14c89550f4625223eec61b0fd6078497e8299124a1f740fc87df12a9249614c80b7002e0e7c49281f926fa2552492c299016e005c1cf937d11f91fae0f081db03ba1faa451c1e103b6228a487c1e103b623367c18315211922de14c8017073e4e02457c1cd01a91f7e25989508fbb23f444f84b311ed09a613487df0fb9228e70d83151ca11fae80183151ebd1f7e24984a512d91f7645b8269091a22ca3c9c5750f250cd677283151d6d0b36666859c84d3575c1668017073e09a45f388c084d3005c14c8925066a271c4c683c3078a259448782690fbe4f2c21b87dd2a161fac9bb89b4869b15cc9a64335802e0e7c5f342cd85320b5c16680170532230445182d3077e0f1444f88af119a1c0c19a88ab069a) (ReplayFast.packedGroup 6 0x113a28cce9b24e5111e1db8a4e853714b4446428f93320a7414d828f20e60a0c14684470dde1464a0f96a31d161094217915f22da2706b2384bc8ddf024c1ea801705760af44df8e8b0a32181c049842522be53ec37796e0888f266414e829b051e41cc14182b1051a2704a0f902f043a5a8c745960b2c8e457c1ff87c90f32111a4dfc03b00be2714a1e499985360a748b9828f20e6024c14689bf0ba226648ab49bf853a0a6c4e1902f050645cc147907305620a342e89157137e3a2c171c2cf05c6335a4e2c1d110e5270e14e829b051a0a3c839828313830aec1ea80ab2dc21d6e04986ef030a019c3ad49bf851a0a7414d828f2d4641ca47fc2dd11fd26f68ae84311d0126ee0e8907693730cac78549b387aa0af430389b2936f0be42ea49b5a2b23a142129150936718f4465c8cb0c3126c644b88c6935f1444b0349ad808e02a24d5d3191fa926a698c8fba934f181465945d1808e5442141c3af05060a347e382931eea510c2dd809f1f7e4c6c2e849a585220a7c7bf44699f7e11a47de49a18a4a10620a2cfc508623882099c145026622124cdcfc108663882167c0550bf6090401985dd059d146698c91568507266c14e828f0536146414690731b5e214ca2180930b8616ec32c82830c7e190c31e82591d16268467749a3802a258a4d0c5c3134245b498c869b22ae173c212915f0a4610740089510934310bc8ab8d1f2dc1266e14e828f05360a3483991732886024c2dd931b22ae0a346778999886249cc745499786d252d2167c0cb0c4e0b3c7b1498d867a52d24c3c0550bf632822e8c4591f75146614685d1130e265c4c6826504b626640498283288638848f18cef0a323f0498c869b1f76173c212899b1f79146621784291f7614647de4999853a3a2c14680930506510c8f18cef133245b498c869b22ae173c212915f1337148c4464999885e10a48ab915f0a33011c0358518932f0a34b5185d08a33510c04985c30a320a0a2e8c9870ba2171a4cad3f9073517464c385d0932722140544991828e263e09a81c08a33005c015821902c60bcc28c498d851a52ea4c3c3d7130e0a6c14f8fb8931723440e0498981d600aa4c3cfa9053a447a4c2c32b10cd260e3bc889b0e5d260618f8f8c92ff28b41af8a4c92fb28041af8a1292d34f844b4497b8e921d643514975823603e24b9c11f12e3153c1a886030c7925be1698a2492db4154869496b9f22416414b90ea8b6b16d432484cf0a6a113a4b4c64706ae303a325d0890c95259e50d82d313d925961958f2292c71acc17f4961912a4cc43018642848b09141f2495f91be15521f8c3d107e216824add22726c64eda4acc5a10e5e0f441e5416782ce25160b1802a827319dc46e412d808604b409c8885128a029c0bd874c92af495c86890db08a243224aac4ad275d254e257843492a306a49ca494f87a6047c0e0494da5060e5a4a5c36b2821252630294fa92234f4c4888ebc8e2b110c38a96810911251e13e816727621cda4a2c01f110a010c45480a69287168448395dc927f1e2c165493b80ce018c0e04939836249a48eb867b090d24be07b86b91a1d249635582cc80ff015c121842b005e01fa491c5e7261d248623896e726491ed63da890f82f60702481cd1b09da13dc799466b81360702174c0b90cd60ba2007c00f1205241e007892091db003c476462b801e18aa47ec00f18c121ce007887291ef003cac3454b801e152a470c00f2db1231e00796e881b3003c06c47c3801e1f0a460c00f1b9922de0078dc69167003c7aa48a7801e592a451c00f1a51227600788c6910b003cab346b1801e1ac2426c00f2c451f5e007907c8f8b003c99947b7801e595a3dac00f23f11e0600791788ec7003c91646b3801e1aca3afc00f28a51d6e00788a681e3003c078403d801e00f23aac00f27991d3600792c08ddf003c8f646c7801e2212356c00f2595000e00780028c7f003c3774619801e22722e7c00f2479168e00787c481cf003c07345a1801e1d8a0e0c00f0381167e1aa8c1524ee529a29bc00f1242106a287c05f04a24db2229c5c50b7a1902202c5ff0f6d06fe3dd88591099044e0aa96ac81b716f431f408d89fa009ea68802680a70aa494f40518d561012007c00f08a637040c984531b82167c02884e90b1501462878113001e036c49288c10a6e1d7c0df85a10b3e173cb229527009a31b4497805100a607dc0ea82c9011a35146b28c931a9e176c9db88a311120fa46ad87ff01be1aac3db84050f0219246978089050d023606d804d0b46372406d804d0a6e22cc35583ef0226591463685db00a2011404693431a7636dc14987d68b47044c06d964518da01444929527009a24bc2f38191196201149a184591949064611481908a1f044c00780db0a1e31b415696448a1f1d7c363874d0c2a1a7402884090226003c06d89251182168c2e79527009a34b48ea88f711fa37942878db88b9f003c15680da8a1f4a94a048b3e860b0a9c1c3946f24d9036e089814301b50326064820281b7238406d88b702260cac2f48bfd0296173c287892f060a015c21284f107fa201c3cd890700fd173e2298dc10a12168437c853281b7036c2e796a506562ff206dc8b707de114c6e085a10b461ab46808cdd196a5a94a7684f518da32342ed86190ffe222467e8ca30a1216e406d461980a2))) (q (ReplayFast.packedGroup 6 0x2e367cb83171d752dae2c9858f09fe4e224e7ca6d261a1dec3a4807d051a024c1c69273139e047cb2681d1129e0f2415d8ba8939f0a3403e8a6d01261a842458679049a0e7c99485f7139e0b24731895116d65bb24e7c28d00fa09344e74b6f92a22dae1aa885a967f2ce4b648b32939f4ca42e891eb139e23fa537c85b166529b6146824d0d1d278e7dc89e31e3529863bc87b6859f140407c88ea849b093416786a1134f4cb425b48e989fa240a275c85b0a2213ac52e44d989b21622275d07509d6240c1898f0490931c4c2ea42cf849a589c1674469802211a21ecc53d0dbe1752168c19f07b10b3e167824d05a20924a0f95528eb701f41cf82df12fe216c52442bd80fa0e7c16f897f05790b46167807d051a0f3c1e48085134e2122167c24d2c4e0b4403e828d079e0f241678a6f04c50b3e12686a1048e0b3a15ec2bd1491198e3608c588abf298c3608a6085a30934b13828d00fa097c15d826507aa1d6c1e442bda41a23a42ad855f14c50a663588510849b0a341268a6d05a20af43318263040e2cfc14c8d970e6d0a664a880bd05620a644544b3f851a295439b80bd051a2c2602280a88cc70a34126804d14da0b449968247058a2054060960b1b560a4e331829303d50b4601f8249058a070c8ff42bd851a093453682d1057a1cdc05e967485a30a34126824705a10b5637482d48937294424d8a5c95133d7479c84311c2929be02289a694db0a341268a67808a544252dc0f125850f3639685a0871b0e340c083cc943713ec27e9128931f13dc78b48d791ae3cdc70984251e81235e46b84310846382246bce0708563cb2370cf3f1e6a109470845198dc21b742ea424d8a32235c1ea807d051a00eca81824d04ba286c0c4898f018a0aec25e91d5211128e632b85a094370a346cb9608849b0a3446b803b049a443a28cc28d14aa146446bc25f04ca0f5403e828d2cda0604b0588d713a10b861708dc493c70c4c87b49d1a65a563c32f49cfa3420a740f549b58b961b924d8cfab1f6e108c7d649a785620a6415d827d1361235e15d88c090e741d46f984311aa11f262d0839d0d661b923adc38d11810a4637886f70b4101f603e828d05224a7a307c9b50c1e3a042108e7e8c1f10a4217914c859f507c25b429180fa0a340fa85bb0bde070c4e794430522325c14f831d11ae1ba4933429fa8f6478a148c28d00fa07d42dd89cf288617bc026824704a60a4446b875b0c1e269c16787c885230a4414f8b6f10e5273e146807d03ea070c0228e9b015127367379111084a444a4e0c097018d26ae3a787610d3d269e3e4875b135610c44d349bd83fe32642188dac884f109ca30916b084645620f5c1eb22f63a642118ea08cc7391c4de86631c9126f621184251c9926ae8b9843122ad26a6098813d038100a601489bd2299269e149907091af41c4149917290e70a4414f90012116393c167907e8f933a2c1498e448eb741ac149915685c70b2447581b7012e4dc414442d1808a4952167c2e305a20b3a307cfff052640ba2e3cd9728f5111e307970a85bb1dec34f82bd9b2e2952147c58f0b26237caba428383ee013c0e088990fad05163bc873080fb0a3414785c701260b7414f807d24e6388203ec28d05060a3c2e38093088e0af403e82dd053e17447dd8145283e10944e08fbc828b49cc0a242dd851a171c049828f2a2e0a34141828f0b8e024c22385d1057a01f416e8fd5283e10944e08fe085bb49cca9a407d85060af4a0f828d0b8e1744147807d053e3eec22c87871f7d01f61468283057a507cb0588ff0b8e024c939825f2c8e0b742e8828f05623db47ea8e31006601547f083ff0f921e6416f807c857b0a3422385c70ba2024c1478283002e0aec15e88d70eb63f1c7dd89bf1c4210947de94e308b23efa3adc8d7051a0a0c1ea85c705761d6c15e84470ba2024c1478017053e3f5443989bf1c6210947f0888d0a4612fc34d85a10cb2338c4cdc3912dbd21ce147828d0b8e174446b8283057a0aec00b95350076017c0a3887291af0a3c1d7828d0506171c15e88d71b66111c34d86071f8e17447dd88ff0c6e02ac22c8fbf0cb64ac48eb875525b5235e6d9828d0506171c14785d1075e3eec7e38093261a1dec47f866508c6316c939891504c91bbe10b88d111320702223c5c701260a34939844688d3007446b44479356171c049828f05060a344cd941f134e19e435093f90d4626a447f96470ef6515431884470dde388423480cd1481269e147828d2c16537c12f825b139a0a7c710842f08523eec7de85ed134d27361478e31085e10a494689a71fc126ae1478fc1053e3fca4cdc5c7051e0a0c15e899b0d421a8cb1b877b13520b742238e211f82033452689ed040a093c516835f1f51111e14f8e311fe6033422349a98d420a3c4d486a11c623fcc21789aa93370a3c4cd8db3139a26a614f8e211f8210bc4d4499b851e266c6d949cd8c0e38c47f9842f08523f549468fe1008e481c31e852b1119266e4e6829f13363f124e6ce311fe610cc7fe49cb836206a40ca49c98ea21d1c37d49c7a336271c71184331fa5271e216842f1c5d26960c5818303811bbe32d844f0dde153432d92b10dde281c1cc45c7851e26942e349c58ec648e42c449c3849e4b8a3adc0930eb650624d7c4eb135d26661918ec48ddf024c32d92b10c5a) (q (ReplayFast.packedGroup 6 0x2c9c546877120dd32ce5a685691519167e2cf945a8dbf15fc54646138dbe184a2aac5550aae13fc9614cb18cf23b1a45ed09f2146115c85448b5917a00ac07888b499533e1c18a9090994f0f440e04ca39116395a650c52f2b752a06548835f150132769ac8c9d086610bc8954c9d9ce210b473d4987845e261a49bd26d03da16e449b4c8d812a151c2244c89a062116481e4447801e111a1f3c3eb07cd31b632c85a098c32f9c5994c39886a2cca5dcd09d1f060a8485641df8dda1df40ef8d1707e21f0c32c8ce28747003c59983a316492e8e1ab8b1a96df2f9c5ac49a1920e26840e04b23a2ae3a2c218917294db23cc2c94a5596460d7c5af49e3886239924e8d0b91caa10c485749bfa17239541179006888f111c864496d801e25b48df8447084a390a372c6030dc926be2128e5a850b594414249998c6e07d24bfc32b1dd123fe93286288eb7386c2178f868bef386c7c484251f0d15ae85d90b308b242ba23cc6a30ce649644ab4447801e417220fc00f0ad50e3601b8eb685bf25ec1a742cf864226620e1c30b06463c0a092c519069d01f60a08b6e801f0494a6f8125038601f414694bb001e19e41ea8e9b0bee1be416f841f08f24cba007c75b0292050c09b814b024a0a34a5d867907aa0e340e1807d11fe0b3c3039641177217b40dd8447001e1a6c2d0840b12432484649400fa7f21a8c3bd83cf0792060400742cf824a23fc0e196550eb6050c0a5828d29760e3403e923b283e5924b238387059d1d6e146807d03860494a5d8679003e3a6c2fb841f1016181c4df953d258e02aa20fc0c1107625421c6c28d024a07bc0e142bd818a587c14ec4bf2899049614e836f038618e415e83d5024a01f414692a318c212f48ea864b081611e43e1825b17460afc4c842df87aa30e416242cfa632324a14ec2bd051a29540e1829d049e0b2405e81b7058a01f45d1801f0bee0da417182df0bda011c167920685bf0a3415e8a5503860a7412782c90182507c95c812504b2095416f42e3870e0b8617e85cb19c50b7e14684bd23aa2744b05429d824a0b841468bb705be295415e801f03860a74037825100760b24a0f82c52c16327405884bd23aa107c17186472c2d0a7603e828d14aa0af474d85f712a21cdca198125176e0b7c12d83630386181c1ea960b193a18f467185ed070e324c4f1853b111a148c14e8a6d079a26ba16fc28d038637c403e824b191d0af609293a084ff4b64b078c8c824b0e340e1812504a20a34b51923a824b0e340e1863b0c6e18c464482df049e0da4a0f84b700fa48ec205941f101655a41468a55003e1a8c3a4877b079209fc1c385d5024a4f4463694b90eb50496a0f828d14aa007c299935b024a135c47582bd008e31b216fc1c3071a0a3403e863b14aa3a6c2fb8c890c62096c4a88205265e4c6403e840b051a295474d85f707aa070cb36818903264b1c83194fb05be1a6c65085a085bf5134a5c961713a20b7c4bf4ca18a5a0a643724c6da97227425fec6c114e90e360e1838d24120a3403e81c3026a59b40c68189007637c4660899289d719742ea438d9912070c1c69319051a01f45fe84eb009e33040fb8b6f8286096a275c48b073e02ac0c4818d03022dbc653438d838633bc31b8bfd18da32840e1863b0c6218dc1468a550d461dec636874f00fa024ca4e809f071a17dc1c38ca3079e329c4a8835509d61204ac1951089d701f40c9828d0bee2ff467781c3073e2f9428f931909420b7c2754ca7929e2304652cc8d04b5328e0e883ce994312843254c9f8466089c7b44c9b812a122264cc5ef2791325e04889a8815b04c40564c939aaa41d42128df2991f458c951825a991b181c3eb4c89838618dc63648f1808623c2636d2a300f911e6205809308f21f0a630c3d5265a1a0c61cc40b0f8530567a184251c292ea6389871711c9282e1e885a11093173c42449d185820a747ec494d8cba1b6a39cc7130739197e3a8865e8387070c03e828d175226ac01d95031322023c054465f8cba14621a2c0ef12c50a4e38c951e850f1ce4a9095231fbd09363bd869e815b221405641c397521a840e1877b2aae1a7a0e1cba900fa0a34143824d0efa1a7c0e192a2849b0a1c5d489ab0d42093403e828d14aa1a7c3a394bb19de197c13183cf079201340af8345129a0a4c1a3958f08ee06240e04345851a0d1232fc24d17520a3467782870d4226ac03e83cf079201340af89d10cbe0a4a4e8c28d050e0d1603e824d0689197e25b847711810d16a2185bb25450a1e5d486a1049a27443be869f050e55cc1a2865f182a57721a2c24d051a214a143cba90efa1a7c3398753003e0064350824d051a097c1a28a0b003633bc143865e93a32ea44d5824d00fa0a34a5d825f04ca30e41e783c902be0da44e84c39849a0a345d48a552976097c1328cef0d3e1d1c03e865f131a4a3a1a2c25f04ca0d1410c4c15851a02ba609c0110151303e35892c297fb0b7cab14bf58efa23ba5f2c90708392f6601180c697730044a81893a975724ec1084ba9849a4e82536ca550efe16821b5c50119c90d160fb804f068a0dac52a85a0879b1cac1e649d19182273ea5981a92af6170c3eb424d849a273c536867908d220ea4e7c24d14da23fc4e7923b139e4cb4126828d2b1e274494e8292974b14642d04b9980c6085a234c01b08d1) (ReplayFast.packedGroup 6 0x259e4b390009cf7400473d909ea0330cac7014dd78cf2375a809d4b1083909ee13d80a6a01b4444231911ea00709e42ea5001adaa27b27ffc2d7162909ee04a827b0cb908c6118823d1c513ff6149858e9f8f3f1c0c78d709fe319e44754fdf86c20d8c59b4fc7898a3e8a7d4d5fb2d113e9e1b18b56967b487459e89f683c7078c0e94fa3936e44b4ae191249f4318845d94b3188ae436a38dc6590e351c0659c870116610d46ac783509ecf02e49eb4b1d9ece43d257dc35716392bde57f8af115f6279c57a929b15ed3d5624484b69e83156468a4dcf8c0a2f92328d1d91eaa3d02306c48701864db211bcf8d1cba08dc852421f8ca233ac10f953686a3321420b8dcf0c1a0d42165c68305953e7e4f684a91665304e20e801b18253e6636b841c859703141654c13982610727cbd3bf0ba93dfeac892b69eeb17742f1914a9ee700cc01b8e029ee3003cb1c41d980ae07627b6c327222d3da67dc832b062a3c6c8f390f69ecf0c547d84f6392764db26ced36d003a36727b0c00f075e4b727aec30b1f0126e64dc8fa89eab0c847c24f439ada0c025dcc00f17713d068ec909c8a9b28e4225854d08fa070279fcb57096627ea799cad9074a30b23d5c7ab06563dc2784d45916ad2c9659c83a716492b5e1d983b115ad25964b28fc095932b241dc83a518611a7634e92852b392fee5fd93369e0b12442558a509db70cfc1c481c092235b7c4884ec79ba612122abc1690aad3ad665e83171a853a960c481810381197e3ac865e9d430c04ad088a29d3b0ca47784e8d86523ada73dc6931f0535b60778d6c92071a3c40594ba91d323a427d8902971f2bd45c8861f171d39de2ef93c703a539ce76183171f3d38f677b83172131329e71e8eec81e703cc0778ca705f939b67218dba9cbf28e42264e519dce0c5c8464e4f9f0a1a4c8574e4d8ef21bea51cc653147139269438f5e907b567441e46578ca6195c1484e478a7e1382721c32306423ada71ec32b1f1138d611f82311fe138ce18883271f4126064c08ef0930b26147c9497f92fe3e12717c6190795366e6cd8fb09c230cac7784ddf9bbe28224c2c32b1ded0cd64c283349bcb379404f4df78aea2b5a5d2c3d3174920f641e85a09bd75bbca264de99bd20c8c77b45438a8613926f4c22d06463b3a6f3c5c30b7619026f2d44d0f0d327e0af8c9e9bbf2e742598b9e9bbb3ba427e90ae81b7171406d4add874e2c9a279d09f1dce13cc8534ac995920e9c56e48b99172121a6ecd113223a108c8884dd7a87e22c26e8c5191185373699286110cdd372641888c287e31df41f8496b801e25aa1dac3b52759371e08f9436913b074444e4dc5801e416a6e1c3af2b292e2e1d78b8a85c70aac171434583720d124e7c2bb139d23aea3e88ea91cf003cb0948d58b76239a394c72911a90a560078294915b007c4564dc1801e4be2449c01f11250a9600782a48547003c15142ed801e0bb26d2c0491b4933a635b8ce88fa30aa43e84a678552299a6dfc2a927fd1c5633d8714928f02f44a347b1801e1ec2340c11d0d01059638881649b7b0e1c2de82a70b7656f414446ad83ee1ab20bbc1c502ed33661da8cd8819708bc06548bb83c222ea6ddcee706563e0a24bc00f092d36361728434936f26dc22f9136936f44f4228914482c7058c4db4d719b1a35c26dcd593110a1d3c35144eb803e13aa66ed6b11b71107e7c3832b1dd50d761ae841f19ba2bd22cbc4af0b2d0b3e16794769b7327c416b8b0c92cf0b944b34db78076029c464c013119136561d98d949b670c9c1888fa29b63118c86f4dafa1be3a9c1198fee9b4f0d3c9558898824b04940ee834a9b4b16cc9664d899b1242926d1ce7704663ec26c6cd8d08ba11848964d9f9f621a4c8924d9b846a450a6cac3b115d1230e95588c2988b0d5c6224d91a632485c1324d8da28a449423191409b1342b422f909e9a6f34dc574857915b13616ac48b489b07116489c4d81a23e445c22f9110936f005c4db839a9ae34524894845f228135b607981c09ad332248234d658aee50d459949a3934607ca6adca8507722ce26acc77d0df53546542921b1665353e88e909d048239ba6a6d53b2ac93516aae9007045a42e26a0d019213a08a488e4d3ba28640848524b1996320d7c5954d378af615fc6384d2f85f6372c17e4549851e15244324d29800e23cc2c54d219806346e3608c009a33198c62d49b784f226dc1cc45498a92163a45ac7611169344e2e586591a231b942d044eb914213aa685c0171a0f0e1496f4d058df20dc264fc09b0515088664f8e61201a08847c848e991d2462a680d5490b1d33f61198ff899f73a9c8c28431236533e61b18b9099eb233c2d045c78c76171a678c42922410f661ec85a080331df400c4cef8c4e4f143c74ceb843e3e0c70f82271ec11cd63bd87348f2f468446b83250051087e3cb821f046608c471a4ce987160bf266ecb751b062d9266dc93b0429335e22a8e8e993f327c71f821d1c59334e1c588a28a8315042c44cd18772216a5c5c3b307622aaa365c6cb17150f7e3b883de929b1d444a64ccf929e4b9497546978d2e0f3a666c4291f91332ea3984e305251ab602786ac998f23b45f24cc38efa4c5a2bbcb39166615dc5424cbf82d21542545c55d0aea2a2a36fc5730dbd155638c855499730bfc9474cb596ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13160908345071f007c84c412186ba1a641a2853d07a6048497580eb0d36228c00f838f0c6e225428c82790ea2131432e46038eee044a29ec121071e180c647853d184214cc28584c5188a05641eb89ae8c07048430185330a16131459d4603824214f62968445995a4702147c36314e509ee1b18a4c82430e3c647853d003e0d7434d8699068a0e3c31b863125b2529444d825b03ce09ec090801f0a660a6425b858f014e111414741218242229a13dc35d0d361a64a52838f0c6e18c41a2853d12a2096c0f3801f04f617522c6c32306163bf213dc27b14723d5213dc75104f514f61ae8345071e18dc318801f0d361a6496c8603113652943aa85d50d361a64358801f184214b429e86db0e223dd42c647558d361a6400f889b184214b4291851f0b4228e446f858d8b1a23a456481588c071d548018e24871f0d142358603071e25841e092cd25d62c8498286bf1ace0c546794961871e180c1e583d10d7d1f2623b85368d7f04f40988bf2871f06b44a8880b0c060e7c1a2838f07821afc1ae821f08d61f2497588952c1e0c046fc92e08f9311ac2458b2105fa324c53746bf8d7e30821c7c35d043e254440594a50c060e7c2358345051a1a6434d848b0c2a0f2c4b089992bce1f24296838f1a21266610f88952bfa1b244cc8fa717ce0d8cb6d47c98796529459095e709d21f2473d899b0f011f2659094a525b213a42968e7b0f92266e6748c9292c3180c1ae83cb12a2202c96c846b0c0a1afca4984170a6600742378b6b0aaa509235fc52d190a147c7368b211b6a3372301c3450c064c145e2460386ba59541a2869912a2202c35f89610c061d8c0d695e092c3595432185ef05b6578235fc95110161afc642889512c2180c2f7821f2bfa404c6dc8e6d216e0d8c7ff46bf9642355c4cd81ad1642087c35f8db9939a0c9ca7a499b86ba2c846ab94a50d321a6c4a8880b08d659541a2852d0dca16840d6821f055e15dca73899b1399355e30286430bde087c610852d0a3e36d407a4c21a962524a5f9c88526fd266660e81cb13312f16b53937e9333307493d94c91ffd0d160558345020e04340878c991fe2096c23594bb133232142994999a3ce2c844664345815607441ae86990d362544963960f068a266459089031ca1226e44d8730932b241c0e08537017e00aa4b4c35706c63082478c00f2a311aee34a8a9686bb394c318835d003e3f1c80f88f1055a311435d899503a20284087817b115214cc20a8969178a5aa4351874f0a6e0f5c3074bc59cb2355c48349958d76394c7e3901f11e20d7462282a92476191c15689952d521a8cb128db928520f5c8658bf3205643e4159832f06c62f126dcc2ad23c24dfa4cac6bb1ca63f1c4788c450c623964a7d813d1b724dfa35dce531f8e407c478835d188a0aa49fc897b055a011431885ef003e4b644a89099132a4244b5483d70c1e528c35d50cb819a12bcadb8d2117e60acc71b46bb89d659ec7d4851f1a5e1aea848c01f2132254402294a32cf625a492b4b6186be2d827e3c35d1ca6407c15682a91b0242443bd8fc7003e4b6484c8995159d407e1ae8f69808a17bc8ff406d912e01b2729c1ad06b93616567901f047a089471b435d84b623c45908fc706b92cde28c889486bb096c1ae801f213232b44bd889508d60bfc1678f6908be41d2478c97b11290d7612d80ab004a07441ae813111e2010c0548ff1011e2214a5d894f1642351a1aec0ab258e04744a8825b10165954a21835c8d7f2cdc59c86bf165d15de6ad857712ce55621aec25b12a2240c405821f12f622541ae8e531cb2181420e852d0a3e18a46c250b793fa42ce36089faa14736542578a58a133028c050866b912e4b1a04bc0970cd53e5e25084a5141d38963aa8f96999b38946668e229c4b10842178e249a072214a0c4cef8526027c9c44379882e10642e18d0282df4cec6774021804205bc1bc5091a4761a8c03d8d88a117125c3515089919e48aa2a5c5210a9526be8df8de1217e26bc86549999332096a704c4211c11420e3be907dab021a7a82dc48b04c6353482d4f998daa3e62839cd970ec541be27492c31b6941ae1d79508a0d31c8c3929148874f27f41d389ea8e370e4438d5067ad1a1622832c659285d416631d86ed0c6a18bc3be801f20ca1a643e1861911be4162832cb43214a2cf49948ceaa0b342b484f84630b1e42a2812d0bb0e4242da80fd007045639527baca39249d286e0948a1a9cfb14ac14c94249937023c64d4e53a13e416472944c393da2ccc4b384c31cf533be84f900521563e0c22085fb19dd39d6b968e75229644b48128e7d20d23dd482f4e759cea407c895901b20ca176482f501f9eea116489d901f20ce417e15980ca9ceb39c422c8e74a0bb216c4fb505ba67630e260ec9f72d8627f250dc0c31839263e50d898f1e1931b668b8c6d19c5416621790a4a0ab1a8c5a184972ada4292828c7511185008689580211ce140fe18b90f0a07b129425089f6a0671c3c1e35021a8a24c2caf94efb8b7a47fa6c1c31106523bea2a9c5930aa52cee59d90211697118c6c14b3ba25a452422b913c96372be45a58b4513e2491c59d44c989922d12585d52d146d07f66a6868712ce2c2c58d909f1ca6401485581fd1eea00cc02a8627a57e189a543ca87271629fa810d12908b6448a800c885014d) (ReplayFast.packedGroup 6 0x38ce1958e1a9c5f5c941e5422f845e3b3a50dd1eb0586286a712d0a315ad30766a48c1c996f32dcb608b5c9b9b439427a8ef49b73081c4584d99802a34d668785c51a692b2627d8ac89b0b456c8b7842322a529e61a0838b0b4126be4d784a7095229e26c0c90d090d35961958f1c9aaf0f4417d4d5184e630c26a6cb6b159d351e57b94b49a230cac46b4d0d884639a2440c8812be12bde9968af699e7587c06080c5083133ae449937b186132ce7988f510862383264ed5f521d12df6757822720912bde57b958f0b722df263bc56918ed323e12a8c8a83f307e417e4c83844e08747144c7fa16a0c9c7c6406d80da00aa626cdd3091130d6731833d186930eeb638a90986b3e9419a4bfd97fa29ca619c4fd218130c63c5881495df2bbc791831721f1308612082351c5930768e984ab094e2922457caf72649169e45785a69837489c28847938f262c5259cc6c51671304e12082351c452fce86184ed21892e265c482e505ce292a5e5d32d1ba60b0a5e2cc4905d6290a5dccf87218e08ec72b4ba38142028c0154b8993da0bac59a4b4b867a53aa337c61100d63734337954c963f56a46a84997932e097a58cc3a117952a0e1d08a829617147c2714af7a65a563c449960310292bd6123926e95df0c441948f0295bb055c567869d11d12b2627b8f1c958f3a7485a4a87ab523182540cea91f1a438411d8e5c94ab1e2c39b48659f2243a411d8e6087270cfc1a0839310ca070250dd3250422084c0318488935f29d42558c7e921b02fc48649ab80c6121a4ccc3a1158d061e22292cd030d1c1e3a5870692db2a2c65942b7856e0dc20b2c16505f5061e71995c682ff061c0bf81c092cb50a48f386b728a10e4e0e083931e85258600e8d3492073a1c8a9843122dd21de1d983a118611f461d08c328eab0ecc1d08c348e232b745ac469da61604ac1cb83950d6a34322e6d3531e4d15de0b0855089e736cc2e644c38ea21d643ae83d881e703cc17f444592ca0c9c1948ec487470d84b75438f91524b1a1bac185132505be0c5818311ed04860b79083024107f68c68f5709e23cda0efc2d714fd05be090863b035a05bc0ef832110ed077e09086ed003e0dd434c83f10a62077c3be933111fa07f40e880a3014242640838897005612dc06187b483fb07f48e5437586ea048431d816f0efa4cc43518b4319422cf44ee8ba286eb048431d81ad043d077e090863b0dda14bc317801f03de0e3c24586991826087c1f881df24760e8c4b689e715fe2bbc1ba946a87470e8c57a438f824218ec0f7852f0efa4cc410f86a3168648c457b8b3d10a6192a0fec6350c5e007c1f88e2e82df05bc131816f02421df40fe416f82de0114090863b259105be090877d04b605bc0fed30d02421df4998869f03fa19dc650802082df04840b7825b0a5e0a3400f838f03a2028c05090992cd2041c0bd818d19d60abc7f884c31b72373c0ff8d9929aa2d2a1c7c1210a621114090825b0a6214bc9988951294a0e3c405905919ba259c6da923709933084649438f92a2048412d86350c5e14bc3be801f1136202c10f8577184236e20b7c12102de1df4473905b0d4105be090863b099202ac0e8816f021a04c44c9416f81560744090863b099214c429792d912a2373c0b781931206087cacc927b165d05be31d84c90a6218bc31a877d003e4b5444d858911be1f0c34c8bb920a9048609082630d3a05ba16ed5eb25bd05be0b782dd024235340c6818f021e098c3e895e685bb0b741c7816e89930f54a5d8d4685bb04840b7896105ba1dec0c7818d1d590b760b781d12c1e04843aa8121133205bc4b0877b02420b740c9871085bb04840b789610ef6098472094a503a24b644a8907705ba4b5492885590b0e132445984f292c30484131896102421a724b0c12102de2584087810d020e320c13194f71c8241ac585499b86c60d5c60d496182de0744b07896102421d524b0c16f03a22584a5292d912a241dc090802117ca16e44b0812103ea0984481933a92c304844b0899984c64a7a4b0ce4104c257f2453cb89148631347b38c3a88ab117c22a914e909f041c086817f0f1626a23e8c77b1d5906f60d881bd198d1d561318b208c4f01542fd86268be74494278913e86bb356c6b2416f824217cc09082630d3a04840b7877b06ba1c46350869f09b62cea0b7d2d901560484131835d02de1f4415695eb10620e6c44a87111b0a29545408acf1632054c4278b1e8e232b3c36dd00d223505be090826302de1a76418869c82df0484720895104c60d740b786a11016259cb6d80210812122c60e96d10db611fc41f884510321e7c54393852a3a2c5a0b7c1211c8202ac146868702dd1b6e2378b3a86bb04841ae85f3a6fe023c04889ab1351131604789a886bb04841ae82631062225459086a101560ab42cf88312bd625444058263051a5934a5894a525b21a1c26284db079a5acc6da8e7b096e11bc01044c59a0239d41e695dd00410d760908263098a0d7404a80a7008a1a8426d824d003e163c2f98b21096e225428cc4430a310d760908263098a4b641ae8def0d3b225459044c58242098c6a684c5012a1a7424584b708de00846a8469d993a1a743bd8d5b1b01131696c8fa306bb12dc1a2c6772bd61a7c3bd8d00824304841a2835d098a043c299801f014222a429eca1b096d)) (q (ReplayFast.packedGroup 6 0x1a5454b87910d920d8c375455b8ab62aa434383631d8d156e4ea81cd1f3a212c3fd883f106a156c54b868706ae3b1a2adc77309de27541758b8b2c2113be24c8a610a621c3c3868a9f15322a8c2ad84ef13e515be1ea85c706aa0a4442d870f1b8512665528871154e19e454a8677153a275424c856f15522a6c24b86690eb21dbca339399108620fc03c887d0fb6206453e92b5271607dc21592af0d7521c624c856f15522a6c24b86691db221c442389d52a622a9224cca9b09322a7433b84a3154d126624c89d48adf2a94484855913ea15bc2988a9e93eb1d4cb14490993aa2a6c24b874b0cd21d644848aa729521854310957914f924263bb89d50cee2a7433c8a95039a2a6c48489f38a5e2a8241bcaa5095227523b6c76d0ee654a23b6cb550eda2d5a137c64f04dd0b6616c8bc7106d27c68c4917d08b646124f7c4632349279e22f8459232510e68fb80d2822b045484189fa822b10e44f881150a5a27ca21cc36313ee1a84245883120ba4ebcab894c7073e0e841d8883f13fa279c4f589d310321dec3b192a924a219dc4f489f5277227ba08ac11513f61a8424589f71b2e27f43bd869f261a19dc4f493af13de20fc40c93cf086e10e44fa950b2b4a274a6cbd0b3022b1df434f930d13d2365c4fe89f70ed227b433b811513dd365e3be869f0d42122caf58d97028a0d541cf905ca0931814a6246f58dea1a6c32250338496095c090502b8062533a4d5d4b513560862810c015003a021a063c05b018d184e28f86129437003cb728a7c8a5347ac50d854b0a513c26a2e90c895c72b8c12082291c6d278e4f190c89bc3378423190be9acb35947dd4609812650020f8c60903e13bde5f38aa49a2334448d0495b8a22147c4ad4c838e4643aa38dc6b30e36168232fcf091dd5146628c865e94db29b42c54c39848e4a7a596cff520cd187e30f8b2d18712d9e6418b6691db23b420e4e0f9a2a311a4ccc3b11331356ea8d8fcc8d4b1a945484d3b83fa09047074bb998262ee2699c24705522052116cd3b2a1e4384116900a98c3356c6304cf18e1e0512117cef7045e37fa596c61f1659277666689dd064233c418a842121e527764ee8b1c994b0f04699457d994a0992056c043015915be2be85710ade2aaa77dc2fb05fa005477d501fa0ea549422f87dea027179c93f4bb1a23213c4888457d976215f4552500d83ee013cb0792d90fad400e3979033000d3ff664293310a653f665f38b9c8ecf15c43b344c3898614a27e3ccf317953e96131888d00513e861948f389e7b109479e4f099dee10c46ff4ee3875e0ec454d4c2386ae0d8c6114cf199e239c249fc93f11292e3e7718b8f2b0a3e8263ec5cb1b8d31de2f8948c901351cc4044c218a1a05324a7c8c7129e06540d98f42929f06044a782fc966b308463b461f886a187a311c61d2449187e30f8fa518f9187e311861f18ad2cb621a8f08950b1d5c3984701965a2cd43808a849f4b188462c4f91a1360c5c77c4a318d9a28c2747d23906825a3271fc2a90589335e22e90c89947335c74c488b9946222c711821d1c71304e60994ee96fb2df412082291c7d0dee74c837b1d1d3dc623184591e8d11062208f870bbe431a7a8c00f2ab53abe055818b132538d624b936b23c538ce102941e9b4738cc6ff4d57892e478c1ea85a092c7355c4b143758156010c1ba4b99a65e2e641624bd986022f64a794d9b811e031a67ecf510a2133de7fe83ca846f08dc118c2311b4532066408e351b3532068708f8d04724292168c2d114ad31de67e8eae93cb277c2b989e495db1ab410c41638046058c14541918bba064236fc6df1ee22a4a571ce89044e40b2528cc7715c62ba42b38ae0928b0e5467b8944891f123c52e849318c5123e24784a914a12b9e5738aed0aea32027b8c57516b1042e08580029edb041c0014f6789e243927abc235048237ea4e0c2bb13813aa67028f2904763af2287c9b9259a472a13fc50f04fd064601981909afb08a46be4ccd999a3f626a2d44b137131de2ba8c76970b1e1c810485d8e8e21724e7c3af170926263b58f708b9306c44e740198b92006246ac01f11a9195632a8ea883c307844c446ef83ba1bba4d9c1dd136525363ac894c9347523c4d14d138caa344a13fd4a504fd0a0e0ee82828f6b010c3da41918bf606426a0c7eb26e91eb61f587ac99a735146a0485d8ea6334a2aac16b0aa91a965a8856116ad126e42e86a509353d568868bb49deb26e48f391ca9dab3bd418b9096972f36d40fe822d1da9127e836952f141e127c5cb4b0b8a062c2a352c4b30d493d460ca815b02c2139a763caa5154e01dc4ea42cb9d8e0b2a781c497058a478a767ca0f05d62eb2756d6b9013d3aa615f957a9d3b0da4b074e7b86d20bfa508c58509c9129e73d84a70952284273dca0f09562eb26cfc5c50dba56422f9c5f31b3d39e6a1f820f0eb2230a73ac5090329000e0fb804f0005213e1ea884e98fb10d463e49b993720c8418e83231d7926e64dc832706523aea261c749098515b673a831d06423f02115c22b0ad9141e2ba85069ceb3db47d84e53897647541674e419ca63902734ce7109e239e22c6c58d21dd24fe3ac893e9cc34274188908c9ca70c741918ee89c8342741948ee69adb35b417d4c778afe31da0dec1a9037921a621591968cff21a4241867f0839) (q (ReplayFast.packedGroup 6 0x50c098814103a20efc00188f72662048403282bf04fe1d4cad091e7073109fe1df815f12c634e413f42bf8e8e1bcc1cd8d2d05522f7463f427f877e0f444b185a12e42419418c41bd837a12fc25b83f307a2057c0de84b704fe264405f9273037a12dc25f867702be07441df889f032909fe29881bd097e1df413f8121264e23ba13fd2c7023a06f425f81d12c1e09fc8069633042d09fe3be9306837b14c429781d1037a09fc15f82cb05f23fd42c48cef07e333cca2642f98a620b2c0e881bd04fe0be41f885890e3214bc15f93891bca064ca2843f182be0f0c2c293dd2c7a0a4217cc2cb0a6214bc0af83d103a20be42c487790e1e331a17cc27f0a5e057c0e883d117ca171444693310a6206f415f87192d0e03ca165c1d10a5e14c40de827f057e057c1e8819527460094a39839f07860b2c1c382f9111a2f9499893d485f302bc0e880250a6214bc00f944d05f2493c47185c30cae194cb0789ab1da90be6057801f0cfe1204b7f890d092e3074022864b09f23f62165d47305960be46e9829085f34a3caff8753249e1202165d47307a2007c4468be5059616e42e181f528864a3c48d88e4857f057c1e884e31fea0afc01284e125861c6414993690b8a2f946f242bf89c60f442a085890a7e0e74242829117ca241c2e1957b0cfd0a462408655090509fe0de85310a5e0afc271829104fe2cb2148c4e3004a02bc27084190e320a4c6f2936884ff09fc0de82bf05f206dc297853109c63fd4a5c815f07a207442a0839d012e174c14892c72806031c6618e8914e2271217cc52f0a62138c0af83d103a2007c4d088b314b65a3414985c50b7a37940c9895e857f52e40de827f0a62057c1e881d1057e264446089a105f206545c2950d271234b42c489c527ba299c27742f987a2057c4d094b903260f0c9d183f0857f52e40de827f0a6214bc1e881d1036e0afc1e182f9274602bc4c9841900760fc669688e9114d0be60de8193057f06dc298815f07a207440ca8b851d5e38ec9c4803b0b12254438793dd057e0a420dec5310a5e057c0e883bf032a2cb427181bd170a4e246788588837b007c0e883bf0142028c44b88c70a5e14c40af8195165a138c1e8890d05e60be41f881bd0b121c64985829114ce3bd20dec15f0ef21614387963d03790fc63a5875308fa1cc46c7427f8a6214bc0af81d1003e1bcc376827f077e21ec0508195165a028c2c484e3112e4c2c9c49239118e09e423e925884ff057c0e883d10a5e373c37686f9003e09fca2694b91d12125c3e183f117521a3a13fc6f30a624c9c0e886ed0df209fc76a8df11dee3b6421d4ef7803e125c1f891e29db352e45a18c1c9dab048460e91e31d133bc46a7c323214929c68ea852f273e052c9f383232051271624b960b2ad61bb43be89c4913f07440af877d07a214c400f80a10146271444b889f0f8a4b1a0dec1bd090107663498e1f03b23eb21c9c6b3072518660b392b2824b1964a7d861911be1c6c09247498e920d044b142e785ce29c243fd3f110fd08f66a7823f047a3a22763c77106ce0b94a0a4e8d948612a46234e3b815e05bc05549ab911a51344d54de7a42e286a6f0c63104c9370e09e813120010d6e1ad91c2924713f44914d978496249a63cc42d18f12fce28192c4978f191497781208853003c066842896cf09445b0c05f10752bee0c680ad827a02b20dfc5df037e4a2a555c6d91c9910a62149232955322348fe8d46954f2d847a84aa584aa4b22551c5ef04aa4caa3e4c1890f923a92542c77b0d1d25fe4bf83271d191c2e17592bb0f190796385939082ff001c0bf81e515092a761e295ed274521ee43d8c1d078a001c0c78a9d154a09545518444954b0f14003818f153a005c05180a1112e4b1c12b89b8954721ec25f489b802e1de4319863911352a860839462953f1d24b8a4a9d878a310c43d8a9d153e0abc1bb85ef124e0b1254fd24d263221ec6f384bf249e255a54ec3c5000e063c43d82a9153712fc54ccc1d08892a5e1b08afa952b028c903487b90f60f1425b8a7da7f24b7a43dd24b0b0e4c9c43d85ef14361652209c41300ae016471c487b878a4b7c53e924b0b0e4c9c660818b0306028433b83c5002e1c3c3858545152a0704244887b1b9d2a5606294e894fb0f14530c18f000d286e12a903293eb005c44d49f3803e27561c295ea9303165415741e38bca078a4b0c025060124262f692ee91cb478c19a4325914a05641929244914b3d2c7b88f3508b63cba438cf911bc23b52437c03b0f89210e39788350e161c24472483797e613dc7b3483593921cba35dc13106e90e4e1c980f28d2b16f42dc89611a1d154e00980a30aa61132311c03f04ae57e2028c3ef00a115be445855b085e10846668e3b1cb1156e5b3925a853f125c14f44ef930242921acc3591549126617586230f190d6641b84ef152e27540e6835915560cc442587fb0ab62a9c24c856f10de10d453e835f28f62aa22b7caab0ade2294554456f94361264a3d44ef93aa0d6424c84ef15520db436c856f14360b5ca098a948adf2e2c77b44ef93aa07341ac8aab11b20cc21acc3590ade29f44ea93af1b1a20fc1b3883509de2aa21acca970ade29f44ea83591b1915be2ad8aa70ade10d41aa85c706c62aa22b7c55b154e4ebc421887d0eee1dec4ea849905ae2a542b78aa92e26) (ReplayFast.packedGroup 6 0x1f4c43c952d23052ec69518dbd062e441a5c2c1431e71137e28f84de96634cb492c4b2d80ae17fc113948689bf13fc723802309bd290e59782e51485077e0ef8add93ae0b4c4e941df85ca077a35fc1c7195d10ce6599349196610cc35f4aad955a10bc79e4aad9c12383247fc8ff2b31101612a93e287d70fac2024aa1a42e3c7235dc6bb1d8a00bc7144a938aea0d62538c0290652235a449c607112527d631b89f493934964239967723ae2642278c4f113350d1652d89c9068a116453880431525296e1a2845914e2272452d8a9386563cda52dc34508b229c452d818f03fe370a543c0a72d4e02aa538d50d14b727241a2845908b6463c90c832b1eb127261a2845908b627248c792171ff127261a284592a1a3f4c4e481091e6d27beadf92c693930d1422c89c9065245521a2ca5b2302118c8d583450326459453883291e910d1652d918108c646ac4f791a714e23d241958fe9008a029c04884b7068a12fa538c18f0086376c6e14a5b94b648647a44a5b8656485c7f449efad6a4e8cb5a84610a1246aa4e4c2ad0c49186600b8618815b0e6405645dd8bba57424e2c45f13dd1d263ac87489383046c55040bf817e58aa4d5c063138121763ab885c93430fe44ab490f808602940c28399121d259e1cf8adc8a9b1d642a649659b3a4ada2a5c54b181d257e1cc8d0292b318147d449458956124c62048f191e2575248cc19f14ad23c64b38bdd128a5aa4953895911e2246452748f192b20d8c4788bdd2c4a23bc245921b13b525661b188f117ba0b5c3608be12c4a23bc245921b155925165ee8967127f35bcaab947a92370d5c51649198d824a9a483c6a128aa18c42ea48ef90f623963bd907c916b57ac91548b3818e22d2453c45f08ba11448d6489f87660ec4549488fa39a175410682fe8f6b1f6c15a4733ab9a46f462b46bf9c2610b470346bb806200d470646ad8ee21ddc62c468180760dbc043467fa83e1844a26467da95a14fc2e5809909ca37e407846578bde365a325c46f2a09174e23784b68a4f00e42ef800f046a37549e295d089f317741208d7324465742270c095003e00ecb35889713491316a0f84bc83f3259c01f87a7204207e223ec96703f33fc45c44165a46e07e49c48164872f0e5c2bf857315a10e5e6fb8c5a80cf07dc02794b100c6019c4d2434b84ba1ab448c42cb8a4e04d474e86e4858f0e6435d423da65e0b1c6f0821883cb40943928c82834b049c1a5410b88c62cc2084c1430282042c0c2817b02124f2494f801f0732458c49d84c51151042e05581098286042415681a5213a042c185908e8217039c0f482a9055a007c02181e5021603ac0738399008650a4180847d05ed0796075804303c9069607382a9055a010c11e80eb034a079606e80a112ca0e5c27c41a5847a0ab41cc804303ca03ac0738043034a50a41808acf01420bda0d2c0e703d20aa4156801f0086042e0d2817b0142259408593bf1ba1069607381e905520ab400f839900860b2c0d281af200108f608482ad04790796af68dc2825b19f40f24109873211f400f80e7025a13849bf839902f6061405088a9120e1a02073c1430732010c07380eb0b2a16e4084888f1352039c02180eb055a0aa46d285950b7a0bfc1cb811f07320694800410981ce010c07582ad055236942ca85bd05fe0e5c950930509e604b449f9331112a13840848a9f15ae0c7499d439780860284a288f6d20a1039e02192c909e60ab409682a901ce27242978531026204f41cb814519ca192c2708b890ba633cc014464b8c96395484e90b913a2090c543464b803e0e6444287b518562b3c0d89375120e22a2073c4f3055a04b415480e7021208f618e8e608213395484e90b904861ba45ad89fb0d161dd49c08f6b162a4cb45a040e782620e6409e888509e60ab409682a9003e010c07d84e114ee192c2e9823d021226a407388150e6e053c0bd802b041e310c590877127ee30ea084c78b254203b408480bb06c62ec2325c945018221fa2e9c2ad025a138415480430ba630c4162810718862b3a2e9c3990086192a096c5d302860e64021812d2542192c09045d38286174c32ac399008604b4131864b9eda370a2e9cde72609159ea58936c89f30bdc18044f3873204b2165c39b05961c4c8f344e189020ddc08781070282050c305800304c621ec362888089030e6435f447d811e325a20cc18f07db142c656949e87330e6490c81ff08fa131c6b184591aa50e661f683990832013c0fb83d500fa0dda1f6c47d0a1611f4240818f0eae1d3c0d984c70e620fb2240c18f008647ea23ed21903fe11f46ae84631ac511f623e818d0eae1d843a7875d12b111f6240847d2432002c279448187aa10643a787570e6657642b9888088fb486400584190eae1d3c1ea83990e6611f4aec88810ae635dc1888da888fb350c1888d4a8733486400582ad073110663b0874f0d3e013c0fb81411a3e050c09043f3809e0fcc1598d3f1a6234f434682d71b410fce1e983d5061a013c1f982f1192a35ec6bc85d90d1a032a1f9c3d107aa476c5e743999a2e06cc0c6869686eb4d8c9e09368863341a488d8721223d0be6286940285970e54a0282f50baa0afe1068b3684ff119c92c41bd8aba159c5ac404b837a0f440988375003e06f4083815f07a226a4086890d297212dc3c585310096)))) (q (q (ReplayFast.packedGroup 6 0x7e46f48e50847f002c073803f04364084043805b132213a40fc8b970a865662112c00b132507e6073814b01ce483c63b800b01ce086c90781f9047e08948a5912b007e021c02d8459227613842319146847f483c10d80e7021207e48118ed724fa0ab418d902c8453408423e41f98452086c07381f92c2908a610d80e72c2a08a411f96d7029640742119217203508be0a580e781ce08bc731821b052e090411392a1206d0a5e1178e6304360a5c11492a11c710a5e731821b25423a5a073c22f1cc6086c14b829f15c60ca419780e71c250cbe1178e63043608a40738dfc853f398c10d9328852f002c1178e63043609041138045265240b482681f300a616ec2de8311202a117c8228a5b08c649649278b7d08e64c2c7a18df9060108be731821b052e039c11742978436398c9948329137d039e07394f68523091c34a81f2850727148d4845723690836a26809f0521058e15782952ad9016633b944d0c1901060208f2900b24c6478e4041841a3c8c14b8f2702c63af40208e05006218547548f2b00b23c741418dd50f72001498d85bb08b63c846849259281e3c7a141c1631d7a016478e82831e550836795820d052f0164a868f1c85070a3414b85d11dbd01060058f2b00b23c74141948d008254cc793845b1e4216ec4e4428380b23c740208f2b1e4654cc106c4611e4d058e55080599e56016422f8f2280b305bc70280590f4e3af477481631e5201640b78e051e561a342938f1f0c22192c141416382de38145b380599da23cac77481631e5217ec02c8f1f041a3af43d884590f721eec79087cf240a21646be8c791dbe52bc791420d9dd23cac0b18f290d1a3b4411485e314ce3b7c1068df510ae09fe3e792051af908367958ed11dd2058c79484591e42016478f842d041a11bc791420d9dd205bc7028ed102c63ca402c8f1f2dae094c785950506a254e49cf852f0c2614b42788f2480b33cac34682290846016435785dd0566215c76f800510ea1164233820c82c705bc702814b02c508363c38f2082c73ba4768816f1c0a3c2c112820d1d7a1ec43dc920504fe058c78f8203065a0cbc77e8391053e16f426d902105fd0e460058f2b1dd23af43d887b91e3e01642ff8f0b044a117c7919205290e3b7c101832f1dfa170ca7383910f021a6c25f429f9d7a3ba478582250f621ee49028203065e3bf402c85ff290e3b7c0058f2b11e2108479184bf096e19dc34d84590d664b6c790416382de38147688ee91e1608941068ebd0f621ee4902827f1e565a2cb6b8605190a0a7c1598edf09b6058c04f8282853f3ba40b78e052dae3c2c14f84db8c6e18e41ad429f8c0a3c2c774816f1c0a5b5c0078163053e2a9a0b1c16f1c0a3cac15796a72cc6058c32d828388b23c820b1c0170baa0a2c389816284ff3b44158941f07fe48a478f420d82de34ac702416f87f2005c037874f1d7a05bc2128431085e3c7c7948f230c0a2a8c2f7820d0242190431e8ee91136131444086c50a62182a106c00b0bde2a8c302824b0cae11c4446969925de47ac992869b0a464cbc09287c282df1d3c75e8f2b0bc63ba43ae8f290d1a118c22c8a671e4e3c8476f816f20be3b440338247042905be7958ee90eba1164790809500de0fe40b782630ec105be005801700de1d3c75e8f2b08c63c9c22c8f2108be3c8c02284db012a029c0c1818b14ce019c10a859504fe083444c828308e605ba13fcee91e561d7479484631e4e019c22c8f210d1a52d410c8f1f0b8609fc27c459592a21cda10ac5950b7216ec59882148ebb3ba43a78ebd1e5611643ae8f208ec31bfc09083768ebb02540d6824b0eaf1bfc478474f9e563ba422f8f23001e08cc3c787bf0f32116479080330ba61f0478f46af99c217722f8d32d11e1177e21288f087e70ec41d98ac487ab09c467543d38cee2564b7f43d182964e921ccc271072a06c443f430f810602140b341ffad4e245a0dcc431236d06ce87085f9219906ae2f285df21d9013eaab84be8017002c02781b9264d013e0d987610e9e0f545b181ab03fe013c0fb8b6c837306ac0ff804f03ee06e45b681ab07a623ea0dcd319001506ae00581b903560c3c610920903fe06cc02781f70ec21d3c1ea825d16c50c3e0d987610e9e0f5418783770d3e522c005430f83fe002c3ab874f07a60f54a45834a83ff485c00541b3801607fc67281ff001617c4951800b0eae0f443a78d4b03664c8456741b3801606ac0d9850d1ce907fe6768399065632f2005c1ff0732002c75a41ff8d5e18540ff87610e9e0e6440e800b19821d740a5869f118a0ab41f98431137a32541878c86918b1d843a786af0c2a1a7c462475d8d5e18543ab87610e9e1d7458383991982002c35786150ec21d3c1e983d5055a1a7c1868b85009e35fc1978d6a96c71a7c1bb46af9bc61abc5b18399001632f41878d4296c71abc1cc800b19822d8c5c246af8d5e36b41cc800b199233046b58b63061235fa40ec39910392e161eb8cc5061e359a462c75d0eae355a357c399118a1aba5b1c255170923164628cc0960f1a7c6ab46af9ac2003c02783d107aa002c6bc83990d5e330469e82ad05662c1c5b14b8587a6341241cc6071efd1f4e48684828f8f2e1407d87c71f42455a3e3d3292192003c1298e99048e40e40da9191055a04240228f39176241fc15988390f8e) (q (ReplayFast.packedGroup 6 0x19343118fd115f617945538e950466074c3dc87cf0d0e078c38e8699003e004c044801b0046024ca4a9493197e41ec291826f04da16841b982b3253240d4b208d470ec247f2412c45b06f5188e3118aa3143617bc5e3437b94f2181498c90bf15c63f2c412821b04665b5c1bd4ae38c2a480c50d8642904b2b8c53c9319217e003c30294fb0d0e2bec0f18825160e0c9c0ac4b07ac9a1f260c087c895f700c401a837b02822292571ca7926321c848bf4a798d364124237801b2d12148c53c4ac588ee1e62558ca6715ed2a9e5508993803e00ec44b8917132612da45fc069003a010c0bd8185117d2a860478091103529e6426844a94b7029c097813b0eb913862708473096d141627493a28807011c282840294731814a7d81d1038128be28f822e943f11cc40d48d3801e08cc0e945278d1a149a409c0e71a56086c0e88813007606043a3481381ce086c0e888d3055e028c3a3815f1026327cb2a86590a8528563af88a08853015c21446c782c20744b49935b083a11ec36349b5868a46da46dd24f0b86493c4da88c4909316ec2e5884911b527d6452832b248927264529245063e2cea4dfd00d024126f643b81589377072ca384991803e1e2c139899093531834b2a49a58076060c3a34995803e0214041847c9327007c23b806108f9264644b81c09317120c5de481999ba18ec30544fb97ae287c27d8b0d17d612bc1b08d8c89f72fac27d898b17d913ee27d8beb0eee287c5eb84af0a5e519c5f4883f28f62064334867717c602e499e498b89f6287c4c58ab100962c642fd498b943e0bac1d885a892175aa435148ef801e242a27dcbd717de2fac27d8a1f0c160d8c4a944fb97d62f5c5f788ef09f60ebc5b448efad9a287a27dc4fb07622ac227dc8ef09f5259630a80e689f70ecc5f844ed9b9a13ec2768ef28b83125c39b91e2862b2e3418a85c092b3054c1c148b9838e0d6227dc4fb1b9919f67be96d1022902760d88c8d013a172c45c400b801619f2092c00b024908f6005823c89c3002c27047c980161f224a1c00b1c75025e005809690df002c43748ed801623b21c9c00b072524ee0058eda8a53002c294471b80161c6a2bec00b0af923f60058d6c91ef002c53c48eb8016336a470c00b2001152e005854a9197002c73e48c580163dd2460c00b134922fe00589948a9b002c2a648b780163d8a451c00b181d22860058f429133002c72f488580163a8243fc00b1d4920f6005883c909b002c51c48498016344a1ecc00b07b10f3600583cc8533002c14c481d801626a240dc00b13211f5e0058baa8f8b002c4dd47c38016232a3e0c00b12751efe00589428ddf002c3774537801614da315c00b0c551eee00588fc8f6f002c47b47b18016238206cc00b01b11e6600588c08f03002c45b47618016228a3aec00b11091ac600586b08e9f002c426474d80161f5a3a3c00b0f891b1e00590768d67002c3c0469580163872328c00b0d6503c600580f0807b002c01e464b80161d3231fc00b0d8d1836005863e8b47002c2d145a1801616820e0c00b038117ee17584b317cd0e2e1d4804082c706dc51740dd8016025c145402d805a0db436c8e4d003e00b41c58d07071617ec998864b06da1942016c38b01ba273c97e852f26620db436c86e702c6356430685fb213a42e472a888d0bb6090c19190b1008222449668321005a16f48ff8f8482c74cc4325838b06da1b640b1881b0d29058e998864b07160db434a800b25fa4cc406e86f30e26192c1c589cf06da1b6400f863502c64b3445f88a112a225943e186590e6d058e00586b3092e51d433b869902c642d2389c00b04a2408418088a31962114a06ec0dd0c1b4cc41c5836d02821e9c4dc40dd8716012c5c5933125fa0db436c86e70c1a35642fd852f0a6242ec84e90b91caa22342f0824321620c8c4488041005a0372306c38b25fa0bd4998836d003e192c30688bf0d2b17ec328460d80164cc41c5836d0e2e1f0c32584970ca10e2e1c5804b079e0db4998860d1556192e12581ee8717183432587470ea60e2a325d33106da1b641e483c703a21e9cac596288c1b18341b68aab0c830f3c02583c88c1b002c57d86f306da0e2c24b8e6c8717002c97e87b70716009445145fb8d1e58b48f145dd9bbe3f622e8c2e51429165618883291dfe38042188f068a87002c3e144f98ea22122099c00b0266245a216c013085913c61df839889b738cc25b4483848e07a40f383d488fb002c0e8898a885b008c6a84423ab1e195c6964421854e183a1c8cf6d26fd0de6125881486a336e4475432f895e23c2181c831053f002c3bd8cf50d3d0a5e00a82f31b4d08fe318877b13e908be23783788447551c70941f9896e013c24440e781ce088c095c0e7029604aca0f80e7007e086c8108ff103f104ae0738c7701ce086c93e82ad025508b600581470f8904ae00580e7007e08bc10d822d025657e4043805b028e26440fc823f02be59ac241423f8016039c10d803f010e016cafc801f2042334c3e281f90906360449c8a53159d08b609584be83f312f48ea822c825704241178297025608fc35c8b96825708bc10d8bf501ce00fc0848297010e016cafc8831112a36fc590800b01ce086c81081f92156401484f8ee7215a413c85081d50c9e1eb423186a90d5642a418190a7132205ac27f812a852f) (ReplayFast.packedGroup 6 0x3c40be91e3025639020bec08102fe064c091c12314c204ac078801f0102335400392e1047e478c736412394c203c40958081003e048c00392e119aa0f8c1e1823f1df6478c728864712d20e7c3a28c44824729840958081000e4b841e181f50b7a4e0c180812313dd04b60a0826481e304b41d180f0825b0744096812b01020f1443d8abd0e0e0d440ad93d881e304b40958081003e3354078932d058a1cdc10381b7017a22741c782491ca503c600f8081025604b413e83e303a24ac4a858ce30b8616ec2e581f502fa0a04296863d09ce09748f280f085030094272417d810204ac00f812d04fa001c1f192b102fa074467185bb0502060424d82e325c2335463691c9080e2574474849e880f007c023866b0056101c4ba417d82fa041c086878b103909f60e8812d003e057c9ee83c304fa12140ca91c91151127eb03899b1179126e096808125c21e42242c70f19550f8e3bc8842825b0f8c9f983e3093612140968193025647542b68045004a299c3c58c430e6d126e2c28d25265a21aa096c84f010204ac43d8abd0326161c2c2801f2132028409a89950106538401580c5255204ac43d8a9d0102007c6218a9f1a3a04b4a098e4d0a6634bc6e589c10baa082430943e38326020425f872925bd08fe1e69089049905fe11f82dc8257050c1d1812b078a0f0c0c983e3011e127c913817f0936581c9d188e8893726b4288417f82560f0c24f922707c6064c66a83c5074605fc0a180810bba257424d84bb011e03145a5802512c249cc42e85c50b7a168c12f449ba44e13b421d849b1bbe107c062949d08ba25aa2eec08f1359127e0bf8143066a0f8c09583c5074605fc0a1800f23c6031424f954087c704ac09b887e8257001c0958137118104ae0bf814312fe05fc0a1891101020da41f195ed074604ac0a585dd004a172417f94c304bd17760bf812b010221ec12f82bb0817470c361860a87c705fc0a18081055e4f74012836905f624421d1c77b0102007c1d19089119e535a0bfc08104aa05fc1d1c77b05ba540434f417f897e05fa0c1c05529a105fe040825504a6050c1aa9217183a05fc77890c1274a438c27e846321be161c707417fa42e0204123825504a6050c0bf8d2d0866060c1e2819786524d120c1cab123c505fe478960b078a310c71f412b86de020208ec3a3005a0d841ab8af08103298408e812b010205fc0f7819682ff020437c817f078602040e8811d03de04ac007837108d6047c19a8301002a0892040c12b001e05fc994833502fe04ac994800f1cda05fc09581830e961dec3bc83c32652020400783e31b8a0d545a580e72dc6187a1f1c2c50f52065e0078e6c810305fc0c4811d078604ac0c193290ef6003ca4e8ce30b960cd445082bb018a039c04084bd0875060e095817f0326060c08e83c30312065c94f800f07270cd419e8e6c832f4a7c007839f01ce3354397869f0dfa1c3420582c5066a39b472182ef072602c40cb8b4f16aa2ca46488b12832f003ca4487f10fd2065c59389eb09664df20cbc197247e2c3a0c1c1832a0205fa0c1c12b001e05fc1e1811d0f764a7c19a412b823a04ac3478a8511ce0474095868f092e05fc1cf801f03060d4e4ea854283071a3c542908b0916060c1d1885a8307283c1728afe825705fc0959329066904ae0bf83c3244e177408e817f073e0f0c177922723de0d4c09581cb07c61fc43f487090e62161c4ae836103061be447d814b009a30d21f1c3dd28820d8457f4353941e280c5069447288104ae0bf83c3073e04741d186cb0256284c5048a0307be0d4c3f882ef244e1fa48f7923f141904ae365817f07860e7c08e812b17022e745d781cb0ee20f8c1a987f105de489c3f491ef247e2e9a365c17f0786047427486cb244e0cd402681ed24da566400a85bd14211b2e0bf85dd832613b21a9c11d0b0e05fc1e183a303060dc4970811f066a0d4c0f789371c7a589c5c7412b823a05fc1cf94410fe21fa43658af90e120cd40f7812b126e589c2ee470987862dfc1cf82ef244e48fc8f78b9a8d9705fc1cf94410fe21fa408e83a30786161c9708709009a0cd4177922723de1cc4365895317211cc657e8af28d9704740bf83c30746161c0c18371039a1c240268335067a14b4073861512a61b2c7634709823a05fc1e183a30b0e060c288922712a610d419a82b7170e122c49b853b2899060e7368e51009a306a0bfc11d253e00940bf8731150a25fa0bfc7090e1e0c04488411d878a21ec16e818316da2bbc1bb810d020e1e2c1e28c4302fe04744584aef83060f1443d82dd183a42d40a1831d2149060e5b183c51886001c43d82dd0146060c3cc8b6900a62df41bb80c5058a12ec8ea829115dd2df6050924d01462da40f985bb089a2a744ab8b6d878a21ec16e84be96d30f145b1800703061e6443d82dd055e25fc1bb80c50576039cb7184bb08892d8e1e28007003e42640e889a49663047c23e4a61831a2982495c92b1f1a4b347084b1988ee0702586ce8d094259e2583c6791b3e084c0904afb876a067c66c4ae3993612da551c08f01221e62412caa124e5188e46f94fb1182163a1bdc8c12961024e0498a7906f64c6441290c5001e19343118fd115f617945538e950466074c3de88630d0e1814a7d965b22a61f249bf832b1e69024e53c837b26322094862800f0d36))) (q (ReplayFast.packedGroup 6 0x12244a8824f1eca07542ff83e70f6610f4413969e82df003425b931914361a6434d8163202613fc28584e9018e18dc318816f08b2389c7f28ec304de02749f282c30bbd027604e84b684df00bc25b801f0a2624943c4880307fa10947eb8477041b148c2d0829f0c4505be00684b72632286c34c869b02c6404c28584e9018e18c4766803702de1e2440183fd090a53ec23b88c1195a52c4a49852306521f7c2d0885d2dc105be0b1850b2632286c76684ff1fee037c00684b709d2031c318969d124a14d42898fc711e2121404ed4fb08ee0deca49400da632286c04e816f1faa3f34b5e83d302c618c400694fb0c76242c3bd820c82df18ec063931902c6142c1e9890b013a05bc3bd855906563cc40668327064248345fe416f8656381a04ec631001a53ec31d83d312161dec007931902c6142c27480c7043609bc3c787b910420f0c1ec845907fe05bc7518e0d013a14d4b4f416f8d560c9c1958f4502de02740c985352962132c203c51329250ffe27f820d23450f661958f528787003c349845f085e0cac70a426f8c620034a7d863b07a6242c3bd931902c6286c137820d1fd509be318800d29f618ec1e9890b0ef64c6450d81631fe611647f1820d813a160ca5883c2813b02542c7844908f62302006c63b07a6242c3bd96a9001e4c644bd816309fe142c2748a1b018e18dc318821b003e18541ec83ff2d065bfca268487013a06a44a883690e9a083400684a51f2e12845398a3129ca1cf44ef400d999a003c80986870d760b0472581d30c9e1ee40f187cf10421c8c3078193195a163c67b83cb0a6a0bfc1b986a904d609bc159800d099e4102106c20d1ba60aac2c1860f1c4a11121ffd3191436031c1ec8ccd07a618ec485877b001e058c809850b043652e435d82c103a61ee490284790562101c127923b0f0e32241ff89e722e9101e9fc908107ae183c0c98951080d11e698c8a1b02c618ec31b84792c8252e428582ce88f30f4c00793191436031c1ec8ccd0436058c809850b0c76242ca5c86bb03a61ef4431877b09fe04840a4813708f2250c155844488f30b0400786871c96193cb2d860f0326163c71794b10a8e1eda1ecc3d3001e4c6450d9013018e086c478944d29720f6431d83d3297223c4007931902c613fc50d8637043659041028c450be5101e96c932f0f0e34021ecd44d24761e1c7518d5b207640aa1e9d31902c6142c2748a1b018e086c1e98e5907b2101c146820d0c4a0a52203c43b080e107a20ac32b1f0d101e22f86931f290f66a5c843a87a718c40b194fb07b214b41e9949308f60dea1ecc63102c614b420b4163a632286c06386370c7618c410d84ed07b212dc0b1877b08f1058e25b897b297214cc00f86870b2616246c981d10f8a14dc0b1853f09ae13ac4ab8ea31ab6175480981931356003c018903b205619248b082c10e46078a1ecc4ed0c7614cc31b8631003e19dc20a869b0a2e16841ec8523080e1c54040858889db18dc318801f11be233c2c444158cee14cc4bd93f9168610543bd85930b121b1c28f853f2dfd13664b188f70ec10f0e296949284af27942ba857f14e9031e0a38083010a18dc5509209018e007c33b86791165031e27680c72c4a0214041801f154200ac128897b255e050412c82570c760f0c29982cf161a14844c784d91b6914866228647095e25a21e1c259195a095c128897b255e18ec29081f50a220aac07b8315078625a2290c193137113b6063897b04a24abc12c82570c7618540a0852113720e7c276800f0a82284c4be8a01141e1a142d2920c89db095c12c80c7028214844dc9209073e13b412c863b0c2a15044be8d888a8315043ee8b91095e2eba2a0cb75095e2dda290c141018e0c3e12c8257059d031e063882481e7016c43f40c7810a051c06380f304b204d40a0808304ae482434c869b0c6e18c400f8aa100560c3c35885210baa168442686590a8103ce1288259190a1a6434d86370f760f54079430f93822382063c63b0a661a6434d920904a2095c18780c70ad90c3e09a81470282020c042801f0b961ac432882990b0a025c01580f903620c3c405828a8b0b0abc550882c8adb050412b92090d36096431b863b0c62007c2ea86e5109221342a0c2af154220b44e440c78282094412c82570c6e18c495786dd0ea2031c13cc2ab1371031e00f8b3711aa051c15784eb1542031c66740f3803e18c431b869b0ca217544b187bb01e6008c2e78279129a031e23980c68a2f14cc29086b10c5615042d044ed851a209223cc90b08f1127e14189f0893723443db44859fc23f542128e30872304f4098875d072202b6098813d0eba007c056890f00c622a2203c4b70e2a162a1e1ce6d059e52e425085f087472704015438f9542245a1c6c75b1f190d26175851685c70b947ff42278466089c75942dd8d1e0ddc13882ae85430ec4541428186820d2412d427d91da3962124c0b7137508fe75b8ef9054201020fad2d525a6272c4ca418f831a0a52082cef1036639748669499101e04120bec17d071a3e1a0bec039006a3baa096c143025904ae08489ca8247048c8718cd721d5048e09190c108c24312091c45f1b6103c67758eef08b23be2040c0f10102048c09583c510f6195472040f1824604ac1e2887b05ba03c4af68a9f0c16393436191c28247048c0c781230326) (q (ReplayFast.packedGroup 6 0x10ac42b95c11dcd10e621686fe857f007c2dc85c3057d105678d8f1308c2543478b4413870e0c52208c4591e2110262f183fd001714142748f0d1b6a263c22c845f1e22002c78943ff8a5a3f1a0f1c16f0d1e0ffc3be94bb003e125c204869f0efa18d43178543173213e432c81e2881300b41ffc00f07fe2c0c00786c116090ffe1ff86c1001e17421ffc2e52d7d0fbe41c801d06010f9e1f3832120310f9e70f83231bf5088e7ab822287b7184403586ee87a71c8c8da4391801a22d21bdc00d0d410bce90a90c8859716744b789f68533138c6429236851343841218e5c850b003412f426f9bd6084211fc3f123a908362128eec830b0a9c40a412586463b22056cf6d015903e621c847e81e715cc5a640198efa0064006907c813b52c402e80f280cb1d542ae85730fa1006684186f9096e019434c8c9b263218d400c877d003e150c37688df013a2f2c24481b1035221bc45b812080cb1df4032921909e603e4092818502f61efc3a983db02422234ac7852516310496240806481f3007c36a820d117e52c2034c2f31745019629893a300ca008c00e8cad13265774a3d877d003a08342d0801f002a234400c80810d3e53ec31a86f9292a237c09080f90e3622ba032c06527461df400f95dd041a16845538069001a18bc31a92b90df2524ca7d81210a52049445740698efa0194aee869e80cb1df40348065047e52c2124c06b00c214f211fc87f1182012c9d1852f0ba6013c00388a311d226f2106c7510dae23b20f1c2850511058e5ed8249149104a646a8dd0818f106cab4812906f502762d088df1131024e0218a5a8073118c22f8fee801b18c431b9319143600e4006869b0d32003c146801f02c60cd473680250e92282c3b0400d8072003c0069319024500e6049800d2632286c01c809d018e118c22e92451fc2174c7f940c78812031c98c8a1b012600e404e90130436118c718848509ee00cc208409d81264c6450d80c7007200347168033043602747ee842502c63b24a6c8922813b024c98c8a1b007200347fd845f248a174c7f740398126003498c80c7043600e422c816308c6027422f81e306563d1c2e98f4e83c71a4c231832b0dc10276049863b001a0fec274801f2112312a01cd31914360034195809d00723d6a04ec32b0436024c27b869308ba058c049800d2632031c31b8631114a30547a98095045e11bc34d85231079024e04e93191436024c1958fd482df02040554093841a093c0f1863b2d5205bc04e80fb001a4c6450d80c70c6e18c4809823f1fa2388c9228f6508c21c847e6869b01263f24137865120e909be00f86870baa4b6c3248f770cce2184596423f86560272106c09d2632286c106823d86563eaa106c3230139078e04e9319143610520b7c09d001a4c6450d86370c760a3400784471f0e43240b79641063e427a0b7d0c51d5a482a04ed319143605bc04e828d001e111c77580432a2105be98c8a1b00723afa04ed31902c63ce498c80c702c6381c018800d1e6a0274452863b2d5218dc318821b0bca118479881d30d3612dc53c87b908ce3cb4002920502de59041908f0c82df381c76985ff165a104c770851325b60a642994163a632286c01c409da632286c7758039872201f2006c20d2632058c285803902de3ce40638e070062086c50d9013001a08fc0e983271e3a1ee49028eeb0d0e12dc34c869b0c6e18c400f809d0c4a0aac0c98f2d1dc24cb4a58864f165a078c769871d0432163c46f85190b4100e606381630a16083410d816f09d24c6450d800d047e1a4c1f385d3182a12dc23980390d321a6c31b863b003e1a1c04a85450b420b2ca5883d3088609bc5d28121047a0c9cb2680408597025428585831182062c22685cb05950f9e0b184e9043605bc98c8a1b0a16083411f80c7013a0f9a11fc28d001e189411f43e78d260f9c22c8c1487cf382c2128f3a87a7025410d844d0c92172c0f1871d0b1e23040c582ca84df151c3cc420d865605ba04ec00d096e11dc31886990d3618dc00f820d013905be00693191436058c809850b09d2031c0b7817d1f0e3e5475b826f078711647c5426f9f0e174c25b85f71f12119c1fe83230ffe3e0c002824f1c9105be00686990d364c6450d81632026142c27480c70c76086c0b785d304de0f0c7608dfb00660f4a1e1c63b0c6e031c98c8a1b02c6003434d869902de09bc2e9901309fe142c274821b006e0f0c7ed8e2b07a7109420843c38ba6003c1e180df096e5a7449285350a263f1c47883d3084a231446d82811be50f4e46288db050235521e1c037096e11cc2e99013003e1a1c4118789104e218c40183fd090a1aac19483c31f7a18941558193012a4cb47bc94b10a8a193c2d086670e3a163c28c854715da1e6409043c387d2007c34384251c42025431282ab0326151470c932d296216840eb864f0f66199c2ff871d1c2e163c28c8aec84df142c75f84ff1f9e388c2e98fc9012a15142d0852d07865a7c41483291aca09bc0c98cac878714d446d831705023e6a137c02f04361e6c9178c930ca20a0417f416f801e003434c869b2632286c0b1901309fe142c27480c70c6e18c400f868702de3afc7e78fd51f961aac06f864d04de144c266882310c6199cb2d871d1f7618941558193129a1522137cebf01be1aac1f78e23005e3f2c25b809d1f92) (ReplayFast.packedGroup 6 0xc847c64305860a10fe07d843b03e210a404481ad21c110a61b581a685db156c37c8908834f069c14ccf8d081a38420d3c29909d207c490b82ec804f07c404490e10b36429402485ef2182397418581f31266424c10d800d2016069c01342ed811243841768ef10a16048a14cc2991f1a384414c840d9f1a050c1eac32121490a6614c81091de10a6617690dd09ea07c48708ce5011106ce86081f121c202240d94289853239720f8c14b02823a220d9c4ef07f2106409141a78bde34ac72c81a70bde181422486f305da3bc402493c901d650a44b183d503e2495a013c0550066009a0d3ce59129225c2044ce5d218218540448ef10366424c20690a50512222440088591006215421881a6881b012486088890862185401982912016039c0c141b381123bc418581b2860b050c77841b382864292044c0fb08ea39746a790c101f622243ff8821000a10c430a8033085243340d98057293221d423f90dd2d3e1aac04481d503ae402c82b8ac7048e0c12044c0df08ce208420687ad011210fc2da90d488ff185491b892f065a402c07380c888eb3bc418b909288532224403879b0066185457a900b01ce32ea1c3cb0b21260c2c85241a78dd247a4185831d034e424c85a924921bd0bb66a781b507ed0a6672c922f219908f6184909283b313fc14c41a78e42438a08dc4e92b324b4441b40f7949a0bac62e4035802a484400e892d0ac6590c006821b035e046c7d88fab1c3e002c01a8315137203dc6748fb3034e53d495c8d4708ea0e1c2a194c305f9069e49187ff100e20843cd8925245e144ca498fac823700744968e6d02360074b21800d0436181c10c8563125a0054908800f0562002c0d381d91c3e17a494587bd09461f8425282ec83b310bc11e41a78016069c4468513035e3eac49187ff10422494a4a8fb2835f0cac00541a7891651344a2800f03b239c47d591210bd210a208dc01d125a13a400593271d2603dc18a4037806e1a9cb18824b02620c5201bc11f02360bfc35b85bd2c620944125800d0d4e181c0d3863d026200da0d3c11f02360bec0d781a70afa0034138932d0262394a01bce6d092e150a01ac037006a536a22dc5c30b76112217cc2d72c2106f63bc87e6824b29345278a49201e276a028c5430891011e02881bd008e2a840534051837a4c6c2dd94030a0231dc3e682f9263211fc35095eb1bda493c2668051064204941918ec308b63b32266c14b037911fe0de8c7705f2052c60e84bf059d06f6a8681bc88bb007c2ab8d8b296106f60de92192746140422e847f25b2154223fc01f008e0254335967688bb0f6498c81bd242e48646c8859f08fe4c6c2dd924f01e61174350804f096e2544244445d983a12fc22e447f808e020466a80a7049a326c72943a3927622820ded217274614342808047154602a40539319037a097ca86801f07b24c6c2dd85bd08fe06040c483bf0f8231ec1d1447f803e0abc4e58a9b120e57ac02784b71bda3132161caa3014d06f698d85bd27461404a8692192542007c1aa804726320f6423f81bd2c9a59dc65680a7015652c40488cbf058641f4350874b15c50b0e1cf801f097e30743e98a81058651b458f83012a890b0e07987011d4e21a48d941bda63616f42dd85b92542020416184bf183a2a042668d2301e706f40798b52899b51cc2bb8095089651341bb892a858706240c0839f06aa57ac83e86a11bda1d943a5848b096e493c161848911d602c4073811510b619f49d4447fa63616f4a8692192542111c4e592d303a2253c48844798cee580222ecf4f0646450220ed6c516b215e45a243d9a42e11e422e841d08fe1a8460e83d888ff1a8460e8ff2883b485c23c9219263616e49d1841d2dc20c9c1948ecc88bb11749934479a746485c284847f099a1434764847906523f0a23cc509242e11fc23c8fef263616e420e44cd88fe4c6c2dc94fb0a1a11e490b84cf1a1259c4266887f2ced133e23f8479242e133c22d8fe2899f4c6c2dc841d08fe143490b845b1d860ca47df44cd9d8a0ca47e0447f88f214042868509263616e4a7d847f099a1076a7d87c9296214b420e44cd8a1a12161958327008111fe90b931b1a4616f42dd85b9065611146ba92e508b63d14b38924f10fe202223cd3a308ba29ec60e4461a07a3e7a22ec5ed0c0a484422480110a56524a1ecd3a30a1a0f62224c643001a18f2223c047150d110ea888f02887b45b43909168882b2ea42a14411911a096a204c99704c9100e298852f2585014600580510f9a31dc5508135122e12dc43f847306563ed47d7845b1f71014663b89b8801710f40058f0d292210f420a8f1300163c3478c840300a1002e78d8411001611247b98e031e3210c4204880110b210547898ee72b82110a005c4491c06002c22c8f111dce117475d85ef07f2105478984470cae092c00c8bc6888f112470184591e22111c77380950ead111e20a84471e25117600784151e2608cc223869288931054789843d08b213847884447884a110e2e98f0e887b3c5c21e8f0d08c63c6a21ec4151e264c6478c93a30a02014220ac43d1e1a122c20a443d88be3c6a028cf1b00a2380ca4685bb1542543448b8f1708b63c4492c847323ae206a028cf1500a23c3c684844280a310ac2fc8057087a001402888751dba119c3c38443aa1a3c4422d8f16887b))))) (q (q (q (ReplayFast.packedGroup 6 0x40636f80d18ab225b408080d103c65b8c1ea4101833207bc4b6821f073e0f0459381530e1a15ec5a28559037a01a47d3877127ee040407e922b13ee23e447a8b552dc64df438580b3016a11fc08c421f8ab2001a0f7ca8d033315d42ac8a8b13a61c34003922b073e17ec547418f8ed224649da418986aa04ee0019098825f04ec097895e82f7007c24d40d590661e8428d81a1033203520acc57f25220ee49c64131aaaa090411a8e30823b0ecc5dd410f8ebe23f201ec317065243f2001c003021200f408e410d86ee0052083c047024100f60c682ae80070474083810d03a2000c0bd89908007063400194a10312042408e810f0142539c1ba80810b76172c54a92cd02b201946d94003828604741df800302120aba001c10f0096020408e815f0006041c0e8801f04ee22a401e87c12bce087c98280e6823b000c083810f021a074400f94f70262050c040811d02be012c463890d01da063c04b89ab007a087c03482271635047608e808107910706a168894823b000c09881d1020e04340bd81c10f161e04040814303c653dc4e7909d031e047203ec35706c63092001c107058e0424001807c8313041c087949e804b02ac05780452a5a011c0c481ef010247fc0f685bd2bd60094a8880a914aa023c1a3928f10fe209419f4347a02e0d1a057c0450152023c00f80ab015e2344a888081001e0e8ca968019008e07bcaf584cf0f322cec0c99451139e28da267cb3116f50e8e0f786a08313485c3a981890cf2214c05594510102125c022952d068f273c2b5433f92c2544c1a3833f04c5062633b8679015e366c24b80452a5a18940558189104a009408484cf23fe16f443883a305fd133e33c8675137d07be00681ee899b0ec41d78358820b0ea408243eb802239e202cc00d00b10a0e453828283ab07541f5449d894a251224cc31d1b050a5e01888d28047008c14b42bf86d20afa209c21b03c50e56a28815f0d6e0e521dbcbd905f90eb60ee888e866330d42cf430b8e961532171c77910690b46007934a844f13a4abf41c9844e498a0a6c4131371044618583231d710346386922a80d32d5c068806915220444595815303922d7c1d6876914ae27ea088c111162a07245af8069152227ec05b82e3276904460e48b5f0ed201a4548890104e212641dc89fb265a4cbc5a081a9036e030405e849d19a20d542668111029a01bc16841c980d22a441988b5b076e072458183c11e7e29dc2678e9f0d4a0ec49a644cf86622d6c4fd80690f262a420e4c069152215d4198876d16b601a454881c9099e212c98e44cf8ff6339a1dbcb2b00d22a440a983a513f60cc43b6806914ae2a42198c069152227ec3bb8331076e03443bb89fb00d22a4438783c10e6a16041d88b510777055452b43b780d22a445a4857101a227ec0e492fb1082497c1d894ff25ee2cac171867910210cc659583a50d1103460348a9116060eec4fd84a900d22a442ba81e3039203449dd80d481a301a4548819f273901a60348b0303c627ec0408b5f076e0d32034c9fb09c629dc26b808116be240426789fb09da0b8c33c84ef0c362c84a1f811f113a4b1c0688b2b00d213c2068c06f13f6073419888450f3e20fc3f4870326c20342277c3b316bd13b64fd84e381022d7c270c3b30699135e25489fa899f27ec0e6808116be1da425485730b5a212c3fd8355290913363628b4889332d7c5488b5b26a227ea23fc4b1093111d625887f710da1fc43ed87f90f421dd433692b52862501c3fe443fa42e0daa21dc1ad0d4110a61e48081078d0ae651984ad1469098605b81cb0eea584416c87f10c2a1f6c15c8260882f0d8c48e440d897a0fde8ea801487ab12fc00a43ab9f0e386c2188f92870f23341908f5c86d70034132434386860aec0e043058df20cea16ac2eb18dd0a6630686771b550a260f1827111e109a61908b1c847b14c4a01422b801e2e443608b928427078c109836f176d084e36081a7001e1dc40f8835501020d6445c84a70b5e212c3fd95a683e3003c76741d98b921a5a0d9c77919be22320d3c00f1ea902b60568b67258d04b638182f107560e0a082c153285503b68308ba080934c941098486804f078c00ac2990092050c16a84292182069c01380490286429400a81f11cba4334076824b201608ac0ec909281db433402484292182179c0f88e5d0066050c8528015043633fc8704049834e10ec1b5843b034e009c27f8ef1002a07c402490a5047a138c28f90cd0a263974017821b051239643ca8105000a092c91a900a811313fc99340499de20fdc00a81f104aa438421490c109fa0222013c1a7004e0dac09140278876437c01381a70a06012467290c109ee06ca024c12d0029009e2068d1f2182437c27b8026802b069c0248269070e14bc18290c1034e13a4024801509ee437c23593fb134100560d3830509d2012400a80ed1de21c7c6194387834e0c1427484e307aa03b4849838712510f5618284e9034e138c02481f125861ad423584530a861be41348b068273181428f9495082e007496185bd0d6a11ac09c85428093012421d83879de20c142148c32809310340a190a500920b561c381a6809343840f885db0092069c18284e91cba433416a85130b664b12182c1a7087e3bc423a81b306d63e3418283d48367050c0d94475887e3bc41829305214a) (ReplayFast.packedGroup 6 0x741db40c78cea335433b80c72b750b5691382b6842f085c98c817901021a643bd800d296202ac656883b02420b6c12282ad06e21d84049954b06e909160bc8288842f0204055860705b6003404086990ef652c4656821726da1d8412291fd134e59344798fc7096d091616d8081195a1dec34c8179001a4bbc2f794b126da3a6c9bf876116c24c6414482ab124108066db812082f31a64096c01f06a504162e285cb0b7a1f0c23540ad89fa2ab2039c07301020412039cc71020a01cc6168a5d025a305c998811f06da14bc27c84bf008e02b46238495069104b60e594810a5e319a082c0d714ba01cc6168ad91e660b5492187f10fd21fe43d7815314ba072c0bc8559025a31c41008105182d080692187f10fd21fe43d78153039605cc07e87a1133a267c01692fd188e0a3417784b107060dfc3828244820b1de408286fd0e5d04b60a9931f025a0bbc10042458eea4df49c080d3016602d413680012815080697e8c1680e7035c52e82d5188e091403984fb188e012c1b78ad9076211d49ae4073988e091410d80d714ba12c43ba81cb05aa26744cf82b105d22e741d793550fea1fe441787e50f5e012cb168ad9182e4c441da8357000201cc0cf81a1016605cc07e87850a5e484c633946509920802174d40d0819091606b877514ba072c16a8b450e7e1884174807909f6318ca0f81f706c2091206bca5f01ae109c05d83611892254c637429d8aea169a06bc4f70a2e035c2978c6881af297c6378777053a13ec06b87f9108e0d3206bc0d715b6297c1d882f8853b31bc28984f70a2e297cb168c19189233cc94d829d18c913de06b8adb0762297c62487a318dd0d36a338c4881af297c284808118ea072c3b5834d18de15642d6884b0ff6521406b852f0a2d035e52f81cb010231d43b58c6f0a120d342ac85ad10961fec06b958d084d035e6378c4918d2297c0e5808118ea1dac284834d0ab216b442587fb13122e7c06b8c192536319415e84fb09ee16fa06bca5f0396020463a876b18de14241a685590b5a21143cf800303a23a74280806f01ae14ccb16860a869b297c63781cd00061ddc254850518d615742d6884b0ff6020463a850d01761464a1a8355069a07d228cc081076631d2286ca5f0eee0eccb08450598de000c0e88161032a0d342828c74869b0e7c52f84a90eee4e0427d861b069a0d54b0680bb055650441ab8c188a0b14140b0816b15b630bc28c8c6e8a0b31bc2828a5f039a14242ba8519185e143447785ad173e21143d2879f270a13ea28cc5750a120ea48ca451786c631ca286c77718dd142652f84a5189114160408ada8a0302dc05c84fb1c66319227cc003258d13de00f835502763124637806f0b2d13d67f384591ff513c601d809d010d11f6051847c89df473439c44ed886a2f6a271cc1d0029135e59a8864899f0d541f3832106463b042128ebe899b1de444d971689931b3c2ff851c89370d4c126447fa4b2038223cc34911e111a60628798888706c49e140498422018c0244411882234347354411884a10c4884410bad161042070c10b01c10c3e60e84bf061e17bc221825909e60b3a221c4bf183a005418785ef0b7600ec90495f906ee51342799259093e36dc0c98444861f2d9c25f8c1d002a00ec2218469061e13cc69582af013a1a04167430f897e307432284f3061d11a625f8c1d002a00ec23c808706ee23742344479897e307412c84f314ce0b3a179c52f0c89042e08582f288ab2ce45974427884e2d1c22a8a8f010211e222ac427168e115423cc6c516b9115622a8427168e2d542b889f9038a4bec6e083b110822c0496e925f06ee4a5c0a787a488ab109c5a38b550ae22ca408183bc884f14c403484270d822d72228c3b12d95109e2138b552dc6020490d8a8e884f0d8c2988068877b4bcc93092fa841f004400d820f11850d266968aa1007602a41438bf686830d249cd428fa3ba2f3c16b8a3c850f34b4279814b20520a3c14382ad07ae109a147c4a5183a1284841828e850f0a1c18f93e685130a2422a428ba6fe2442144c00d06e2114422d83bd2d4e0abc1a083c9030e0a24145869b0d323a3c38d445588a22444228841d07790a2622883bd2d4e0ffc0068451077a0abc0c3845b29ce11144bf828909420b2a228c00d0359061e00681ad0286061c25b83bd055e09c437c800d283e5904a378910883b5a9c1ffc00326fd061e37c83bd001a48c49d98187283e19fcb20946f080a0ffa0c3c1870df20ef491893b30c0e1014006964128de0ffe0a18910830f0ef433c82c524624ecc37c800d08d652e4533818687930ef4685800d14fa12dc22d877b01020b6c69488f3035a0abc1ff94e6877b00340f181432c8a25fa1dcc68d001e0c52094d41104e604a21d1c48b2dc611e459e4375899221ca148c291002236621a3c57f24a50c565d6831506c60d5c5d9802d16f10c5618a8a93010215cc5da4315a41a53f490680810999063e1de818e84d32c74134891282230c541908110867f12642c642c7a8ae34da13bc00d2d520c0a113d16108aa459c22891568203040404081ee843f000c0e8819483df10740ccc1990a621b040344199820203cc4fe8b59095206645ae8b590eee27f400f800306660e7c9c08b170cf22dbc42d81e306aa3a6c05182ab0cd6408452a419996b227f4199839f0bf5)) (q (ReplayFast.packedGroup 6 0x1f943f48117066e0dfc62881f7101a099c216941f15ee0b141a78d2f19aa0954b348d5486a70bac614425986a609641a743538456394a1a7c0810456582c478834f06a6079c1238383885a029a1a9c34f045612fc0408cad0456582c478898b06d20bec0408093183a54921a7c22b2c1623c41a7826501020e3a1a7c08103d2079c65692a30607310c1a8412983ce07a41028128845723c4006867906060934478963304550c0e478800d0d42136c478800d0676007c33c83031a3223c433c800d003e0c0c19d95eb0d42122c622834f177e2b5c42d434f988a0d36615885a864f4de413881b1036e2bdc3f74313949a0c1e3608a4e85db4c4c0054287a042100a13fc0470035093e1e08cf0846f2e2c0af89ce806700cc1fe41318262517a0d4c61d0c4201a20c6c04726e904fe39283d2821b486400d40cb8036485c10d801b021a032c540410d803648240a58c8081970bb411b40978086078200dc097003606a204bd12500360d4a008c6a1012e043412782a905563f348a88011027e20aa008c097049e0aac8a882a9019609c48c3801500221a440c6801f04be082410382bb29f611f4566424f80222bdc065418d80220054b6b842704823a42086c015224a025c00880cb07ae45441558af68197006c06591511f9a20ac00d8097083a032e00d8fcd2312043400880cb031a26348818313069d063604b82ab20f23f348c385d904360054007903104be09fc3dc928b071e063479840cb80363f34086912504ca0c7c1d6401b812e006c15691508037006c1948f3080370c740a1912480230054065824f0022461c3508691084e090411a89651d2213747e64011802a032c12783770022093c0a18f31035a0d32008d125002205041918f308023048412780cb26da006c0089125003e025c0c480a6849f032c04b8015049e003414388f0849f032c00a8479061e0c1c1278255224a0c8c0848f30849f086c8c48fcd0bca00540078e910062074c3dc9205060e45d404b8327055641e45969031049e0e12193cfcd064e4542183c0cb08f20052065c01505620e1c1c19189060e09541298247230e0d243488e9120621764065430787060c1c0a58e90860f00541db91870d420c1a1dbc1ad070d0e0e04b8387224a00541568382875b050479843879f9a0d4c1c2c32122490e0e1eb915086eb000c2404353869a0d3e0a18f30869b0cac7e643078d22090421342f980460eb204bc2f9012e00540f1824f224a092c0d4c3211f99025e00a81e30436125c007903105f23da47e6834d0562507c16481a9036e030404b825924f23a4402a80310f9617fc95c9174812f3f34892831f1e62010c04b830722050d3600a81e305f200348f142f9a31200548c386a107710bce24993f485d32b4c17589da81d709c4149409781d6078404b8c3085bf196c2cc428ba3aa496424f4217a3be3aaa0eed3db0c7d04f6303844901b321ec01b824f0ace018e0318037049e322c996877b096e48c2031c2ab027900de09e85ed0b76085c031800d006e0814155932d24b22cec0ee8fa2806f036401b82170bde36ea06cc06311e20a2c01a4037842e00dc06c85bd0c0e21ec96682df25c20d3ca58821885bf21ec1f642a1803a13a4910906e80c7018c09e80d90b7a21ec15582a12962269c9b642a1a7e625ec1f7936c80c7085c09e85ed0b76191403182ab265a496425b8fa2842f036410b803505420b7c31a80630a5e2e241f8840c85bf3f7c150c5ef0b7a18e4622820511e239b49668386842f085c145c00d097d085e09e82ab042e0064a1c8062842f191410b8fde83bb1cb4395806709724cb4576413d8bde5a9c09e887b0bde0a2a09ec0d90b7a21ecae940d98bde2ef406c82db11e2049e25f84e281b30b6c035c4bf0069018e2de87790c724db495b96f1003a32941804051809e014201ad319018e195c093824f006a018c1028af704ea26cc2de8af705563bd2031c035111a049c12780c70cae52d4031852f078247f491386e3018e530c9668e6d00f60f3447485110c15018e127888d296a47f40358657099a0abc22d94e71176010c4dc4035824e09440638657199a00d4193860e806b00d40938251018e195c666824f0782018c047832106560a84005804305ed018e1e08127049e09440638657199a077403194c30541018e1f183210656002c2858043027a036201ac035024e09440638657049e181c10c801d00c60b7c1e082fb13b90b7e72c80c71886183c24391d507ae420201ac127018e195c5de820504a2333412789dd064250a401a82fa824f031c18780c7024e0bcc4464127818e19143bc865703ba322c37682e90022007416f8c43028a049c6c0870f110a20e216fc0c71916114c32b82de85d3031c32b845319164db409382df87820a8666689dd06420cac966800a824f031c645887b1886183c4088acd0542128c11b40c7818e0034303821705d24fcc9b7932505f24bbc2f7846b256e4db4093801d05b60c0453582de85f3003406382170c0e4fcc9b6801f0c6a019c4c142e9801a078c06382170ef60be497785ed05d21a8a17cc00d03c6085c00f83850a86005433b94b885d3003465884711cb1031e10b80c72c49080675187431945031e00680812632080400686f908d6052c98c821714fa19e433b8759018e39640f182db06e20adc08f8dc70292) (q (ReplayFast.packedGroup 6 0x1a82115c2470521089600e83d48193039c02390b92162401c85780411bba0322071cc4506aa3f7c071822b03ef0034a0d930c81c709ec3568c45023e3f7c05b81f7051a08e40e583b5047e01bc04280e30f3e211412181d10449090e9d78ad0847f09ec35681f7047202dc1aa8c45023e0ed427c836315a908e60e28fde83ef3f7c0e2827b016e0ac43568c45023e3f7c0068355003a33e4418889503ee08e41cf823f00de56fc3fe82af0f3a099c3da423f801a20c49c188950416047c27c836b15ae26640f4863f05f108e605b93a884570d8c5ef4229845208ac11c84a918b108e6114836708c108ae4f68367149908a613d81c509560d8c62e41c589160dea0d1c00d2c4d02e629c919f086245da013c00d004d01fe05b80b917a9015e006826280930ae425784b1183d0016002846702aa0fda002c6e7069201240aa821b002a015c002885708be434ca4b90ec80af117c8699287202101261a4801d0a5e00441a486e7218e42f40248f8700ae01fc10d80e70472017c84f836d0d4209bc8ea407f8dce015c03f814102f901fe7c390c70bf200443738e77051a0ebc01690af0852012c1e7870f00fe5b8cb398b3c80ff1de41b7834b0b8e08fa02bcf870882431c72b8bb900622242024c011034601fc0fb80490436015c0848eea8093004403f8e57218e14bc0e28243213e0db4350823f0091071600890832dc501fe073807f01ce098c09096e28347004401f87a701ce0e8c1b7909f02820c8c7754187812a0ffa0aac3490039015e0088349003a431c85e900900ae427c03fc36f0d425b8a02bc5f9003a1b9c0aa87a71cae01fc02b87950f36001442f840f0b62119c8e74155863e3e1a024c04923a904962988ce481ef1cbc674800681d714c49d140638f4e108a00ec01d11e219e411581e3024a018c075824d0d42122caf5835502aa03dc5df834c81ef007411581e311e2049403180eb0d42122c182835501ed03ae182846b051210142f782a71125018e092801d11e219e411581e300c603ac0c386a103465a9c1578275014612dca0f814905761e641ed8442834700740c386a1091604940aa83552abd061e00e822b11e2049403180eb0292050c33c81e3003e1be4235818708b60efc1b8943f0346242463d80a30fbe41d44688b3106860314a7284b72c9e27120d1c1e3030e0aac91d40638cf2078c9f9824d02f2018c91d82ab048903ae0928143034600744788679056208ac0f1800f038a1be422d837105120f2c74d82ab06e64cb491d964112120cf42eb80eb0f561f7c83a8df3089e193c13584590f9e39cc3dc8296838b04941aa801d11e208ac350833b091603de07b835c8347052c092c01d11e208ac0f18125247609c40e281a30d42039c2458b2506763f7c53741a3803a049411581a2838b23c400e81250cf208ac12681a3a632048401d822882ab00741158a4905ca2cca092c01d11e219e400f812509360494298801d0456290c22a86c505ca293a092c01d04562d8400e822b03c623c4031801f2bfa04ec07bc2e50249018e33c824d00c64bba077c2712d6e2efa00ed60b171223c400e80f7034603bc138894b145a246c1c28a4f076652143fa87f90fca1ebc02585310a5e0ba45e28a450aca507452382ef01d503be07b81a3149600745c488f114760e84077894b145a246cae687f50fca42142978a4481df03dc51d826701de28b448d81550347073c524415585e20e8407b8a4b0346573452787f101021fa41bf82e881ef00745c488f103960bac0aa835301ee099cb1683a118220d5c17881a318be0204174837f0fd21fc439941a385e20d5c1d08381290903de0aa835305d6072c00e8b8911e24cb44a58c41182202e41ab80f715a6020462f9481075903de60882f102a6068a00ec0f705020bac1a788f11712007412c960a803b0a0417581cb01ee0d8c5c4821b11e20ac460882c506a60e8417886c12b92317c3fa87f1010207143f287e905d251e4842837f003a20341338af721e50b16140815585d6582c4788155070a0ecc62f428181ee23c4b058281070a0c1a140c0f701de28b41b18883171223c451d831307420bc404081c505d2569c0a98339058a045c52284bd23aa34bc87a40ef9712582c478801f040a0cdc094825b061e54fa00ec2ef05d64454608888301ee23c400f92370762569c0aa87f506a60bf417d87e502a642142e285cb0b7a007407782c518a2106c2614259803e081471983690f224bac216812905020fac04b825882ab582c5c482eb039623c41388387129630440aa8c5502d603ac3d282ef18be0d5c3b583e10fea1f94a0e83ac82ab0e1cb0582eb11e205541cc83c118be1b142988bc482ab0e3c174815505d62e24b0588f104e20e1c4a58c11281a310405c81cb05de0d5c0d1c1a3075b14bc628438f85d623c4b05940d18820efc5df8f01128e1c5c2278c5509721274abb438781ee23c4b0582eb0d82317c1c2c8110e1e0f0461e434f8d82317a19bc36917110716040822b2c1623c44c5899906aa0ba4158821b06de03dc0e28a2d14961dc451d86cd05e2071c1f08153058a1fd43fc8a69067229043f2881f0e82068408b8337101a124423642c5a83e4cb40fb82670fda0cda0e2c22b01020ba4b0588f113160d4c0a981c506aa0dbc07b89990562086c17595c918221fd43f882f10672) (ReplayFast.packedGroup 6 0x52c4006936d0d6632b400f80df11c602542258695024103ce2de8301003a0cd206fd3270b1652c4006936d0d6613ac06f845d0076048434a809c81bf1ac433b809c81ab0d841b18068817f001c1c8801f01aa020465680ab017e48ac97089d510ba0ada06ac4f1010202ac05f812124564c64af540bf803e48acaf589d5027901d62089105220210ac733407180e20db403a8355017e00745248ad118b21afc1d887f901aa0d1c62d40d580e20db405f8c59003a0d5403a8ad10d7e1fe41d880d5188e037c6298a49003a15a492940df8ef61f9a06ac0bf0d86316203ac071017e01d41b6866280eb020462d407181c6032c03a86e71fbe1dc403880bf003a4e0c52482ef039632bc3fc87f10f421fa456880d505e630fa06ac1cb003a19dc4dd819f02b2316c3bd87630b42309c37e83a512b101d605f802700323162038c0bf0db2292462c877101c6032c36c8fdf0dc61b2405f801d0396027465784670fea1fe4599897712f2313c568882f10fa1e8406989bb00ea01c40cf81a1016603cc00586eb01aa147406f94bd10e903ce07d93f681c7047c07940bf803a10d405f80cb003a009c1aa8fdf010205e436c907313322f9a05fc0bf023e038c1aa80f3807213e2071c01d086902fe065801d18c20d8405f801d10a102fe07180bf004d038e00c80cb1fbe007462d80bf0869032e00686a1091624fc071801d086a032c0408c5b127e198a067c001016602d408c40cb95a2033c1cb893f0d5a038c0d180ca819f24fc35680e3003a29240e583e50ff20ec4929403180620034350848b034624fc071801d01e60034350848b127e038c00e86c110a23162018c1c5006102fe52784a918b500c649f80e3003a00c421a8a48806324fc071801d09da24fc0718031073e19c40c3407f803a0a141b58369043217146878334806324fc071821b003a00c414696a7055e01fc84e80bf088e393c2b580930cb623fa05fc07f001a00f4018801d1f0a0decb53828d04361a1c0018041037e42c44c9840880ff0dec245800d2bd624fc071807f02fe2b5c0af801d043e1ab47a080ca80ff4b7c6154031821a058c14a893f01c6061c3f987d902c6003401e82670a2a0a9415185d900624b7c05f403184ce24fc07181870fe21f6c3fc87a1001a00f410d8687003a072c03f80b7019e00c415a407f8a2a24fc071801d031602c403f860917b6122c68a92df1155062e49f8bdf0ee20034071801d14f626ea0c3c01d07be0f740e58a4c82c724fc5028b9116ca1dc40e29380821b58140408ee2806300c431340f3886a316a065c01d02c502fe5028665149d02a660e8224811f299c1568025009a30e4781404d855a013402295030152023c40d404d855a02ac0ed8045055a0094084804d017e032c0c980f3012a0382079c2ad1611032e1e7866b092e003c18a8e9b0d7902fe156816e8133276c2598ad2807b0264023803d22a902668b9804722d6117c8aa403da2e6118c8b78345012a59a4020803d06563f1201ed1732172299c8388109008213f4022834508c60254a96916f014e062c2a29451064600f488e822b087240b415984fb0b06113404c85cb1141018627a8fd0805703cc00f800d10620dec027829f013a57ac02e8085010600e42c78169017e00ac50f8b8280bb2a9c1bd403980ba0034350805d104a02844c980cb007101760e8810d16c2027433b902103a2000c41d805d00c2192c0e0844305f616ec9a78110821b057c43740f3810a0dec09a814711c200e609a800d008e02744ca803908e62cea065c09d0cee326c48b800d106213cc01d80cb003e01bc2ac882d112e265405880471c8200744dc95bf01e6376407cc329001503ce323954f12d1032e04e86772106003400c803b2c010276a5c84b7004d00e6023908309e62094071809d019607d41568038819700ecafc8087047e016c0fc409d81c600ec03780cb2bf204d40438b61047e051c02d809d091612dc027822d0ebe058422181dd05be204c03480f31b0a1c441d383d701f1032e1bd84b708e604d44ca4039914a0c7c922402786f610ec01c84450196006c0138419030e2712013c027083246d2065cd1f0d41009e2ac80390d42009c1bd801f0202032c1fc828308c602540868ff3036a01146b880a70312087cafc8938821b0dec08080cb08c6156410e4039821a09bc1cf86a1004e0dec11c82ab002a4fe413f83f9093e00e42f5821d08c6421c12182171b5e0a5c3dc9205003a10948cb860512922bdcb38932510fe048482194b106aa0a6402a82b3290e17f403494d313d1090e1bd84f0843b00541bd91b5020208cc10e8eab16c2411a01cc27f021a09bc01c8ff2821b1a84086931900350436013897b002a064c086824504861a8414683f90bd609ac11982970f7220841f68f5308b23d1412c94b10a6a14fc7a687830d561a4c2658407155909ae1fc8245048638342638200821b090c1378ec5021a131c135426f855a009a135c3f9004e0ab46ad424586f60912121c37b048609160c98db68487090c01382ad06563fca121c027055a0aac0c9832b12f603ec35d8f7b03ae193c023801b1ab6090c12c853f048a3fb212cd24f0c7e163a122c6ab09fa0fa480985350a8e5a7c3c488030b6e0ff42fa8ccd2ce21e62121c0fb059d04fe09f843c847f00ecafc8348804f009c35042398c2a)))) (q (q (ReplayFast.packedGroup 6 0xa3420f86931e1218a422c84df06563bba044c04700aa17a401980830266024c05582ad051a32b40be81d30f722084044808d1cb2322c37a804f00a2164c2c784e909fe14d46d1819d01ca5a7c26c8ee4811b00cc055828d00aa024c0468082811300cc055828d00aa024c156817d010604cca588089011b0cac77c8eeb08b21a4c7778629012a03d2044c0891bfe3bac21780150ba603c2044c0891cca395c22f845901b20052044c5e903a61ee441094930a260224a4a90c30c5252fa044d4930a2610bc49280150ba652540cd4055806604cc04980ab055a593465694b11f2a3dbc75b864f01124c6402a80fb1ebd01567c38e1b1f2a0154068808d071a174c1e1408d805e0232068cf871f2a17847c485f712460c5c3ff8f81240a075410186a91b0d022605582ad0266024c75b8033195a52c40238e1b1f0e0eac27e8f871f2600bc44483171f0234d40c18f5e8067024c05582ad01a23adc65694b10066039c18b8d351f0100ce05582ad01a23e5409980931d6e59347b78083296203ec09880951f16022498c80328113022422c8f86826302ac156813301a252c4041964d1ede024c75b80fb1f2a5a6c7c38033078603d6a5685450ca626a2019cf8707d2386c07a8f5f1f2a178432781d71d6e0a347c786ab00661f543d981fb0bfe21e47c48f8b2092117c00a40339f0e386c4138805059a00cc22c85130bee0e341178f8a81f706ec43340d181560ab404980d081eb072427e888a81a352c40998da30476034206cc5d31cb5034607d898503760cd2064c4b9265a0dda04fd32d096a027a041c04701560ab4049808301921be495e86f7210632b41e58cd5026a58a42e1870d1196493c3d888e901760382064c0830126011c09980ab055a03241e5805101a204c45dc846309ad0346b7180d1097e348a064c083015632b41e5837100a24b8406d8dc701b2270a041c093008e04cc05582ad2c9a32b4a5883c10106052409b875d01920dc40b480f52b3223a409c816b26c60a4c185854b125e322c00e869b0ade40f4013416b88d6139207ac2c706aa03d4110833d26da0a4c99694e1091e12dc24f4169858e135caf340c9829204dc3ae80470a5e1be437886f72106332c25f8c1d1132127a00fc01f019104a600f812882cf007c0c4406d803e01b20b1c01f0829056600f8ba28277007c09d414f803e0f8a0a3c01f0cd504f600f8166826b007c4c14115803e3602086c01f02d1041600f88968187007c2ea409f95ee0552041c0ab11f6011c0498511078204cc1568cad06aa14b4298809f08d6322c273809d010605ac2aa80a588e61e6204fc3310a22118459f819910e633ec05c8a2f12b5020e04180030a2213542688b950102058405284290aaa1c641f8809f19720da40f18122814b007c5d180c30f31020e041964d014a04141498369246d041605580a506f6020c2698503055a59349968cad06020e7c1e5870d0e5e0cd43b283412bb20df414740a58106140c05582ad2c9a4cb40528051037a0f04970837711f60e4c16a40a58266020c05582ad2c9a4cb4a5880a5292a4db4645802708c215bc1cb8220814b593499686a106ee048a041c0930a21016e0238226807f0d04305828f02060e2a002c825020a029425f8aaf00b634ac0a587a7007e0d24002801d002a08a46c4403f85520ab402d8aa1020a029425f8aaf010604d40a3814b028200fc57b8917132a05ec60e847b003626dc113831b2b71041602d80df829600aa064c5c704ed02960528824817f13148f140a59542016c0a58141007e0ab40fa80a6809b013472040879542029202dcd2b0f4e039c01f81f30b7a021c02d8135028e052c3d380c9017e153c44a8ccf153e57f205fc0c9003a00fc0f985bd2042052c0a082ff017e3942064c03f03e616f40f681470e8e053c043805b20422324695814b02821e9c06480df05fe041401c880b17ea045433e81df00d212643b78a56820b0ddc0c2833e81bf37241f58376819300fc0f985bd010e016c0a396dd1a5604d40a581410f4e037c05f832d034a22546678a15153e227c06440dfa5425b7469587ea817f00fc0f985bd254205045908531050e18a454b4067ad16223412e4017820a00f406f80171c423a2c72a80471cfe149c08640179d16005c7418459242e39fa00bc067008a005ca9680950276029a033c06714ce3912033c0671c6e037c05f8e8b020a00f472a868d242e0acc73f86af021b116474085d31d05019e1238d5f00a639fc0338e44817f041405f80e6820b0434082800d1caa078c98c8e7f2d4e3a2c71084631d0e59a41958040821b12fc06f4105835a0954737810906460102079c0cb0151037e0238e7f1d0a117c74540bf817e086c9508e7f1caa104c03382a91c89019e745826708c63a1c22c8067042a3a0a05fc03d1c4208d472a405191ca00340d688e502de0204028844714fa0f240ff8019027a0482028c0810ef6593402889a7246101460b780812c9a02fc39594b1195a0b6c47280c7001a1dec9b680510fce037c08286350bda03cc00e8fdf01265cb2082c77b017e020447280c702de0b6c39594b1001a4db4b2680510fce037c35984eb013a003400f8677020903ee6d1832b0391037e35994b1195a003400f967711c6131c935812101e61a52028c6b3195a527c07980df0ce6014435140dfa64e) (q (ReplayFast.packedGroup 6 0x1ec0f1800d0b82478c24b82c9040e010c1258e35001e058c5bd814c8087010c001881d013603a4086813d02d901ee0f1800d23c606c40db80c1017a01ec4a884f90086078464c825b239608140ec407b801e078c0068315003a128c12880bf00f503469d1801a811f5a54256808e8067071c0e78032819337fc1068eea811301ec04440ad95921732052c4b32ded027e0ba819f0b4d023e25789e0811b0c841918ebe811302b400d407584ba00141314069813e01a4512801d006e01a4514837700ea02245158081018e09343838a6513ad022601b80c900d30b94046808913d22c4401b8069003a2364a35408d962227a401b80690102023c00e84af08a101d604682d3011a0b9403a8081014903263608a2880eb02341728add013e01d4052c03714521b045154075811a00dc514836506ee0e7c0f183c114321dc4ad381c702a61fe4423807519ba49c45124075806e28a42968a21144a01d4ad985aa813f0b4c046408f94fe0b5c4e9408d86ee00dc034801d0d8202243bd80c720f9022658b82d713f901d612696250c2a122c39d4037811a0ddc01b80890df203ac04681e302960074047852b013e33cc13882a700fe29c41888da500e9023e04680bb011e02043628cb6811f023405d801d006e02240a586f901d6050c0478427014a040c2198a8911ae1314346853b03f9023e00e80e71a7608ac29d808e8113022401b86f9011a0db409b852f012e052400e8cf3021e5972044c037011a022421380a5028600dc0a586f901d60234298852f0176007467992e8811300dc0a580eb0df2304c046808911f602ec0a184fd044502261b68037811a032401b808d0111032629782bc812f0314044c52f01d633cc25d815480ff01fc044403781a2023401b941f03c610b499880c9196e1de429785310976475400e9689012e34ac95093050bde18044d181c32101025e16782692442025a064c531011a0322068c08d010232dc29880c98d8a02ea01bc037011a195a01bc08d01a200dc65b830f008e032201bc08d03c600dc49340d181a20aac0f140d1811a078c0d682dd2d4e143c4dc91cb1a8a1b4c021820f03c10326996808d15ee007425b91d504620b043308426814b0bac4e9408f80ea0c5c46b408d80321df401392311686007404682d305ca123450e408d88c2009a044c2a906ee09cc213803d0d1a04048b896692dc101fe00b8241007901ee013830e80c3040c02040338396277a018c0ab001207fa009c127097e307400e801b136a10c4100400980620274004818108d2004c019848b073e0d54030885b05a101860098009006200cc047809d0326000c05180a1020a21fc239804713e900ce01880130d42009c00681e30556007404e84a1265a0b2a018c013001202040c9800300624ca40f1837705564cb40648cb723aa348c2b981ef05ca0b9a018c009006202043bf86f700630dbc004803101460efc0098193006612fc1b482fd0f76172c2de807b0d0648041454033801200c415682ab002602040018033011a12ea019d525135e1b04a2240318426004e00981270d42122c84180150026049c023800903021a841aa8d41158a027200ac07101e60dc2009c009008e064c0c086f908b6038409180a508fd002602380d101560ab40198089006204cc00a825f0026024c65694b100c2002403f40d1812602ac15680130669022605582ad0026005422081330066097c049817d04360a34b26818d0756351c446853b03a60cf428987b91042197c6548317124a425200ac0130066003409340098562593499680ab051a0ab404980330436004c004845f09760052004c44102fa3e1c8298e5703a6193c3dc87cf04da0024815407fa4ea2d2a030c21b01560a348648f951e121a4a009c0ab00260f0402880470066024c1568cad06d20bec25f901e802701fc161803b0026011c019809301560ab4b268cad0796018467b808904be0a4c528866f01720072044c293001a0224273851111d2182ca1c901e81130a4c2e5844d13e901861e582c3007600cc05582ad2c9a32b4a5880610b1e0344142808904bd03461c48d0f125e172c277932d0c5902261b482ff0df2530a030c3cb008e00cc049964d195a018473d82f50d72022428888e9265a182a030c3cb071232b442e82c30076011c019809301560ab41428d0f125e172c40485110aa62944030832b114901fe161803b008e00cc04980ab055a593465694b106d20dbc1e596d301a20034af588312d520a1403f957d05fe0c9c277407f801a0a4c1ce8a5103624cbc20480b900fd0346656964d00665b4c1e5836f06d2011c044808da65a0162044d1d509760a2c24f85cb24d60bfc1494083a65e50e202cc8810d82470a019c04700aa00cc04980ab055a5934656805900a20f041bb932d0df212dc06d8301203d016602a8c8b01560ab402a80890066016402a869900321a6c041964d06e20f2c47b8cf680b304cc37c8027003a116c6668461046615bc100805924b1022602a80832962524c64580512da5015601980832c9a0e7c02a8af70ab224541654055808e0154099809301560ab46884055803a00ce099809301560ab4146803300aa02240d5804702fa074c046841f1b4626144438ca6811b00cc05580550112024c156804701060e7c046855907a2174c25f805100322dac48a8cb4811b) (ReplayFast.packedGroup 6 0x9e023805106f600340248057004e0024065937513a2174c0258d4c804f012402b804b0092015c1aa800901e60dec00c8051004e00344f1865f193a27440b8872715ce095c30b8ae880e70dac09d802480af0dac012813b06d6009415680450552014400695eb014e528c048839b159e15aa024c37b00325aa400680cb013a012402b8c9b0096002405380450f2d015e024804b001a57ac028837b00325aa434f80cb013a0124021846f00ae011414d825e80af0024053809123c22b3c5918d011a4d01261bd809d01960064b548051001a57ac02b836b004a299c02281e9265a01cc23794b50c222aa402480c3140e0bdc4ad845d0142163a039c36b008a009400680211936059c053406b843247349c14027801a03cc0138355009e0dbc1b48051001200f46ca8a592b5e57a41f94027801a00ac02b80f300d6452c7588047232207ac217802729c646bc22b91bb0832412a035c0f30056015c006834500e601e4010806b06d6079c0b394a280f3538c1bd4073805610fa035c025015600e41b540498cf6197201ac0fd02e500b604a94e0803f00d404d839f0df20124298836f0296050c075801f006e00b4081865e809300d437c86f106aa1de4298852f06de0db401b80492a1a339407b83d92cb9012604d87791a82012439583cd0cee1d3a024c9f3245500d601a8bf5006a0b8ca8685590ef21bec3698aab003e14bc298808101360e7c016810300920d5c00582a102823e640104049803e026c1cf8531005a040c024806b25ee307c3ba8afb02ee2ddc0a983c1181501ae01b8043061a347404b88ac806b007c04080330a62026c1cf87790dda031c0168103097e03ac03585590e560f34334807300f20d5c044804305d60f0401a8895183e0ef4606408986ae18e408186ed0c2a14bc29892f70116023c04480c9009209444b9408f8a5e32844468683112a2f0460f804905b1022e0a0922104f901e604d85310a5e031c1cf802d003e040c25f80eb00d61cac04087790016050491088ed183a4202039c531005a040c30a852f006e114c039807906c2002c0a08bf31cd101ceb719135084d01ae3bc872f029e335438680bc805b035c2fd8072803f00b4040809b073e14bc0358037003a0dbc00f808f0682216cb168357157e12fc4ec83f1012501ae040809b073e2f9c96e848b0ab23354057808f013100b6040802d06b200cc040809b073e022c03587e30fe24d541ee8ae506aa0d842e38a8c8117277c01b82eb06de007c572406b8a6202044ef8ad101360f041cf877900d60d541ab836115822a3497e8ffd1556171c10286570e26023c5728261156501ae040852f15be14c404d83c115962b448428ac10db20db47fe8e4d018e01aa016c0810066026c1cf8779051a003c80183c70ab202fc56889df0a6214bc0168ad915be2b04368811706ae0f743fa87f9105e205c28d808b09822b849c48437094a119205fc0810ef20a3480185591ec102f601b809b0dda114c1e6811a813702f41b7809a817b133404d40af825a5aaa04dc037028a27cc093409395864cfc55d408783a2418a042c00303e901ee001809280db00dc53b405d8006051a027c0810023011c02e804f00960744001801108b612fc60e849f23ae0212008c05d0296012c60e84bf002233ec23181b9042d017602e804f86de03ac01b86f9009e0f4202ed50d009e052c025800300da323c02e806480db013c025800303262a6202ec14b155e34b49d2805d00b20a9c57b4065832e10ca027c4bf0097012c0c9804f0032013c1fa809c809f04dc027809d0096230423b805f85121a82027c04f2a1a012a027c04f06e20034079814b000629c2027c369023e027402581d111822694062806905124dd403d404b8006021c004821f139601440ad8161009e026c1b682890096028c0ac809d1bae02bc00a806d00be4c94023802900ca02e2036c0870012087c00189cb009e026c0e8836d0512014402580a3013a056c6eb80af0cee0564969806d09120f641248533017a037467e85bd130102f62e58cfc80db021c004821f0006272c027809b06da0a24028804b014602740ad8dd7015e0574237806c815f19dc0ad8def022a59ec9928c7d23ad026e04d86f92105026e027837080db052c036404f8012087c0ad800300a24b4c4e5808706aa0034079836906de265402582fb0146011c1bd907d009e0d442458765013634845fe87552701026e2ca885a810f000c0e8815f010b00240ca404b80960e7c11b821e809700240a5803d0086005c025807b8d42005624580190029012e2188047215d010e00781e3092e010c1b7805d001a093403d804b010a009414280ed008e14b44468797003902160218003025d01ee004804280bb084c021404b8296010e021805d092e078c03a804b036651ec00e84bf01d60d22025c1e300ba125ca3d800f062a010c320804b171601ea025c05d03c6190424b947b001e0c54021804b139e01ee25f95c480bb026c0f18043010e026c00781e300f607dc5bd80432c4e2e2c1e7801d010a01740238dd8810b02140f1409b801e026c040835903e2003c5db84a708a1026e0d386c1176d01ee02181e323c601ec043c039010b02bc132407b83c6010c03d8265010a021a03dc0af23c5010e0f1800d092e478c03d85c11c6a0b2412582070086026c17081108137))) (q (ReplayFast.packedGroup 6 0x4cc4105806b0e3a14c4201968e809b1c7401780418082013400c404180561b1429884fa805701bc0154031806201045e88a1900c62f32020c04117a6286400f8bc8808328645e6805909c100ae0018c088003012403e803b127a2504020802b09f6020455b857109661dcc2838001053900ae015807b17be01e455b83c50b0e013a03cc3b1008216a401d406f8092000c031801a809328a401c8363009224144eb4049800602045154003839e000c514803911b2247a001c00300821382015c00f16e1000e03c807f039a01ec001802b0092020ca98884b0ff601bc20b8cae80df000c0e8811f132a583a024c02b06aa01da015c07b0092000c0e881cd00f60214015811f2c1e01bc4ca805b016251ac2579322810b01ec1af861701e5020e058895100de029203cc2eb0e3a0cbc03c96ca80ff01fc3608ab680ff063c360804080fb086c03dc069003101e61d9801a80bf0c8402f4073896e47441674071804201b619188d680cb0ec466883230c05018e1b180768003027c05980b5000203fc08c83fb004e0342030c1030ecd017e1918eca80a7003c029404f809e0212007c00f0031017606980cf137501560d48054801b003403f405b801a02a202cc00d051d015e00680d680ab00342134053801a0c52028c00d068101360068880809700341864045801a5762020c00d238500fe0068d48807b0034322403b801a301201cc00d144d00c60068bce805f00345ff402d801a2ad2015c00d178500a600684b8803700346034017801a2fe2009c2af000f006400684bf000e0204656801700d20ab402282a929621864a51801300b5005e00382a9008a294c52a401381020c0c006834107520a3a003c019008e00ac00384e9008a0ab408480130082006c24582272946005c002813a802f122c552824704a600f43458017268a00c4014802f019a17644c3401b803614c4003401b80260064023802b03d2001c156801b06d2001415f852d003a11247d2401b803200ac00382a9008a0ab40168247003600ec1998cad1861006e016802b04a6011455282470032011c00384e90552006c01d402d801a00b40098019008e0aa41568109007200fc3308c23146e0254a708058807f00348b6911f06b600144a88082807300340168013008e001c02282ad007e308c3308333055a01140038047002600fc08480412946059418490fe805b004c0238007008a0ab4016803900fa00fe51b86db0b06528a01cc00d005a00640158007008a0ab4123833307062202016c02b005a091c01c402d801a004c00c8047055a220403e802d146d00e60098019008e00ac156803f04a600e201fc03f00fa28da01fc00d012a1bfc4404039801a0064023800709d20aa40228aa51102006e996801a80631f1c0c8902e803700348ea84bb24d6006c3a189b5032235a2009c01900260ecc1d0800d147e0bac61b401380620064023802b03d20aa4156930b072a057c01c93bf2c7a030c01d8005001a18cc009403b801a0162018c00d0032011415680a7159e251c575402b808e006415482ad035a04240028069265a007425b8064800f00340038126802300343054007800e003403686c30175001e0158011008a001c1238383001a102a003c00d000a0ab400882a902124b644a880070c1600fca368030800f004415482ad0e6e1d2c0238a6d000d00ae006801105520ab40848037013600ac2c8836f03d20014200801d2616254425f852f007e2b3c40a888d0c1d004602280a1002200dc082836f000a13e201cc39501de4efc10480c280230204084801d000a00440434031801a2bac0308340800f00341548019000e035c3058031265a3c12003c02b055a001c154810911d202b434e86c3023900c6006802b055a001c06b860b006204a44cd831905d6298a018c00d0c16035c2418d3310ee02c49be855e805700341568007021200ac67280312b3201340f280d706aa298c3ba89bb016202dc69984fa80630034672802b055a001c1548109003a00140188967015a0dbc29789510c160de47d24031801a00741568007055204ac0188881097e04fa018c00d265a205425c80628057003460e4027801a12fa012c00d061d00660068126802b0f1404d400d801a005401d88c9014e00540258038802b00940048027002a009400c8288804f009c01280150df2017a014c45f204d009e0048024802b0094015800d00aa1a8402380190916050c1aa8051002a00c42968027005100c616385930a6602e4481851f11d2055a015c04b004900a64e8802919e601a2013c89f1b2a363452c4025801a009c1ba92d90056011c0908567001a009c1ba804702424c9496c802b004a1a849ba848b296201c4108402b801a038c0e887d7020d009e33c8e9b07fe00940068951265e014c7364025801a01a433c8e9b004a59bc012800d00d219e474d937f001a078c034895104f24cba012c00d00d219e474d81e301460172006c00d006200e4039400d801a009c1568024804f00c4015836a801b00c4006836b00762a1a006c0cb000a011401282a9004e4e8c028800d2bd6029c048839b058e164c5678902806300c4022804b0585012602780f28063012c01380510b260dec01393a3019600c403d800900a2003404e82c7017211bc1924027804e0424024807b06d50126279802781be009a018c04b0061) (q (ReplayFast.packedGroup 5 0x52c000c375001e0024950801900960014001803d00e2000415380d501f20032007c375008e000c004803d001e167c00a805500bd003e0018009007a5b5c06a801680130dd40038027001e004400e8009007e1112008c00912fd003e0138047059e39b400e800f07ce10bc046801a801f0094023800f004e006400e814b0055003e023826500ea00640138023003a0d24033853b0a5a00ec02b400b806200a2001c003006e0062001c05b06de0dd4007800b0a6214bc01080470032000c002824b25b22544998801106522734153801f008a36d427e9237207d00460198a39008a040c0204003808e0064085800300e6004c008825100610086297800f00ea22340758017806a0014010400f805a003c092801704960dd4018800512a214bc00f84b700660c74210402d801e005c125933100320d5c0164017801e049403a800506ea14bc446806c801f003c00b80130a5e042a00bc025001f099411e82650a5e019c0074013808e0dd40094015802a005c218801a8027133c01c400d801a004a025c2b100d1000e00182ec8093000c1d5404585622062020c2b100a1000657b80008077000c5fd4039800653d201ac003136100ce67980008063507c000402f80064682016c2b10095004615880108057000c4e34023800653e200fc8150001006e0018faa802f000c7db40159c3e000e1ba848506ea0024001400f804e0d22001c321035d00060078003180200040154003801e00541b1800300ee0122001c003002e0d8c019801500fa289449a8931008a2acc3c687f90f421dd4255805d02a21e343fc87a10f5e0ec43ba84ab006a017200bc363002a1dd400b95a70ff2211c4aa80450031005e4eb80510c2e2aca001c00f000602040158c028007003c0018d1a801f005c00780810081003e00b801b001e093c00f80230ae62ae2011c0170aea007e00b801b001e093c00a805b095a073cb2f884b0ff600b400f8a2b14465cc40118a16803f003c00b80150036093cad69338801f016c00b8015001e27fc1ac801f2cc22dca016c01b049e005400b805b095a56b499c8a2b00ca275a00dc015002e016c25687750062010404d8779003e0e7c4eb815300c213ec3f38a230226599c2b0883f286a1fa4184923e802f289400a82eb0031005601c8053009a006c017877700b213ec01d8015013606f4016839f0776005a01dc053009a006c0178777007200ec1cf83c1078a00c4344802c8077013400d805909f601ec01d802d0b0e013c079403b807600bc01c807b07625b340794059809a006c017803900f6016401695a30076007c0794059809a020400d40238db201ec1b48023057e) (ReplayFast.packedGroup 1 0x2010c00c400180b6001c1ba8005008e00040018009007a00bc015804910e649bc025800a800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36872 : (runProg 6 (evenMask 217) (s36872,get4 s36872 0) p36872).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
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
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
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
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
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
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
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
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h26 h32 h38 h58 h70 h72 h76 h88 h90 h96 h100 h102 h108 h112 h118 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s36872 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R Z7305 u118 118),(R u1 Z3 1)⟩,⟨Z940,(R Z4786 u72 72),Z940,Z940⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5504 u112 112),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2621 113),Z6735,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3863,Z7454,(R Z167 u12 12)⟩,⟨Z1065,Z5060,Z1065,Z1065⟩,⟨Z2024,(R Z5871 u112 112),Z2024,Z2024⟩,⟨(R u127 Z2850 127),Z6830,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u26 Z476 26),Z4246,Z7588,(R u26 Z476 26)⟩,⟨(R Z1286 u90 90),Z5205,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 Z2164 108),Z6200,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u63 Z3127 63),Z7098,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u70 Z705 70),(R Z4582 u100 100),Z7745,(R u70 Z705 70)⟩,⟨(R Z1469 u31 31),(R Z5359 u112 112),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2380,Z6452,Z2380,Z2380⟩,⟨Z3317,(R Z7202 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3697,Z7336,(R u65 Z27 65)⟩,⟨Z973,(R Z4807 u72 72),Z973,Z973⟩,⟨Z1819,(R Z5648 u112 112),Z1819,Z1819⟩,⟨Z2666,Z6753,Z2666,Z2666⟩⟩,⟨⟨(R u70 Z281 70),(R Z3984 u72 72),(R Z7503 u88 88),(R u70 Z281 70)⟩,⟨Z1094,Z5082,Z1094,Z1094⟩,⟨(R u38 Z2041 38),Z5994,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z6854 u118 118),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4320,Z7643,(R u79 (R u76 Z545 76) 79)⟩,⟨(R u58 (R u26 Z1303 26) 58),Z5245,(R u58 (R u26 Z1303 26) 58),(R u58 (R u26 Z1303 26) 58)⟩,⟨(R u108 Z2218 108),Z6252,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u58 Z3194 58),Z7120,(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4660 u112 112),(R Z7794 u118 118),(R u15 Z735 15)⟩,⟨(R u32 (R u26 Z1501 26) 32),Z5401,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6498,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3397,Z7220,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,Z7377,(R u65 Z65 65)⟩,⟨Z989,(R (R Z4860 u72 72) u100 100),Z989,Z989⟩,⟨Z1897,(R Z5765 u100 100),Z1897,Z1897⟩,⟨(R Z2696 u100 100),Z6776,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4034 u72 72) u112 112),(R Z7524 u88 88),(R u79 Z343 79)⟩,⟨Z1174,(R Z5123 u112 112),Z1174,Z1174⟩,⟨Z2083,Z6118,Z2083,Z2083⟩,⟨(R u58 (R u26 Z2978 26) 58),Z7044,(R u58 (R u26 Z2978 26) 58),(R u58 (R u26 Z2978 26) 58)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4363,Z7669,(R u108 (R u76 Z606 76) 108)⟩,⟨Z1371,Z5290,Z1371,Z1371⟩,⟨Z2327,(R Z6344 u118 118),Z2327,Z2327⟩,⟨(R u63 Z3238 63),Z7142,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4712 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1535,(R Z5439 u112 112),Z1535,Z1535⟩,⟨(R u113 Z2529 113),Z6556,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3496,Z7241,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3810,(R Z7421 u118 118),(R u65 Z118 65)⟩,⟨Z1020,(R Z4887 u72 72),Z1020,Z1020⟩,⟨(R u38 Z1938 38),(R Z5788 u100 100),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u38 Z2767 38),(R Z6802 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u1 Z421 1),Z4194,(R Z7549 u88 88),(R u1 Z421 1)⟩,⟨(R u32 Z1197 32),(R Z5183 u112 112),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2131,(R Z6162 u118 118),Z2131,Z2131⟩,⟨(R u127 Z3062 127),Z7072,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4482,Z7705,(R u79 Z648 79)⟩,⟨(R u32 (R u26 Z1405 26) 32),Z5314,(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨Z2352,(R Z6390 u88 88),Z2352,Z2352⟩,⟨(R u127 Z3261 127),Z7176,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4765 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5472 u100 100),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u58 (R u49 Z2546 49) 58),Z6640,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨Z3547,(R Z7263 u118 118),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3642,(R Z7310 u88 88),(R u1 Z8 1)⟩,⟨Z950,(R Z4792 u72 72),Z950,Z950⟩,⟨Z1765,Z5508,Z1765,Z1765⟩,⟨(R u113 Z2632 113),Z6739,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z194,Z3874,(R Z7472 u118 118),Z194⟩,⟨Z1074,Z5066,Z1074,Z1074⟩,⟨Z2029,Z5960,Z2029,Z2029⟩,⟨Z2866,Z6836,Z2866,Z2866⟩⟩,⟨⟨(R u76 Z489 76),Z4256,Z7602,(R u76 Z489 76)⟩,⟨(R u26 Z1291 26),Z5210,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u108 Z2173 108),Z6210,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3151 127),(R Z7105 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u70 Z711 70),Z4628,(R Z7752 u118 118),(R u70 Z711 70)⟩,⟨Z1479,(R Z5375 u100 100),Z1479,Z1479⟩,⟨(R (R Z2395 u102 102) u112 112),Z6460,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3324,(R Z7206 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3706,Z7345,(R u65 Z32 65)⟩,⟨Z977,(R Z4811 u72 72),Z977,Z977⟩,⟨Z1825,(R Z5669 u100 100),Z1825,Z1825⟩,⟨Z2671,Z6757,Z2671,Z2671⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),(R Z3992 u72 72),(R Z7508 u88 88),(R (R (R u70 Z296 70) u72 72) u102 102)⟩,⟨(R u70 Z1108 70),Z5086,(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨(R u38 Z2045 38),Z6014,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2912,Z6866,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z556 79),Z4344,Z7648,(R u79 Z556 79)⟩,⟨(R u58 (R u26 Z1307 26) 58),Z5255,(R u58 (R u26 Z1307 26) 58),(R u58 (R u26 Z1307 26) 58)⟩,⟨Z2241,Z6272,Z2241,Z2241⟩,⟨Z3201,Z7125,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z744 79),Z4676,(R Z7801 u118 118),(R u79 Z744 79)⟩,⟨(R u26 Z1506 26),Z5409,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2476 u44 44),Z6518,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3428,Z7227,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,Z7392,(R u65 Z69 65)⟩,⟨Z999,(R (R (R Z4864 u72 72) u100 100) u112 112),Z999,Z999⟩,⟨(R Z1919 u102 102),(R Z5771 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2700,Z6784,Z2700,Z2700⟩⟩,⟨⟨Z359,(R Z4042 u72 72),(R (R Z7529 u88 88) u118 118),Z359⟩,⟨(R Z1180 u88 88),Z5131,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2096,Z6126,Z2096,Z2096⟩,⟨Z3018,Z7049,Z3018,Z3018⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R Z4430 u100 100),(R Z7683 u118 118),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1382,Z5296,Z1382,Z1382⟩,⟨Z2331,(R Z6356 u88 88),Z2331,Z2331⟩,⟨(R u127 Z3249 127),Z7149,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4720 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5444 u100 100),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2533 113),(R Z6564 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3505,Z7248,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3826,(R Z7432 u118 118),(R u65 Z129 65)⟩,⟨Z1025,(R Z4892 u72 72),Z1025,Z1025⟩,⟨Z1978,Z5840,Z1978,Z1978⟩,⟨Z2806,Z6809,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z437 65),(R Z4214 u100 100),(R Z7561 u88 88),(R u65 Z437 65)⟩,⟨Z1201,(R Z5189 u112 112),Z1201,Z1201⟩,⟨Z2136,Z6174,Z2136,Z2136⟩,⟨(R u58 Z3086 58),(R Z7084 u88 88),(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨(R u79 Z659 79),Z4502,Z7714,(R u79 Z659 79)⟩,⟨(R u76 Z1428 76),Z5320,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u38 Z2357 38),Z6404,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3267 63),Z7184,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z903,(R Z4769 u72 72),Z903,Z903⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5488,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u58 (R u49 Z2550 49) 58),Z6662,(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,⟨Z3589,Z7269,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3654,(R (R Z7318 u88 88) u118 118),(R u65 Z19 65)⟩,⟨Z964,(R Z4796 u72 72),Z964,Z964⟩,⟨Z1789,(R Z5614 u100 100),Z1789,Z1789⟩,⟨(R u113 Z2636 113),Z6744,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3881,(R Z7491 u88 88),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1078,Z5071,Z1078,Z1078⟩,⟨(R u38 Z2033 38),(R Z5974 u88 88),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2875,Z6841,Z2875,Z2875⟩⟩,⟨⟨(R u76 Z500 76),(R Z4300 u112 112),Z7633,(R u76 Z500 76)⟩,⟨(R u58 (R u26 Z1295 26) 58),(R Z5218 u112 112),(R u58 (R u26 Z1295 26) 58),(R u58 (R u26 Z1295 26) 58)⟩,⟨(R Z2187 u122 122),(R Z6226 u118 118),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 Z3162 127),Z7110,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z716,Z4638,(R Z7766 u118 118),Z716⟩,⟨Z1491,(R Z5380 u100 100),Z1491,Z1491⟩,⟨(R Z2399 u102 102),Z6472,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3328,(R Z7211 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3721,Z7355,(R u1 Z38 1)⟩,⟨Z981,(R Z4832 u72 72),Z981,Z981⟩,⟨Z1834,Z5692,Z1834,Z1834⟩,⟨Z2680,(R Z6762 u118 118),Z2680,Z2680⟩⟩,⟨⟨Z300,(R Z4004 u72 72),(R Z7513 u88 88),Z300⟩,⟨Z1129,Z5095,Z1129,Z1129⟩,⟨Z2049,(R Z6024 u118 118),Z2049,Z2049⟩,⟨(R u113 Z2952 113),(R Z6881 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z4353 u112 112),Z7654,(R u108 (R u76 Z595 76) 108)⟩,⟨Z1355,(R Z5272 u100 100),Z1355,Z1355⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6298,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R (R Z3225 u118 118) u122 122),Z7130,(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z748 79),Z4688,Z7820,(R u79 Z748 79)⟩,⟨(R u32 (R u26 Z1512 26) 32),(R Z5414 u112 112),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u49 Z2509 49),(R Z6528 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3458,Z7231,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3771,(R Z7400 u88 88),(R u1 Z89 1)⟩,⟨Z1006,(R Z4876 u72 72),Z1006,Z1006⟩,⟨(R u38 Z1925 38),(R Z5776 u100 100),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2719 49),(R Z6793 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z375 u6 6),Z4164,(R Z7536 u88 88),(R Z375 u6 6)⟩,⟨Z1186,(R (R Z5153 u100 100) u112 112),Z1186,Z1186⟩,⟨Z2110,Z6136,Z2110,Z2110⟩,⟨(R u63 Z3037 63),Z7057,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4454 u112 112),Z7690,(R u15 Z619 15)⟩,⟨Z1392,Z5305,Z1392,Z1392⟩,⟨Z2343,(R Z6368 u88 88),Z2343,Z2343⟩,⟨(R u127 Z3253 127),Z7155,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4732,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5452,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2537 113),Z6590,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3519,Z7253,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z147,Z3831,Z7441,Z147⟩,⟨Z1051,(R (R Z4898 u72 72) u112 112),Z1051,Z1051⟩,⟨Z2006,(R Z5849 u112 112),Z2006,Z2006⟩,⟨(R u63 Z2826 63),Z6819,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4232,Z7568,(R u65 Z447 65)⟩,⟨(R u26 Z1236 26),Z5195,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u58 Z2144 58),Z6184,(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R u108 Z3107 108),(R Z7088 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z690,(R Z4564 u100 100),(R Z7728 u118 118),Z690⟩,⟨(R (R Z1442 u90 90) u96 96),Z5325,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2361,Z6412,Z2361,Z2361⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7189,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z913,(R Z4777 u72 72),Z913,Z913⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5493,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2577 113),Z6692,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3614,Z7275,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,Z7332,(R u65 Z23 65)⟩,⟨Z969,(R Z4801 u72 72),Z969,Z969⟩,⟨(R Z1813 u100 100),Z5635,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2656,Z6749,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z233 65),Z3906,(R Z7498 u88 88),(R u65 Z233 65)⟩,⟨Z1085,Z5076,Z1085,Z1085⟩,⟨Z2037,Z5986,Z2037,Z2037⟩,⟨Z2891,(R Z6846 u118 118),Z2891,Z2891⟩⟩,⟨⟨(R Z536 u12 12),Z4304,Z7637,(R Z536 u12 12)⟩,⟨(R u26 Z1299 26),Z5235,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2210 u44 44),Z6244,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3166 127),Z7115,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4652,Z7779,(R u15 Z727 15)⟩,⟨Z1496,Z5394,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6486 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3357,Z7216,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3738,(R Z7360 u118 118),(R u1 Z45 1)⟩,⟨Z985,(R Z4837 u72 72),Z985,Z985⟩,⟨(R u38 Z1873 38),Z5707,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2688,Z6769,Z2688,Z2688⟩⟩,⟨⟨(R u15 Z309 15),(R Z4020 u72 72),(R Z7519 u88 88),(R u15 Z309 15)⟩,⟨(R Z1154 u31 31),Z5101,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),Z6108,(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u113 Z2958 113),Z7040,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z602 76),Z4358,Z7663,(R u76 Z602 76)⟩,⟨(R Z1364 u31 31),(R Z5276 u100 100),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2312,Z6310,Z2312,Z2312⟩,⟨(R (R Z3229 u118 118) u122 122),(R Z7135 u118 118),(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z752 79),Z4700,Z7837,(R u79 Z752 79)⟩,⟨(R u32 Z1516 32),Z5431,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2525 113),Z6544,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3488,(R Z7236 u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,(R Z7407 u88 88),(R u1 Z104 1)⟩,⟨Z1016,(R Z4882 u72 72),Z1016,Z1016⟩,⟨(R u38 Z1930 38),(R (R Z5784 u100 100) u112 112),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2744 113),(R Z6797 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z379 u6 6),Z4184,(R Z7542 u88 88),(R Z379 u6 6)⟩,⟨(R u32 Z1191 32),(R Z5174 u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2122,Z6146,Z2122,Z2122⟩,⟨(R u127 Z3051 127),(R Z7066 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4462,Z7698,(R u15 Z634 15)⟩,⟨(R u26 Z1396 26),(R Z5309 u112 112),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2348,(R Z6376 u88 88),Z2348,Z2348⟩,⟨(R u127 Z3257 127),Z7167,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4755 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u32 Z1623 32),(R Z5467 u100 100),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u49 Z2542 49),Z6616,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3528,Z7258,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z160,Z3854,Z7446,Z160⟩,⟨Z1058,(R Z4902 u72 72),Z1058,Z1058⟩,⟨Z2015,Z5867,Z2015,Z2015⟩,⟨(R u127 Z2841 127),Z6823,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z455,(R Z4239 u112 112),Z7581,Z455⟩,⟨Z1280,Z5201,Z1280,Z1280⟩,⟨Z2154,Z6192,Z2154,Z2154⟩,⟨(R u108 Z3117 108),(R (R Z7093 u88 88) u118 118),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z695 u6 6),(R (R Z4575 u100 100) u112 112),Z7738,(R Z695 u6 6)⟩,⟨Z1455,Z5349,Z1455,Z1455⟩,⟨(R u38 Z2365 38),Z6438,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3291 127),Z7193,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z922,(R Z4781 u72 72),Z922,Z922⟩,⟨Z1712,Z5500,Z1712,Z1712⟩,⟨(R u49 Z2597 49),(R Z6704 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3618,Z7287,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3637,(R Z7307 u88 88),(R u1 Z4 1)⟩,⟨Z941,(R Z4787 u72 72),Z941,Z941⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5505 u112 112),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2622 113),Z6736,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3864,Z7458,(R u76 Z175 76)⟩,⟨Z1070,Z5061,Z1070,Z1070⟩,⟨Z2025,Z5872,Z2025,Z2025⟩,⟨(R u127 Z2852 127),Z6831,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u26 Z478 26),Z4248,Z7590,(R u26 Z478 26)⟩,⟨Z1287,Z5206,Z1287,Z1287⟩,⟨(R u108 Z2166 108),Z6202,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3128 63),Z7100,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u70 Z706 70),(R Z4584 u100 100),(R Z7746 u118 118),(R u70 Z706 70)⟩,⟨(R Z1470 u31 31),Z5360,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2381,Z6454,Z2381,Z2381⟩,⟨Z3318,(R Z7203 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3701,Z7340,(R u65 Z28 65)⟩,⟨Z974,(R Z4808 u72 72),Z974,Z974⟩,⟨Z1821,Z5650,Z1821,Z1821⟩,⟨Z2667,Z6754,Z2667,Z2667⟩⟩,⟨⟨(R u70 Z290 70),(R Z3986 u72 72),(R Z7504 u88 88),(R u70 Z290 70)⟩,⟨(R Z1097 u6 6),Z5083,(R Z1097 u6 6),(R Z1097 u6 6)⟩,⟨(R u38 Z2042 38),Z5996,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6856,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4330 u100 100),Z7644,(R u79 Z550 79)⟩,⟨(R u58 (R u26 Z1304 26) 58),Z5246,(R u58 (R u26 Z1304 26) 58),(R u58 (R u26 Z1304 26) 58)⟩,⟨(R u108 Z2223 108),Z6256,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u58 Z3195 58),Z7121,(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4664,Z7797,(R (R u15 Z741 15) u31 31)⟩,⟨(R u32 Z1502 32),Z5402,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6500,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3399,Z7223,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3760,Z7379,(R u70 (R u65 Z66 65) 70)⟩,⟨Z990,(R (R Z4861 u72 72) u100 100),Z990,Z990⟩,⟨Z1911,(R Z5766 u100 100),Z1911,Z1911⟩,⟨(R Z2697 u100 100),(R Z6779 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4036 u72 72) u112 112),(R Z7525 u88 88),(R u79 Z344 79)⟩,⟨(R Z1176 u88 88),Z5124,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2084,Z6120,Z2084,Z2084⟩,⟨(R u58 (R u26 Z2981 26) 58),Z7045,(R u58 (R u26 Z2981 26) 58),(R u58 (R u26 Z2981 26) 58)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4364,Z7670,(R u108 (R u76 Z607 76) 108)⟩,⟨Z1375,Z5291,Z1375,Z1375⟩,⟨Z2328,(R Z6350 u88 88),Z2328,Z2328⟩,⟨(R u63 Z3241 63),(R Z7143 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z758,(R Z4714 u112 112),Z758,Z758⟩,⟨Z1536,Z5440,Z1536,Z1536⟩,⟨(R u113 Z2530 113),Z6558,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3498,Z7244,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,Z7423,(R u65 Z126 65)⟩,⟨(R Z1021 u88 88),(R Z4888 u72 72),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u38 Z1941 38),(R Z5819 u112 112),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u38 Z2769 38),(R Z6803 u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u1 Z424 1),Z4196,(R (R Z7550 u88 88) u118 118),(R u1 Z424 1)⟩,⟨Z1198,Z5186,Z1198,Z1198⟩,⟨Z2133,(R Z6164 u118 118),Z2133,Z2133⟩,⟨(R u127 Z3063 127),(R Z7080 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4488,Z7708,(R u79 Z656 79)⟩,⟨(R u32 (R u26 Z1407 26) 32),Z5315,(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨(R u38 Z2353 38),(R (R Z6394 u88 88) u118 118),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3263 127),Z7177,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z864,(R Z4766 u72 72),Z864,Z864⟩,⟨(R u32 (R Z1630 u31 31) 32),Z5481,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u49 Z2547 49),Z6642,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3572,Z7265,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3644,(R Z7313 u88 88),(R u1 Z9 1)⟩,⟨Z951,(R Z4793 u72 72),Z951,Z951⟩,⟨Z1770,(R Z5594 u112 112),Z1770,Z1770⟩,⟨(R u113 Z2633 113),Z6740,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3875,(R Z7486 u118 118),(R u1 Z212 1)⟩,⟨Z1075,Z5068,Z1075,Z1075⟩,⟨Z2030,Z5962,Z2030,Z2030⟩,⟨Z2871,(R Z6837 u118 118),Z2871,Z2871⟩⟩,⟨⟨Z492,Z4266,(R Z7610 u118 118),Z492⟩,⟨(R u58 (R u26 Z1292 26) 58),(R Z5212 u100 100),(R u58 (R u26 Z1292 26) 58),(R u58 (R u26 Z1292 26) 58)⟩,⟨(R u108 Z2175 108),Z6212,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3152 127),Z7107,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u70 Z712 70),Z4632,Z7755,(R u70 Z712 70)⟩,⟨Z1480,(R Z5376 u100 100),Z1480,Z1480⟩,⟨(R (R Z2396 u102 102) u112 112),Z6462,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3325,(R Z7207 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,Z7346,(R u65 Z34 65)⟩,⟨Z978,(R Z4812 u72 72),Z978,Z978⟩,⟨Z1828,(R Z5671 u100 100),Z1828,Z1828⟩,⟨Z2672,Z6758,Z2672,Z2672⟩⟩,⟨⟨(R (R (R u70 Z297 70) u72 72) u102 102),(R Z3998 u72 72),(R Z7509 u88 88),(R (R (R u70 Z297 70) u72 72) u102 102)⟩,⟨(R u70 Z1110 70),Z5087,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R u38 Z2046 38),Z6016,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u58 (R u49 Z2920 49) 58),(R Z6867 u118 118),(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨(R u79 Z557 79),Z4348,Z7649,(R u79 Z557 79)⟩,⟨(R u58 (R u26 Z1308 26) 58),Z5256,(R u58 (R u26 Z1308 26) 58),(R u58 (R u26 Z1308 26) 58)⟩,⟨(R u108 Z2271 108),Z6280,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3213,(R Z7126 u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z745 79),(R Z4680 u112 112),Z7812,(R u79 Z745 79)⟩,⟨(R u26 Z1507 26),Z5411,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2477 u44 44),Z6520,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3452,Z7228,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R Z7393 u118 118),(R u65 Z70 65)⟩,⟨Z1000,(R (R Z4865 u72 72) u100 100),Z1000,Z1000⟩,⟨(R Z1920 u102 102),(R Z5772 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2705 49),Z6786,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z360,(R Z4044 u72 72),(R Z7531 u88 88),Z360⟩,⟨Z1181,(R Z5134 u112 112),Z1181,Z1181⟩,⟨Z2104,Z6128,Z2104,Z2104⟩,⟨(R u63 Z3024 63),Z7050,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z4432 u100 100),(R Z7685 u118 118),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1388,Z5297,Z1388,Z1388⟩,⟨Z2338,(R Z6358 u88 88),Z2338,Z2338⟩,⟨(R u127 Z3250 127),(R Z7150 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4722,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5447,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2534 113),Z6580,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3506,Z7249,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3827,Z7434,(R u65 Z130 65)⟩,⟨Z1045,(R Z4893 u72 72),Z1045,Z1045⟩,⟨Z2001,Z5844,Z2001,Z2001⟩,⟨(R u63 Z2814 63),Z6815,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4216 u100 100),(R (R Z7562 u88 88) u118 118),(R u65 Z440 65)⟩,⟨(R u32 Z1202 32),Z5191,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2141,Z6176,Z2141,Z2141⟩,⟨(R Z3096 u44 44),(R Z7085 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z660 79),Z4508,Z7715,(R u79 Z660 79)⟩,⟨Z1429,Z5321,Z1429,Z1429⟩,⟨Z2358,Z6406,Z2358,Z2358⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7185,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z906,(R Z4772 u72 72),Z906,Z906⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5490 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2551 49),Z6664,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3591,(R Z7270 u118 118),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,Z7320,(R u65 Z20 65)⟩,⟨Z965,(R Z4797 u72 72),Z965,Z965⟩,⟨Z1791,(R Z5615 u100 100),Z1791,Z1791⟩,⟨Z2645,Z6745,Z2645,Z2645⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3882,(R Z7494 u88 88),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1080,Z5072,Z1080,Z1080⟩,⟨(R u38 Z2034 38),(R Z5976 u88 88),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2878,Z6842,Z2878,Z2878⟩⟩,⟨⟨(R Z510 u90 90),Z4301,Z7634,(R Z510 u90 90)⟩,⟨(R u26 Z1296 26),Z5219,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2189,(R Z6228 u118 118),Z2189,Z2189⟩,⟨(R u127 Z3163 127),Z7111,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u70 Z717 70),Z4640,Z7769,(R u70 Z717 70)⟩,⟨Z1492,(R Z5381 u100 100),Z1492,Z1492⟩,⟨(R (R Z2400 u102 102) u112 112),Z6478,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3335,(R Z7212 u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,Z7356,(R u1 Z39 1)⟩,⟨Z982,(R (R Z4834 u72 72) u112 112),Z982,Z982⟩,⟨Z1837,Z5701,Z1837,Z1837⟩,⟨Z2682,(R Z6765 u88 88),Z2682,Z2682⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4010 u72 72) u100 100),(R Z7514 u88 88),(R u15 Z302 15)⟩,⟨Z1130,(R Z5098 u112 112),Z1130,Z1130⟩,⟨Z2050,Z6102,Z2050,Z2050⟩,⟨(R u113 Z2953 113),Z7037,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4354 u112 112),Z7657,(R u76 Z599 76)⟩,⟨Z1356,(R (R Z5273 u100 100) u112 112),Z1356,Z1356⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z6302,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R Z3226 u122 122),Z7131,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u79 Z749 79),Z4692,Z7827,(R u79 Z749 79)⟩,⟨(R u32 (R u26 Z1513 26) 32),Z5415,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u49 Z2515 49),Z6536,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3460,Z7232,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3773,(R Z7401 u88 88),(R u1 Z90 1)⟩,⟨Z1010,(R (R Z4879 u72 72) u112 112),Z1010,Z1010⟩,⟨(R u38 Z1926 38),(R (R Z5779 u100 100) u112 112),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2738 113),(R Z6794 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z376 u6 6),Z4168,(R (R Z7537 u88 88) u118 118),(R Z376 u6 6)⟩,⟨(R u32 Z1187 32),(R Z5154 u100 100),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2115,Z6138,Z2115,Z2115⟩,⟨(R u127 Z3045 127),Z7058,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4456 u112 112),Z7693,(R u15 Z621 15)⟩,⟨Z1393,Z5306,Z1393,Z1393⟩,⟨Z2344,(R Z6370 u88 88),Z2344,Z2344⟩,⟨(R u127 Z3254 127),(R Z7156 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4751 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5453,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2538 113),(R Z6594 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3521,Z7254,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z148,Z3832,(R Z7442 u118 118),Z148⟩,⟨Z1052,(R (R Z4899 u72 72) u112 112),Z1052,Z1052⟩,⟨Z2007,Z5850,Z2007,Z2007⟩,⟨(R u127 Z2834 127),Z6820,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4236,Z7569,(R u65 Z449 65)⟩,⟨Z1273,Z5196,Z1273,Z1273⟩,⟨Z2145,Z6186,Z2145,Z2145⟩,⟨(R u108 Z3114 108),(R Z7089 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z692 u6 6),(R Z4568 u100 100),(R Z7730 u118 118),(R Z692 u6 6)⟩,⟨Z1447,Z5326,Z1447,Z1447⟩,⟨(R u38 Z2362 38),Z6414,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3272 63),Z7190,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z914 u90 90),(R Z4778 u72 72),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5495 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2593 u118 118) u122 122),(R Z6694 u118 118),(R (R Z2593 u118 118) u122 122),(R (R Z2593 u118 118) u122 122)⟩,⟨Z3615,(R Z7276 u118 118),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3683,Z7333,(R u65 Z24 65)⟩,⟨Z970,(R (R Z4803 u72 72) u100 100),Z970,Z970⟩,⟨(R Z1814 u100 100),Z5636,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2661,(R Z6750 u88 88),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z237 65),Z3922,(R (R Z7499 u88 88) u118 118),(R u65 Z237 65)⟩,⟨Z1087,(R Z5078 u100 100),Z1087,Z1087⟩,⟨Z2038,Z5988,Z2038,Z2038⟩,⟨Z2902,Z6849,Z2902,Z2902⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4306,Z7639,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u26 Z1300 26),(R Z5237 u100 100),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2212 u44 44),Z6246,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3175,(R Z7116 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z728 15),Z4656,(R Z7780 u118 118),(R u15 Z728 15)⟩,⟨Z1497,Z5398,Z1497,Z1497⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6488 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3359,Z7217,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3739,Z7363,(R u70 (R u65 Z62 65) 70)⟩,⟨Z986,(R (R Z4839 u72 72) u100 100),Z986,Z986⟩,⟨(R u38 Z1879 38),(R Z5761 u100 100),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2691,Z6770,Z2691,Z2691⟩⟩,⟨⟨(R u15 Z320 15),(R Z4024 u72 72),(R (R Z7520 u88 88) u118 118),(R u15 Z320 15)⟩,⟨Z1167,Z5119,Z1167,Z1167⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),Z6110,(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨(R Z2961 u122 122),Z7041,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u76 Z603 76),Z4360,Z7664,(R u76 Z603 76)⟩,⟨(R Z1366 u31 31),Z5285,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2318,Z6312,Z2318,Z2318⟩,⟨(R u63 Z3233 63),Z7137,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4704,(R Z7849 u118 118),(R u79 Z753 79)⟩,⟨(R u26 Z1517 26),(R Z5433 u100 100),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2526 113),Z6546,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3489,Z7238,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3795,(R Z7408 u88 88),(R u65 Z115 65)⟩,⟨(R Z1017 u88 88),(R Z4884 u72 72),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u38 Z1932 38),(R (R Z5785 u100 100) u112 112),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2745 113),(R Z6798 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z406,Z4188,(R (R Z7544 u88 88) u118 118),Z406⟩,⟨Z1192,Z5175,Z1192,Z1192⟩,⟨Z2125,Z6148,Z2125,Z2125⟩,⟨(R u127 Z3056 127),Z7069,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4464,Z7701,(R u79 Z645 79)⟩,⟨(R u26 Z1398 26),Z5310,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2349,(R Z6380 u88 88),Z2349,Z2349⟩,⟨(R u127 Z3258 127),(R Z7168 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4758 u72 72) u100 100),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u32 Z1624 32),(R (R Z5469 u100 100) u112 112),(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u58 (R u49 Z2543 49) 58),Z6618,(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,⟨Z3536,Z7259,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3858,Z7449,(R Z162 u12 12)⟩,⟨Z1059,(R Z4903 u72 72),Z1059,Z1059⟩,⟨Z2016,Z5868,Z2016,Z2016⟩,⟨(R u127 Z2846 127),Z6826,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z459,(R Z4240 u112 112),Z7584,Z459⟩,⟨(R Z1282 u90 90),Z5202,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u58 Z2155 58),Z6194,(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R Z3119 u122 122),Z7095,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z4576 u100 100) u112 112),(R Z7739 u118 118),(R u70 Z702 70)⟩,⟨Z1464,Z5350,Z1464,Z1464⟩,⟨(R u38 Z2366 38),(R Z6442 u118 118),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3292 127),Z7195,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z924,(R Z4782 u72 72),Z924,Z924⟩,⟨(R u38 Z1723 38),Z5501,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2598 49),Z6731,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3619,(R Z7288 u118 118),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3639,(R Z7308 u88 88),(R u1 Z6 1)⟩,⟨Z948,(R (R Z4789 u72 72) u100 100),Z948,Z948⟩,⟨(R (R Z1761 u100 100) u102 102),Z5506,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2623 113),Z6737,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3866,(R Z7459 u118 118),(R u76 Z181 76)⟩,⟨Z1071,(R Z5063 u100 100),Z1071,Z1071⟩,⟨Z2027,Z5883,Z2027,Z2027⟩,⟨Z2855,Z6832,Z2855,Z2855⟩⟩,⟨⟨(R Z481 u12 12),Z4252,Z7594,(R Z481 u12 12)⟩,⟨(R u26 Z1289 26),Z5207,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2167,Z6204,Z2167,Z2167⟩,⟨(R u63 Z3139 63),Z7101,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u70 Z708 70),(R Z4588 u100 100),Z7750,(R u70 Z708 70)⟩,⟨(R Z1471 u31 31),Z5362,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2384,Z6456,Z2384,Z2384⟩,⟨Z3319,(R Z7204 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3703,(R Z7341 u118 118),(R u65 Z29 65)⟩,⟨Z975,(R (R Z4809 u72 72) u112 112),Z975,Z975⟩,⟨Z1822,Z5652,Z1822,Z1822⟩,⟨Z2669,Z6755,Z2669,Z2669⟩⟩,⟨⟨(R (R u70 Z294 70) u72 72),(R Z3988 u72 72),(R Z7505 u88 88),(R (R u70 Z294 70) u72 72)⟩,⟨(R Z1100 u6 6),(R Z5084 u112 112),(R Z1100 u6 6),(R Z1100 u6 6)⟩,⟨(R u38 Z2043 38),Z6000,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R Z2910 u88 88),(R Z6861 u118 118),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4332 u100 100),Z7645,(R u79 Z551 79)⟩,⟨(R u26 Z1305 26),(R Z5248 u100 100),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u108 Z2224 108),Z6260,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u58 Z3196 58),Z7122,(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨(R u79 Z742 79),Z4668,Z7799,(R u79 Z742 79)⟩,⟨(R u32 Z1503 32),Z5405,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2469,Z6504,Z2469,Z2469⟩,⟨Z3412,Z7224,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3761,Z7380,(R u70 (R u65 Z67 65) 70)⟩,⟨Z995,(R (R Z4862 u72 72) u100 100),Z995,Z995⟩,⟨Z1912,(R Z5767 u100 100),Z1912,Z1912⟩,⟨(R Z2698 u100 100),Z6782,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4038 u72 72),(R Z7527 u88 88),(R u79 Z346 79)⟩,⟨(R Z1177 u88 88),Z5126,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2086,Z6122,Z2086,Z2086⟩,⟨(R u58 (R u26 Z2984 26) 58),Z7046,(R u58 (R u26 Z2984 26) 58),(R u58 (R u26 Z2984 26) 58)⟩⟩,⟨⟨(R u76 Z608 76),Z4366,(R Z7671 u118 118),(R u76 Z608 76)⟩,⟨Z1376,(R Z5294 u112 112),Z1376,Z1376⟩,⟨Z2329,(R Z6352 u88 88),Z2329,Z2329⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7145,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4716 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1546,Z5441,Z1546,Z1546⟩,⟨(R u113 Z2531 113),Z6560,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3500,Z7245,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,Z7424,(R u65 Z127 65)⟩,⟨(R Z1022 u88 88),(R (R Z4890 u72 72) u112 112),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u38 (R Z1946 u6 6) 38),Z5820,(R u38 (R Z1946 u6 6) 38),(R u38 (R Z1946 u6 6) 38)⟩,⟨(R u38 Z2773 38),(R (R Z6804 u88 88) u118 118),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u1 Z426 1),Z4204,(R Z7553 u88 88),(R u1 Z426 1)⟩,⟨(R u32 Z1199 32),(R Z5187 u112 112),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2134,Z6170,Z2134,Z2134⟩,⟨Z3068,(R Z7082 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z657 79),(R Z4498 u112 112),Z7709,(R u79 Z657 79)⟩,⟨(R u26 Z1409 26),(R Z5317 u100 100),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2355,(R (R Z6396 u88 88) u118 118),Z2355,Z2355⟩,⟨Z3264,Z7178,Z3264,Z3264⟩⟩,⟨⟨Z887,(R Z4767 u72 72),Z887,Z887⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z5484 u112 112),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u49 Z2548 49),(R Z6648 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3575,Z7266,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R Z7316 u88 88),(R u1 Z12 1)⟩,⟨Z952,(R Z4794 u72 72),Z952,Z952⟩,⟨Z1783,Z5595,Z1783,Z1783⟩,⟨(R u113 Z2634 113),Z6741,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3878,(R Z7489 u88 88),(R u1 Z213 1)⟩,⟨Z1076,(R Z5069 u112 112),Z1076,Z1076⟩,⟨(R u38 Z2031 38),Z5964,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2872,Z6839,Z2872,Z2872⟩⟩,⟨⟨(R u76 Z496 76),Z4288,(R Z7616 u118 118),(R u76 Z496 76)⟩,⟨(R u26 Z1293 26),Z5215,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u108 Z2177 108),Z6218,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3153 127),Z7108,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u70 Z714 70),(R Z4634 u112 112),Z7756,(R u70 Z714 70)⟩,⟨Z1481,(R (R Z5378 u100 100) u112 112),Z1481,Z1481⟩,⟨(R Z2397 u112 112),Z6464,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3326,(R Z7208 u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3718,Z7350,Z35⟩,⟨Z979,(R (R Z4828 u72 72) u100 100),Z979,Z979⟩,⟨Z1830,(R Z5689 u112 112),Z1830,Z1830⟩,⟨Z2673,Z6760,Z2673,Z2673⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),(R Z4000 u72 72),(R (R Z7510 u88 88) u118 118),(R (R u70 Z298 70) u102 102)⟩,⟨(R u70 Z1119 70),(R Z5092 u100 100),(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨Z2047,Z6018,Z2047,Z2047⟩,⟨(R u58 (R u49 Z2921 49) 58),Z6870,(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨(R u76 Z593 76),Z4350,(R Z7650 u118 118),(R u76 Z593 76)⟩,⟨Z1341,(R Z5269 u100 100),Z1341,Z1341⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6288 u118 118),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3219,Z7128,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z746 79),Z4682,(R Z7813 u118 118),(R u79 Z746 79)⟩,⟨Z1510,(R Z5412 u112 112),Z1510,Z1510⟩,⟨Z2478,Z6522,Z2478,Z2478⟩,⟨Z3455,Z7229,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,(R Z7395 u118 118),(R u65 Z71 65)⟩,⟨Z1004,(R (R Z4866 u72 72) u100 100),Z1004,Z1004⟩,⟨(R Z1922 u102 102),(R Z5773 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2706 49),Z6790,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z372,(R Z4046 u72 72),(R Z7532 u88 88),Z372⟩,⟨(R u32 Z1184 32),Z5135,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2107,Z6130,Z2107,Z2107⟩,⟨(R u63 Z3025 63),(R Z7051 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z612 76),Z4440,Z7688,(R u76 Z612 76)⟩,⟨Z1389,(R Z5303 u112 112),Z1389,Z1389⟩,⟨Z2339,(R Z6362 u88 88),Z2339,Z2339⟩,⟨(R u127 Z3251 127),Z7152,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4724,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1550 u96 96),(R Z5450 u112 112),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2535 113),Z6586,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3510,Z7250,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z139,Z3829,Z7436,Z139⟩,⟨Z1046,(R Z4896 u72 72),Z1046,Z1046⟩,⟨Z2002,Z5846,Z2002,Z2002⟩,⟨(R u63 Z2815 63),(R Z6816 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4224,(R (R Z7564 u88 88) u118 118),(R u65 Z441 65)⟩,⟨Z1205,Z5192,Z1205,Z1205⟩,⟨(R u58 Z2142 58),(R Z6178 u88 88),(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨(R u108 Z3105 108),(R Z7086 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z669,(R Z4558 u100 100),(R Z7716 u118 118),Z669⟩,⟨(R u76 Z1430 76),(R Z5323 u112 112),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u38 Z2359 38),Z6408,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3269 63),(R Z7186 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z4774 u72 72) u100 100),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5491,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2570 113),(R Z6668 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3593,Z7272,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,Z7329,(R u65 Z21 65)⟩,⟨Z966,(R Z4798 u72 72),Z966,Z966⟩,⟨Z1809,(R Z5628 u112 112),Z1809,Z1809⟩,⟨Z2647,(R Z6746 u118 118),Z2647,Z2647⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3884,(R Z7495 u88 88),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1081,Z5073,Z1081,Z1081⟩,⟨Z2035,Z5978,Z2035,Z2035⟩,⟨Z2883,Z6844,Z2883,Z2883⟩⟩,⟨⟨Z512,Z4302,Z7635,Z512⟩,⟨(R u58 (R u26 Z1297 26) 58),Z5220,(R u58 (R u26 Z1297 26) 58),(R u58 (R u26 Z1297 26) 58)⟩,⟨Z2204,(R Z6240 u88 88),Z2204,Z2204⟩,⟨(R u127 Z3164 127),Z7112,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z720,Z4644,Z7776,Z720⟩,⟨Z1494,Z5390,Z1494,Z1494⟩,⟨Z2401,Z6480,Z2401,Z2401⟩,⟨Z3351,(R (R Z7213 u88 88) u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,Z7358,(R u1 Z43 1)⟩,⟨Z983,(R Z4835 u72 72),Z983,Z983⟩,⟨(R Z1843 u44 44),(R Z5704 u112 112),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2684,Z6767,Z2684,Z2684⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4012 u72 72) u100 100),(R Z7515 u88 88),(R u15 Z305 15)⟩,⟨(R Z1150 u31 31),Z5099,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z6104,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2955 113),Z7038,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4355 u112 112),(R Z7658 u118 118),(R u108 (R u76 Z600 76) 108)⟩,⟨(R Z1362 u31 31),(R Z5274 u100 100),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2295,Z6306,Z2295,Z2295⟩,⟨(R Z3227 u118 118),Z7133,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4694 u112 112),(R Z7828 u118 118),(R u79 Z750 79)⟩,⟨(R u32 Z1514 32),Z5416,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2518 49),Z6538,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3463,Z7234,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,(R Z7402 u88 88),(R u1 Z91 1)⟩,⟨Z1011,(R Z4880 u72 72),Z1011,Z1011⟩,⟨(R u38 Z1927 38),(R Z5780 u100 100),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2739 113),(R Z6795 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z377 u6 6),Z4172,(R Z7539 u88 88),(R Z377 u6 6)⟩,⟨Z1188,(R Z5155 u100 100),Z1188,Z1188⟩,⟨Z2116,Z6140,Z2116,Z2116⟩,⟨(R u127 Z3049 127),Z7062,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4458,Z7694,(R u15 Z622 15)⟩,⟨Z1394,(R Z5307 u112 112),Z1394,Z1394⟩,⟨Z2345,(R Z6372 u88 88),Z2345,Z2345⟩,⟨(R u127 Z3255 127),Z7159,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4752 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5465 u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2540 113),(R Z6596 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3524,(R Z7255 u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z153,Z3847,Z7444,Z153⟩,⟨Z1053,(R (R Z4900 u72 72) u112 112),Z1053,Z1053⟩,⟨Z2009,Z5851,Z2009,Z2009⟩,⟨(R u127 Z2837 127),Z6821,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4237 u112 112),Z7571,(R u65 Z450 65)⟩,⟨Z1274,(R Z5198 u100 100),Z1274,Z1274⟩,⟨(R u58 Z2146 58),Z6188,(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨Z3115,(R Z7091 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R Z693 u6 6),(R Z4572 u100 100),Z7734,(R Z693 u6 6)⟩,⟨Z1452,(R Z5342 u100 100),Z1452,Z1452⟩,⟨(R u38 Z2363 38),Z6416,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7191,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R Z915 u90 90),(R Z4779 u72 72),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5496,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,(R Z6696 u118 118),Z2594,Z2594⟩,⟨Z3616,Z7279,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,Z7334,(R u65 Z25 65)⟩,⟨Z971,(R Z4805 u72 72),Z971,Z971⟩,⟨(R Z1815 u100 100),Z5640,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2664,Z6751,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z238 65),(R Z3980 u72 72),(R Z7501 u88 88),(R u65 Z238 65)⟩,⟨Z1089,Z5080,Z1089,Z1089⟩,⟨Z2039,Z5990,Z2039,Z2039⟩,⟨(R Z2906 u118 118),Z6852,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4308,Z7640,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u58 (R u26 Z1301 26) 58),Z5240,(R u58 (R u26 Z1301 26) 58),(R u58 (R u26 Z1301 26) 58)⟩,⟨(R Z2214 u44 44),Z6248,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3177,Z7118,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z731 15),(R Z4657 u112 112),Z7783,(R u15 Z731 15)⟩,⟨Z1499,(R Z5399 u112 112),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6494,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3392,Z7218,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,Z7370,(R u65 Z63 65)⟩,⟨Z987,(R Z4846 u72 72),Z987,Z987⟩,⟨(R u38 Z1880 38),(R Z5762 u100 100),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R Z2694 u100 100),Z6772,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4028 u72 72),(R Z7522 u88 88),(R u79 Z340 79)⟩,⟨Z1168,Z5120,Z1168,Z1168⟩,⟨(R (R (R Z2081 u72 72) u100 100) u112 112),(R Z6114 u88 88),(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112)⟩,⟨(R u58 (R u26 Z2972 26) 58),Z7042,(R u58 (R u26 Z2972 26) 58),(R u58 (R u26 Z2972 26) 58)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4361,(R Z7665 u118 118),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1369,(R Z5288 u112 112),Z1369,Z1369⟩,⟨Z2319,Z6338,Z2319,Z2319⟩,⟨(R u63 Z3234 63),Z7138,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4708,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u26 Z1519 26),Z5436,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2527 113),Z6548,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3491,Z7239,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R (R Z7409 u88 88) u118 118),(R u65 Z116 65)⟩,⟨(R Z1018 u88 88),(R (R Z4885 u72 72) u112 112),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u38 Z1935 38),(R Z5786 u100 100),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R Z2750 u118 118),(R Z6799 u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u1 Z414 1),Z4190,(R Z7546 u88 88),(R u1 Z414 1)⟩,⟨(R u32 Z1193 32),Z5177,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2128,Z6156,Z2128,Z2128⟩,⟨(R u127 Z3057 127),Z7070,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4468,Z7702,(R u79 Z646 79)⟩,⟨(R u32 Z1399 32),Z5311,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u38 Z2350 38),(R Z6386 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3259 127),(R Z7170 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4760 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u32 (R Z1627 u31 31) 32),(R Z5470 u100 100),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u49 Z2544 49),Z6620,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3538,Z7261,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z164,Z3860,Z7450,Z164⟩,⟨Z1063,Z5057,Z1063,Z1063⟩,⟨Z2019,(R Z5869 u112 112),Z2019,Z2019⟩,⟨(R u127 Z2847 127),(R Z6827 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u26 Z465 26),Z4242,Z7585,(R u26 Z465 26)⟩,⟨(R Z1283 u90 90),Z5203,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u58 Z2156 58),Z6196,(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨Z3124,Z7096,Z3124,Z3124⟩⟩,⟨⟨Z703,(R Z4578 u100 100),Z7741,Z703⟩,⟨Z1465,Z5351,Z1465,Z1465⟩,⟨Z2367,(R Z6444 u118 118),Z2367,Z2367⟩,⟨(R u127 Z3295 127),Z7199,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z935,(R Z4783 u72 72),Z935,Z935⟩,⟨Z1736,Z5502,Z1736,Z1736⟩,⟨(R u49 Z2609 49),Z6732,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3620,(R Z7290 u118 118),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3641,(R Z7309 u88 88),(R u1 Z7 1)⟩,⟨Z949,(R Z4791 u72 72),Z949,Z949⟩,⟨(R Z1762 u100 100),Z5507,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2624 113),Z6738,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3868,Z7470,(R (R Z190 u72 72) u100 100)⟩,⟨Z1072,Z5065,Z1072,Z1072⟩,⟨Z2028,Z5958,Z2028,Z2028⟩,⟨Z2859,Z6835,Z2859,Z2859⟩⟩,⟨⟨(R u76 Z486 76),Z4254,(R Z7595 u118 118),(R u76 Z486 76)⟩,⟨(R u26 Z1290 26),Z5209,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2171,Z6208,Z2171,Z2171⟩,⟨(R u63 Z3140 63),Z7104,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z710,Z4624,Z7751,Z710⟩,⟨Z1478,(R Z5374 u100 100),Z1478,Z1478⟩,⟨Z2393,Z6458,Z2393,Z2393⟩,⟨Z3320,(R Z7205 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3704,Z7343,(R u65 Z30 65)⟩,⟨Z976,(R Z4810 u72 72),Z976,Z976⟩,⟨Z1824,(R (R Z5668 u100 100) u112 112),Z1824,Z1824⟩,⟨Z2670,Z6756,Z2670,Z2670⟩⟩,⟨⟨(R (R (R u70 Z295 70) u72 72) u102 102),(R Z3990 u72 72),(R Z7506 u88 88),(R (R (R u70 Z295 70) u72 72) u102 102)⟩,⟨Z1107,Z5085,Z1107,Z1107⟩,⟨(R u38 Z2044 38),Z6004,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R Z2911 u88 88) u118 118),Z6865,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z555 79),Z4340,Z7646,(R u79 Z555 79)⟩,⟨(R u58 (R u26 Z1306 26) 58),(R Z5254 u112 112),(R u58 (R u26 Z1306 26) 58),(R u58 (R u26 Z1306 26) 58)⟩,⟨(R u108 Z2225 108),Z6264,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3197,Z7124,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z743 79),Z4672,Z7800,(R u79 Z743 79)⟩,⟨(R u32 Z1504 32),(R Z5408 u112 112),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2475 u44 44),Z6512,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3420,(R Z7225 u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3762,(R Z7381 u118 118),(R u70 (R u65 Z68 65) 70)⟩,⟨Z998,(R (R Z4863 u72 72) u100 100),Z998,Z998⟩,⟨(R Z1918 u102 102),(R (R Z5770 u100 100) u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2699 u100 100),Z6783,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4040 u72 72),(R Z7528 u88 88),(R Z349 u72 72)⟩,⟨(R Z1179 u88 88),(R Z5128 u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2089,Z6124,Z2089,Z2089⟩,⟨(R u58 Z2986 58),Z7047,(R u58 Z2986 58),(R u58 Z2986 58)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4368,Z7682,(R u108 (R u76 Z609 76) 108)⟩,⟨Z1381,Z5295,Z1381,Z1381⟩,⟨Z2330,(R Z6354 u88 88),Z2330,Z2330⟩,⟨(R u127 Z3248 127),Z7148,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4718 u112 112),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5442,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2532 113),(R Z6562 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3501,(R Z7246 u118 118),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,Z7426,(R u65 Z128 65)⟩,⟨Z1023,(R Z4891 u72 72),Z1023,Z1023⟩,⟨Z1977,(R Z5839 u112 112),Z1977,Z1977⟩,⟨Z2775,Z6808,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z434 65),Z4208,(R (R Z7555 u88 88) u118 118),(R u65 Z434 65)⟩,⟨(R u32 Z1200 32),(R Z5188 u112 112),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2135,Z6172,Z2135,Z2135⟩,⟨Z3071,(R Z7083 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z658 79),(R Z4500 u112 112),(R Z7710 u118 118),(R u79 Z658 79)⟩,⟨(R u32 Z1412 32),Z5319,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u38 Z2356 38),Z6402,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3266 63),Z7181,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z902,(R Z4768 u72 72),Z902,Z902⟩,⟨Z1659,Z5486,Z1659,Z1659⟩,⟨(R u58 (R u49 Z2549 49) 58),Z6660,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,⟨Z3578,Z7268,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R Z7317 u88 88),(R u1 Z18 1)⟩,⟨Z960,(R (R Z4795 u72 72) u112 112),Z960,Z960⟩,⟨Z1788,(R (R Z5613 u100 100) u112 112),Z1788,Z1788⟩,⟨(R u113 Z2635 113),Z6742,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3880,(R Z7490 u88 88),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1077,Z5070,Z1077,Z1077⟩,⟨(R u38 Z2032 38),Z5968,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2874,Z6840,Z2874,Z2874⟩⟩,⟨⟨(R u76 Z498 76),(R Z4298 u112 112),(R Z7630 u118 118),(R u76 Z498 76)⟩,⟨(R u26 Z1294 26),Z5217,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2180,Z6222,Z2180,Z2180⟩,⟨(R u127 Z3154 127),Z7109,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u70 Z715 70),(R Z4636 u112 112),Z7763,(R u70 Z715 70)⟩,⟨Z1482,(R Z5379 u100 100),Z1482,Z1482⟩,⟨(R (R Z2398 u102 102) u112 112),Z6470,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3327,(R Z7209 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R Z7351 u118 118),(R u1 Z37 1)⟩,⟨Z980,(R Z4830 u72 72),Z980,Z980⟩,⟨Z1831,Z5690,Z1831,Z1831⟩,⟨Z2678,Z6761,Z2678,Z2678⟩⟩,⟨⟨(R (R (R u70 Z299 70) u72 72) u102 102),(R Z4002 u72 72),(R Z7512 u88 88),(R (R (R u70 Z299 70) u72 72) u102 102)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5094,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2048,(R Z6022 u118 118),Z2048,Z2048⟩,⟨(R u49 Z2932 49),Z6878,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 Z594 76),Z4352,Z7653,(R u76 Z594 76)⟩,⟨Z1343,(R Z5270 u100 100),Z1343,Z1343⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6296 u88 88),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R (R Z3224 u118 118) u122 122),Z7129,(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z747 79),Z4684,(R Z7815 u118 118),(R u79 Z747 79)⟩,⟨(R u32 (R u26 Z1511 26) 32),(R Z5413 u112 112),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R Z2479 u44 44),(R Z6526 u118 118),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3456,Z7230,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3767,(R Z7399 u88 88),Z88⟩,⟨Z1005,(R (R Z4867 u72 72) u100 100),Z1005,Z1005⟩,⟨Z1923,(R (R Z5775 u100 100) u112 112),Z1923,Z1923⟩,⟨(R u49 Z2707 49),(R Z6791 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z374 u6 6),(R Z4152 u100 100),(R Z7533 u88 88),(R Z374 u6 6)⟩,⟨Z1185,Z5137,Z1185,Z1185⟩,⟨Z2108,Z6132,Z2108,Z2108⟩,⟨(R u63 Z3035 63),(R Z7054 u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z618,Z4452,Z7689,Z618⟩,⟨Z1390,Z5304,Z1390,Z1390⟩,⟨Z2342,(R Z6364 u88 88),Z2342,Z2342⟩,⟨(R u127 Z3252 127),Z7154,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4728,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5451,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2536 113),Z6588,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3517,Z7251,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3830,Z7437,Z141⟩,⟨Z1048,(R Z4897 u72 72),Z1048,Z1048⟩,⟨Z2004,(R Z5847 u112 112),Z2004,Z2004⟩,⟨(R u63 Z2821 63),Z6818,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4228,Z7567,(R u65 Z446 65)⟩,⟨Z1235,Z5193,Z1235,Z1235⟩,⟨Z2143,Z6182,Z2143,Z2143⟩,⟨Z3106,(R Z7087 u88 88),Z3106,Z3106⟩⟩,⟨⟨Z671,(R Z4560 u100 100),Z7727,Z671⟩,⟨(R u76 Z1440 76),Z5324,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2360,Z6410,Z2360,Z2360⟩,⟨(R u63 Z3270 63),(R Z7188 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z912 u90 90),(R Z4776 u72 72),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5492,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2571 113),Z6690,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3613,Z7274,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R Z7330 u118 118),(R u65 Z22 65)⟩,⟨Z967,(R Z4800 u72 72),Z967,Z967⟩,⟨(R Z1812 u100 100),(R Z5634 u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2655,Z6748,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z232 65),Z3885,(R Z7497 u88 88),(R u65 Z232 65)⟩,⟨Z1083,Z5075,Z1083,Z1083⟩,⟨Z2036,Z5982,Z2036,Z2036⟩,⟨Z2884,Z6845,Z2884,Z2884⟩⟩,⟨⟨(R u15 Z531 15),Z4303,Z7636,(R u15 Z531 15)⟩,⟨(R u58 (R u26 Z1298 26) 58),Z5221,(R u58 (R u26 Z1298 26) 58),(R u58 (R u26 Z1298 26) 58)⟩,⟨Z2205,Z6242,Z2205,Z2205⟩,⟨(R u127 Z3165 127),Z7114,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4648,Z7778,(R u15 Z726 15)⟩,⟨Z1495,(R Z5393 u112 112),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6482,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3352,Z7215,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,Z7359,(R u1 Z44 1)⟩,⟨Z984,(R Z4836 u72 72),Z984,Z984⟩,⟨Z1871,Z5706,Z1871,Z1871⟩,⟨Z2686,Z6768,Z2686,Z2686⟩⟩,⟨⟨(R u15 Z308 15),(R Z4018 u72 72),(R Z7518 u88 88),(R u15 Z308 15)⟩,⟨(R Z1153 u31 31),Z5100,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112),Z6106,(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2956 113),(R Z7039 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z4356 u112 112),Z7660,(R u108 (R u76 Z601 76) 108)⟩,⟨(R Z1363 u31 31),(R Z5275 u100 100),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2300,Z6308,Z2300,Z2300⟩,⟨(R (R Z3228 u118 118) u122 122),Z7134,(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4696 u112 112),(R Z7830 u118 118),(R u79 Z751 79)⟩,⟨(R u32 Z1515 32),Z5417,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2524 49),Z6540,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,Z7235,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3793,(R Z7404 u88 88),(R u1 Z92 1)⟩,⟨Z1012,(R Z4881 u72 72),Z1012,Z1012⟩,⟨(R u38 Z1929 38),(R (R Z5783 u100 100) u112 112),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2743 113),(R Z6796 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z378,(R Z4176 u112 112),(R Z7540 u88 88),Z378⟩,⟨(R u32 Z1190 32),(R Z5156 u100 100),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2121,Z6144,Z2121,Z2121⟩,⟨(R u127 Z3050 127),Z7065,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4460,(R Z7695 u118 118),(R u15 Z632 15)⟩,⟨(R u32 (R u26 Z1395 26) 32),(R Z5308 u112 112),(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨Z2347,(R Z6374 u88 88),Z2347,Z2347⟩,⟨(R u127 Z3256 127),Z7160,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4753 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u32 Z1617 32),(R Z5466 u100 100),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2541,Z6604,Z2541,Z2541⟩,⟨Z3525,Z7257,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z154,Z3848,Z7445,Z154⟩,⟨Z1057,(R Z4901 u72 72),Z1057,Z1057⟩,⟨Z2010,(R Z5865 u112 112),Z2010,Z2010⟩,⟨(R u127 Z2840 127),Z6822,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4238 u112 112),(R Z7576 u118 118),(R u65 Z452 65)⟩,⟨Z1277,Z5200,Z1277,Z1277⟩,⟨(R u58 Z2153 58),Z6190,(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨(R u108 Z3116 108),(R Z7092 u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z694,(R (R Z4573 u100 100) u112 112),Z7737,Z694⟩,⟨Z1453,(R Z5348 u112 112),Z1453,Z1453⟩,⟨Z2364,Z6434,Z2364,Z2364⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7192,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z917,(R (R Z4780 u72 72) u112 112),Z917,Z917⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5497,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2596 49),(R Z6702 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3617,(R Z7281 u118 118),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3686,Z7335,(R u65 Z26 65)⟩,⟨Z972,(R Z4806 u72 72),Z972,Z972⟩,⟨Z1817,(R Z5647 u112 112),Z1817,Z1817⟩,⟨Z2665,Z6752,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z239 65),(R Z3982 u72 72),(R Z7502 u88 88),(R u65 Z239 65)⟩,⟨Z1091,Z5081,Z1091,Z1091⟩,⟨Z2040,Z5992,Z2040,Z2040⟩,⟨(R (R Z2907 u88 88) u118 118),Z6853,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4318,(R Z7641 u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u26 Z1302 26),(R Z5243 u112 112),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u108 Z2217 108),Z6250,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3187,Z7119,Z3187,Z3187⟩⟩,⟨⟨(R u15 Z732 15),(R Z4659 u112 112),Z7791,(R u15 Z732 15)⟩,⟨Z1500,Z5400,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6496,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3395,Z7219,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R Z7375 u118 118),(R u65 Z64 65)⟩,⟨Z988,(R Z4848 u72 72),Z988,Z988⟩,⟨Z1886,(R (R Z5764 u100 100) u112 112),Z1886,Z1886⟩,⟨Z2695,Z6775,Z2695,Z2695⟩⟩,⟨⟨(R u79 Z341 79),(R Z4032 u72 72),(R Z7523 u88 88),(R u79 Z341 79)⟩,⟨Z1171,Z5121,Z1171,Z1171⟩,⟨(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112),(R Z6116 u88 88),(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112)⟩,⟨(R u58 Z2977 58),Z7043,(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨(R u76 Z605 76),Z4362,Z7667,(R u76 Z605 76)⟩,⟨Z1370,Z5289,Z1370,Z1370⟩,⟨Z2326,(R Z6342 u118 118),Z2326,Z2326⟩,⟨(R u63 Z3237 63),Z7141,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4710 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1534,Z5437,Z1534,Z1534⟩,⟨(R u113 Z2528 113),Z6554,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3495,Z7240,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,Z7411,(R u65 Z117 65)⟩,⟨(R Z1019 u88 88),(R Z4886 u72 72),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u38 Z1936 38),(R Z5787 u100 100),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u38 Z2761 38),(R Z6800 u88 88),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u1 Z415 1),Z4192,(R Z7548 u88 88),(R u1 Z415 1)⟩,⟨(R u32 Z1196 32),(R Z5179 u112 112),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2130,Z6158,Z2130,Z2130⟩,⟨(R u127 Z3061 127),Z7071,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4476 u100 100),(R Z7703 u118 118),(R u79 Z647 79)⟩,⟨(R u32 Z1401 32),Z5312,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2351,(R Z6388 u88 88),Z2351,Z2351⟩,⟨(R u127 Z3260 127),(R Z7174 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4764 u72 72) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u32 (R Z1628 u31 31) 32),(R Z5471 u100 100),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u49 Z2545 49),(R Z6624 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3542,Z7262,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3861,(R Z7451 u118 118),(R Z165 u12 12)⟩,⟨Z1064,Z5058,Z1064,Z1064⟩,⟨Z2022,(R Z5870 u112 112),Z2022,Z2022⟩,⟨(R u127 Z2849 127),Z6829,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z466,Z4244,(R Z7586 u118 118),Z466⟩,⟨(R Z1285 u90 90),(R Z5204 u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 Z2163 108),Z6198,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u63 Z3125 63),Z7097,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z704,(R Z4580 u100 100),Z7744,Z704⟩,⟨(R Z1468 u31 31),Z5356,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u38 Z2368 38),Z6450,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z7200 u118 118),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨Z938,(R Z4784 u72 72),Z938,Z938⟩,⟨Z1758,(R Z5503 u112 112),Z1758,Z1758⟩,⟨(R u49 Z2610 49),(R Z6734 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3632,Z7296,Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36872 ok36872)

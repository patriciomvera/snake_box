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
private def s25384 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080949679992307728) (lf 57349) (lf 57349)) (node (lf 1044936279962468488) (lf 1080983764853276758) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1712209) (lf 738671705970737172) (lf 1712209) (lf 1712209)) (node (lf 1007735) (lf 891820483057057840) (lf 1007735) (lf 1007735))) (node (node (lf 1400971) (lf 119852807929872) (lf 1400971) (lf 1400971)) (node (lf 3691405331) (lf 105014501474342) (lf 3691405331) (lf 3691405331)) (node (lf 8389369885) (lf 8560181044298291658772) (lf 8389369885) (lf 8389369885)) (node (lf 3522863) (lf 7748515317645549535288) (lf 3522863) (lf 3522863))) (node (node (lf 10134659209) (lf 783718699910938664) (lf 10134659209) (lf 10134659209)) (node (lf 11585104750433446215706) (lf 107764958199876) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 62129453998121) (lf 7305739405685070168100) (lf 62129453998121) (lf 62129453998121)) (node (lf 3228009) (lf 936856481880997956) (lf 3228009) (lf 3228009))) (node (node (lf 1466531) (lf 837765196256067630) (lf 1466531) (lf 1466531)) (node (lf 98531217821735768226848834) (lf 7305658325498614562824) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852679219) (lf 828753598149492774) (lf 7852679219) (lf 7852679219)) (lf 783720904101576748))) (node (node (node (lf 1335435) (lf 927836086473162768) (lf 1335435) (lf 1335435)) (node (lf 8633913991695749628042) (lf 945860934235734024) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020456222141603906) (lf 8560036929110215540756) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8658067577) (lf 990906273405468720) (lf 8658067577) (lf 8658067577))) (node (node (lf 1140973579) (lf 8043537106642709839900) (lf 1140973579) (lf 1140973579)) (node (lf 3422855189) (lf 120959097602096) (lf 3422855189) (lf 3422855189)) (node (lf 106994141370981130044981282) (lf 8560280123490093989908) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473729) (lf 8560226100085774745656) (lf 3473729) (lf 3473729))) (node (node (lf 10537361547) (lf 92364748783656) (lf 10537361547) (lf 10537361547)) (node (lf 8389107771) (lf 990906273606893648) (lf 8389107771) (lf 8389107771)) (node (lf 7315742795) (lf 7453367401470543560740) (lf 7315742795) (lf 7315742795)) (node (lf 3408249) (lf 8560235114981610897478) (lf 3408249) (lf 3408249))) (node (node (lf 88859811120682653817520134) (lf 95665565384750) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874309) (lf 7674647250169005228040) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121147447) (lf 91267250618406) (lf 8121147447) (lf 8121147447)) (lf 1080963977066709046))) (node (node (node (lf 1351813) (lf 837769590141796368) (lf 1351813) (lf 1351813)) (node (lf 12684992677) (lf 882786897200971796) (lf 12684992677) (lf 12684992677)) (node (lf 64327672045589) (lf 81371645476884) (lf 64327672045589) (lf 64327672045589)) (node (lf 3211529) (lf 7674692309255023198258) (lf 3211529) (lf 3211529))) (node (node (lf 10035389090458612408334) (lf 783712101901647900) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 31339772796967) (lf 882810542673657912) (lf 31339772796967) (lf 31339772796967)) (node (lf 1876069) (lf 6789167521225479897124) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 882808888842813500) (lf 3162443) (lf 3162443))) (node (node (lf 10537361557) (lf 783720898934194220) (lf 10537361557) (lf 10537361557)) (node (lf 139100905906333) (lf 12818743404) (lf 139100905906333) (lf 139100905906333)) (node (lf 7584211023) (lf 909817292467552292) (lf 7584211023) (lf 7584211023)) (node (lf 3441023) (lf 1044946172009840714) (lf 3441023) (lf 3441023))) (node (node (lf 22542605918217) (lf 1135009369000935482) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436432453) (lf 7674692286165279014920) (lf 5436432453) (lf 5436432453)) (node (lf 16980599027) (lf 7453367404769078444074) (lf 16980599027) (lf 16980599027)) (lf 138546787188771))) (node (node (node (lf 13355901063) (lf 113254932742160) (lf 13355901063) (lf 13355901063)) (node (lf 26941189365777) (lf 882810541331480612) (lf 26941189365777) (lf 26941189365777)) (node (lf 138003407855819) (lf 828743703081713684) (lf 138003407855819) (lf 138003407855819)) (node (lf 3178789) (lf 945853786067976242) (lf 3178789) (lf 3178789))) (node (node (lf 7748434236364146507923) (lf 9298140883638609985564) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 990896933999181884) (lf 1515577) (lf 1515577)) (node (lf 7047274567) (lf 945846087204601892) (lf 7047274567) (lf 7047274567)) (node (lf 3539287) (lf 1044938474891575356) (lf 3539287) (lf 3539287))) (node (node (lf 1269903) (lf 9298086849239174463532) (lf 1269903) (lf 1269903)) (node (lf 614467) (lf 6272631650169745866760) (lf 614467) (lf 614467)) (node (lf 70926084186161) (lf 801731996492890150) (lf 70926084186161) (lf 70926084186161)) (lf 10939727888)) (node (node (lf 57727649128457) (lf 8053768264) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929432590) (lf 891787500795248648) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 114852675792889672658419804) (lf 97864319909936) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 138551552344150)))) (node (node (node (node (lf 90119) (lf 837761893560287248) (lf 90119) (lf 90119)) (node (lf 90068884532267570048622626) (lf 860268901815189512) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 62127843434569) (lf 7231862348601457147924) (lf 62127843434569) (lf 62127843434569)) (node (lf 2105595) (lf 990899676335603760) (lf 2105595) (lf 2105595))) (node (node (lf 11476885643) (lf 1080983764853276688) (lf 11476885643) (lf 11476885643)) (node (lf 837769598262853778) (lf 860290894329774122) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 139103053766813) (lf 7748542319452104507412) (lf 139103053766813) (lf 139103053766813)) (node (lf 3359031) (lf 882806689819557944) (lf 3359031) (lf 3359031))) (node (node (lf 1237129) (lf 819747495990444072) (lf 1237129) (lf 1237129)) (node (lf 103916399583387) (lf 909835989198389318) (lf 103916399583387) (lf 103916399583387)) (node (lf 108807456308923179341512744) (lf 8560118002699601379364) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3244397) (lf 945863681672626244) (lf 3244397) (lf 3244397))) (node (node (lf 125905692598437) (lf 981880382318772270) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821735768159698950) (lf 6936741458422261956616) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846315731) (lf 7674692302657953431590) (lf 16846315731) (lf 16846315731)) (lf 1080958476085649452))) (node (node (node (lf 1089541) (lf 1080958476085461008) (lf 1089541) (lf 1089541)) (node (lf 59926672416811) (lf 1044909887320743944) (lf 59926672416811) (lf 59926672416811)) (node (lf 133055538421954) (lf 765693307761541140) (lf 133055538421954) (lf 133055538421954)) (node (lf 1056889) (lf 990907372917112880) (lf 1056889) (lf 1056889))) (node (node (lf 5301985295) (lf 6420241642551826022428) (lf 5301985295) (lf 5301985295)) (node (lf 4094107669) (lf 12818743344) (lf 4094107669) (lf 4094107669)) (node (lf 1876163) (lf 1044916485195890708) (lf 1876163) (lf 1876163)) (node (lf 3178821) (lf 8560280143281303289912) (lf 3178821) (lf 3178821))) (node (node (lf 14698111123) (lf 1134999473396285480) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860061) (lf 1044950575089516626) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040943787) (lf 8560172045895129923620) (lf 16040943787) (lf 16040943787)) (node (lf 3539321) (lf 1044943972986585158) (lf 3539321) (lf 3539321))) (node (node (lf 100616656707719) (lf 1135002771931463726) (lf 100616656707719) (lf 100616656707719)) (node (lf 12101424440460528091144) (lf 801715508247674888) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 135805928259766) (lf 6789203553321033809962) (lf 135805928259766) (lf 135805928259766)) (lf 107214866645050))) (node (node (node (lf 13221798021) (lf 100061329932304) (lf 13221798021) (lf 13221798021)) (node (lf 11142328842871013457934) (lf 990873288258060308) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 12618104422856248672326) (lf 7305712375291212873748) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3408145) (lf 7305793456577180106802) (lf 3408145) (lf 3408145))) (node (node (lf 5570207763) (lf 9297942725255005323292) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 945860937456959544) (lf 101717107957927) (lf 101717107957927)) (node (lf 7047258149) (lf 7674611236765148987428) (lf 7047258149) (lf 7047258149)) (node (lf 3408207) (lf 891816088097570876) (lf 3408207) (lf 3408207))) (node (node (lf 14832345237) (lf 9297942734051098345516) (lf 14832345237) (lf 14832345237)) (node (lf 138551150084252) (lf 666607514862911496) (lf 138551150084252) (lf 138551150084252)) (node (lf 16175194343) (lf 936838889694953508) (lf 16175194343) (lf 16175194343)) (node (lf 94568939094032) (lf 990906274479308880) (lf 94568939094032) (lf 94568939094032))) (node (node (lf 57727649128487) (lf 113255335444552) (lf 57727649128487) (lf 57727649128487)) (node (lf 7315480645) (lf 7305793433487435923464) (lf 7315480645) (lf 7315480645)) (node (lf 16846315739) (lf 909820590465564714) (lf 16846315739) (lf 16846315739)) (lf 113262784593998))) (node (node (node (lf 22541129293829) (lf 131948912115728) (lf 22541129293829) (lf 22541129293829)) (node (lf 7583703087) (lf 936838888822538276) (lf 7583703087) (lf 7583703087)) (node (lf 1126020867820241050) (lf 846758101054357524) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3326245) (lf 7231970454783723536440) (lf 3326245) (lf 3326245))) (node (node (lf 10182981046450943836164) (lf 6862963506918730334248) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3825655849) (lf 103361341546556) (lf 3825655849) (lf 3825655849)) (node (lf 16040927463) (lf 90167738499108) (lf 16040927463) (lf 16040927463)) (node (lf 3490139) (lf 7674737355146901635140) (lf 3490139) (lf 3490139))) (node (node (lf 1564815) (lf 8855419034664868462636) (lf 1564815) (lf 1564815)) (node (lf 1663171) (lf 6936714436824497684488) (lf 1663171) (lf 1663171)) (node (lf 111225898279995991998988336) (lf 936839987327270950) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 107212853280796)) (node (node (lf 128104447402149) (lf 1135039055815114824) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405666967751) (lf 8560226073697495678984) (lf 131405666967751) (lf 131405666967751)) (node (lf 114852675792886373586534460) (lf 936849882931986480) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 131954482544752)))) (node (node (node (node (lf 1138821) (lf 92364748423184) (lf 1138821) (lf 1138821)) (node (lf 129204361732267) (lf 860285394489851912) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436416017) (lf 7748371182666264117268) (lf 5436416017) (lf 5436416017)) (node (lf 2056439) (lf 936857579513495600) (lf 2056439) (lf 2056439))) (node (node (lf 11611119749) (lf 1135039055815114768) (lf 11611119749) (lf 11611119749)) (node (lf 8929061901273685835922) (lf 105014769844266) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778327) (lf 909808496374530068) (lf 778327) (lf 778327)) (node (lf 3359035) (lf 891813888537444408) (lf 3359035) (lf 3359035))) (node (node (lf 1515669) (lf 837761897721184296) (lf 1515669) (lf 1515669)) (node (lf 7010609527555859234970) (lf 108864469827654) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 132506789388457) (lf 7305757420083579682852) (lf 132506789388457) (lf 132506789388457)) (node (lf 3441009) (lf 1044942872938086468) (lf 3441009) (lf 3441009))) (node (node (lf 8412490009117514285188) (lf 927837186387722286) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 126457193447558) (lf 882780298319101960) (lf 126457193447558) (lf 126457193447558)) (node (lf 8389566579) (lf 8560172046994641551398) (lf 8389566579) (lf 8389566579)) (lf 107214061240366))) (node (node (node (lf 2483200005) (lf 837765192095219728) (lf 2483200005) (lf 2483200005)) (node (lf 33538393350181) (lf 860277698713649172) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132995625029) (lf 846758097833033748) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105585) (lf 120954064437296) (lf 2105585) (lf 2105585))) (node (node (lf 13892706439) (lf 7600833263271384809500) (lf 13892706439) (lf 13892706439)) (node (lf 7852204053) (lf 882810542271004722) (lf 7852204053) (lf 7852204053)) (node (lf 1892547) (lf 6936723459416915230756) (lf 1892547) (lf 1892547)) (node (lf 3342661) (lf 1044936276405190712) (lf 3342661) (lf 3342661))) (node (node (lf 8043618171440365453450) (lf 1080956277599633448) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094009373) (lf 1044956066809110620) (lf 4094009373) (lf 4094009373)) (node (lf 1126030764498567338) (lf 8117459195324550135844) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3391869) (lf 8560226109981379395658) (lf 3391869) (lf 3391869))) (node (node (lf 6715398561535624495238) (lf 1135007169977581622) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 50033081278475) (lf 7453313342881852227592) (lf 50033081278475) (lf 50033081278475)) (node (lf 13872496543863466164280) (lf 828755797172748330) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 113260637044808))) (node (node (node (lf 4765048839) (lf 1135007169977434128) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971407) (lf 81371108990996) (lf 131403384971407) (lf 131403384971407)) (node (lf 1794139) (lf 801722104780570644) (lf 1794139) (lf 1794139)) (node (lf 3522833) (lf 8117459203021131530290) (lf 3522833) (lf 3522833))) (node (node (lf 10403094675) (lf 9297996768450533867548) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 1044936275599810616) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852564549) (lf 765702104391434276) (lf 7852564549) (lf 7852564549)) (node (lf 3539279) (lf 909830486607085628) (lf 3539279) (lf 3539279))) (node (node (lf 270363) (lf 9297978762848117375020) (lf 270363) (lf 270363)) (node (lf 4094107697) (lf 7305577260705321746440) (lf 4094107697) (lf 4094107697)) (node (lf 16040943791) (lf 8560280132286187012132) (lf 16040943791) (lf 16040943791)) (node (lf 100066497314832) (lf 8560280157574954451026) (lf 100066497314832) (lf 100066497314832))) (node (node (lf 31339370061861) (lf 1135020364117164104) (lf 31339370061861) (lf 31339370061861)) (node (lf 7315628113) (lf 8117450172732132589576) (lf 7315628113) (lf 7315628113)) (node (lf 16846119099) (lf 990885383758381098) (lf 16846119099) (lf 16846119099)) (lf 13086933076))) (node (node (node (lf 9740205152082650513412) (lf 113255469662224) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7583703085) (lf 1044940127917113380) (lf 7583703085) (lf 7583703085)) (node (lf 6241869909) (lf 7674728321559367811092) (lf 6241869909) (lf 6241869909)) (node (lf 3309863) (lf 7748479288848530505784) (lf 3309863) (lf 3309863))) (node (node (lf 3691175955) (lf 8855211866882985787432) (lf 3691175955) (lf 3691175955)) (node (lf 8120639529) (lf 909834883244310596) (lf 8120639529) (lf 8120639529)) (node (lf 16040911047) (lf 7305712384087305895972) (lf 16040911047) (lf 16040911047)) (node (lf 3514795) (lf 891820485607211076) (lf 3514795) (lf 3514795))) (node (node (lf 270353) (lf 6863008546213539004462) (lf 270353) (lf 270353)) (node (lf 97926681115941660810297348) (lf 8117306057544056471560) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153054011731804368) (lf 8560090982201348735014) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 981891931620196380)) (node (node (lf 101716168319113) (lf 1135020364117213262) (lf 101716168319113) (lf 101716168319113)) (node (lf 113813078204559) (lf 945830696323792904) (lf 113813078204559) (lf 113813078204559)) (node (lf 140754468946108) (lf 101162854842416) (lf 140754468946108) (lf 140754468946108)) (lf 774704900767711248)))) (node (node (node (node (lf 1138823) (lf 1134999473395925008) (lf 1138823) (lf 1138823)) (node (lf 6862972516324592599178) (lf 882780300131205128) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16107839694) (lf 738671710534139924) (lf 16107839694) (lf 16107839694)) (node (lf 2023615) (lf 990902974870536240) (lf 2023615) (lf 2023615))) (node (node (lf 11544002698) (lf 6715371533333206204444) (lf 11544002698) (lf 11544002698)) (node (lf 7852204083) (lf 105015977410608) (lf 7852204083) (lf 7852204083)) (node (lf 2105553) (lf 936830094138802196) (lf 2105553) (lf 2105553)) (node (lf 3350935) (lf 8560199078488010473528) (lf 3350935) (lf 3350935))) (node (node (lf 3959660571) (lf 92367030386728) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 990902975072010314) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 131957033582760) (lf 8560136017098110894116) (lf 131957033582760) (lf 131957033582760)) (node (lf 3539313) (lf 8560226107782356140102) (lf 3539313) (lf 3539313))) (node (node (lf 30239724216359) (lf 1080959575597416494) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 1044909887320358920) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389566549) (lf 936839989206581286) (lf 8389566549) (lf 8389566549)) (lf 1080971124630487086))) (node (node (node (lf 10000343173) (lf 95663283355664) (lf 10000343173) (lf 10000343173)) (node (lf 11068532865974057410596) (lf 860285395295158292) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 46734814781461) (lf 945837291111579668) (lf 46734814781461) (lf 46734814781461)) (node (lf 3219847) (lf 7305739413381651562546) (lf 3219847) (lf 3219847))) (node (node (lf 44531361898505) (lf 8855211860285916020764) (lf 44531361898505) (lf 44531361898505)) (node (lf 7852040213) (lf 1044940128856637490) (lf 7852040213) (lf 7852040213)) (node (lf 1925283) (lf 747687705345048612) (lf 1925283) (lf 1925283)) (node (lf 3293511) (lf 7674728343549600366652) (lf 3293511) (lf 3293511))) (node (node (lf 85837127663781805736280084) (lf 6862972516317008347180) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570745373) (lf 120954064461916) (lf 68723570745373) (lf 68723570745373)) (node (lf 7584194605) (lf 7674755351953225105444) (lf 7584194605) (lf 7584194605)) (node (lf 3539325) (lf 945866980207509578) (lf 3539325) (lf 3539325))) (node (node (lf 8486322024707295297670) (lf 1080966172667084858) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981897982089117834) (lf 828737106011947016) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8389615731) (lf 7674692304856976687146) (lf 8389615731) (lf 8389615731)) (lf 119859854393416))) (node (node (node (lf 13355786375) (lf 102260353220624) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664260750) (lf 105014366699556) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510733439179) (lf 7674674278363839266836) (lf 121510733439179) (lf 121510733439179)) (node (lf 3473693) (lf 909824989048946738) (lf 3473693) (lf 3473693))) (node (node (lf 14161207443) (lf 981870486714220572) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 882810542942093372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15638241445) (lf 882795691481890852) (lf 15638241445) (lf 15638241445)) (node (lf 3539285) (lf 945859283626115132) (lf 3539285) (lf 3539285))) (node (node (lf 221199) (lf 1080958476085690412) (lf 221199) (lf 221199)) (node (lf 1441222253529661472) (lf 8559955857719852957704) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 8855513644349823500462) (lf 1044925281288912932) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 10939432976) (lf 115456506429522) (lf 10939432976) (lf 10939432976))) (node (node (lf 57728185999397) (lf 8053751880) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535523139655) (lf 7674737322161552801800) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727329366109) (lf 846774590507466800) (lf 68727329366109) (lf 68727329366109)) (lf 138551552344148))) (node (node (node (lf 1138699) (lf 5772050448) (lf 1138699) (lf 1138699)) (node (lf 7583703057) (lf 860285396503117862) (lf 7583703057) (lf 7583703057)) (node (lf 68725718605853) (lf 882786898073387028) (lf 68725718605853) (lf 68725718605853)) (node (lf 3244331) (lf 846777892800528440) (lf 3244331) (lf 3244331))) (node (node (lf 1237127) (lf 6862972514117985091624) (lf 1237127) (lf 1237127)) (node (lf 1531963) (lf 990899682979577924) (lf 1531963) (lf 1531963)) (node (lf 15503777959) (lf 801730900873592868) (lf 15503777959) (lf 15503777959)) (node (lf 3309923) (lf 8560199085085080240196) (lf 3309923) (lf 3309923))) (node (node (lf 417827) (lf 819750797746552878) (lf 417827) (lf 417827)) (node (lf 125357547602052) (lf 747672308155727880) (lf 125357547602052) (lf 125357547602052)) (node (lf 1153054011731804368) (lf 7231952430489609371686) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 92369916067880)) (node (node (lf 828755251310133384) (lf 1135026961187029076) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 936862535504150670) (lf 1044909888126124040) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 140754468700348) (lf 990895278289027120) (lf 140754468700348) (lf 140754468700348)) (lf 85766739034128))))) (node (node (node (node (node (lf 90117) (lf 1134992876326060048) (lf 90117) (lf 90117)) (node (lf 1044936279962452104) (lf 105013293342740) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5436465225) (lf 6567779561946705330196) (lf 5436465225) (lf 5436465225)) (node (lf 1007727) (lf 909834881834975280) (lf 1007727) (lf 1007727))) (node (node (lf 1663115) (lf 131948912230416) (lf 1663115) (lf 1663115)) (node (lf 133603213631667) (lf 105014769352746) (lf 133603213631667) (lf 133603213631667)) (node (lf 12839492372788973043740) (lf 891794097328144404) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3244337) (lf 8117450199120411656248) (lf 3244337) (lf 3244337))) (node (node (lf 12416376981) (lf 8855220874082240544808) (lf 12416376981) (lf 12416376981)) (node (lf 103916399648939) (lf 107759388057668) (lf 103916399648939) (lf 103916399648939)) (node (lf 66527500509225) (lf 7453313358275015016484) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309929) (lf 936856482417868868) (lf 3309929) (lf 3309929))) (node (node (lf 1351717) (lf 927837185985019950) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 7674593206973476683784) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7718199347) (lf 828753598686363686) (lf 7718199347) (lf 7718199347)) (lf 878297596391964716))) (node (node (node (lf 1597579) (lf 94563637493776) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 990896930509520904) (lf 1417261) (lf 1417261)) (node (lf 102158438020455122562727954) (lf 747678909252026388) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8658067569) (lf 1044949469739221040) (lf 8658067569) (lf 8658067569))) (node (node (lf 1140973575) (lf 8855193845887406506012) (lf 1140973575) (lf 1140973575)) (node (lf 7852154917) (lf 127556167467056) (lf 7852154917) (lf 7852154917)) (node (lf 1892581) (lf 990873289130475540) (lf 1892581) (lf 1892581)) (node (lf 3506497) (lf 936849884811231288) (lf 3506497) (lf 3506497))) (node (node (lf 12550643867) (lf 981877083783987240) (lf 12550643867) (lf 12550643867)) (node (lf 4094124061) (lf 1044949475577888848) (lf 4094124061) (lf 4094124061)) (node (lf 7315742763) (lf 7674728330355460833316) (lf 7315742763) (lf 7315742763)) (node (lf 3424633) (lf 8560280150977884684358) (lf 3424633) (lf 3424633))) (node (node (lf 100617059377319) (lf 1135002771931185198) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120437257) (lf 8117369107938839773192) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986667575) (lf 828755793683021866) (lf 7986667575) (lf 7986667575)) (lf 100066497855542))) (node (node (node (lf 1613957) (lf 100060390408208) (lf 1613957) (lf 1613957)) (node (lf 103365704237220) (lf 909832138022010900) (lf 103365704237220) (lf 103365704237220)) (node (lf 64327135043605) (lf 6789203541226405904404) (lf 64327135043605) (lf 64327135043605)) (node (lf 3293449) (lf 8560136024794692288562) (lf 3293449) (lf 3293449))) (node (node (lf 82209907429036952849072136) (lf 783712102706954268) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11437512781245968695334) (lf 882806688410271800) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 7315726437) (lf 6936741473815424745508) (lf 7315726437) (lf 7315726437)) (node (lf 3375437) (lf 7674737350748855124028) (lf 3375437) (lf 3375437))) (node (node (lf 12684861595) (lf 8043564137036567134252) (lf 12684861595) (lf 12684861595)) (node (lf 103916332482716) (lf 7785513055) (lf 103916332482716) (lf 103916332482716)) (node (lf 7584210991) (lf 7748569349845961801764) (lf 7584210991) (lf 7584210991)) (node (lf 3506559) (lf 111058459918410) (lf 3506559) (lf 3506559))) (node (node (lf 57727112241189) (lf 981886979388653626) (lf 57727112241189) (lf 57727112241189)) (node (lf 6241787979) (lf 8117414143935113560072) (lf 6241787979) (lf 6241787979)) (node (lf 16980599019) (lf 882798992701292586) (lf 16980599019) (lf 16980599019)) (lf 138546787188803))) (node (node (node (lf 13356032135) (lf 5637734416) (lf 13356032135) (lf 13356032135)) (node (lf 62125695688749) (lf 882795693293994020) (lf 62125695688749) (lf 62125695688749)) (node (lf 120410684874907) (lf 7231970434992514236436) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195173) (lf 990889782341763122) (lf 3195173) (lf 3195173))) (node (node (lf 1220629) (lf 9298239962830412316700) (lf 1220629) (lf 1220629)) (node (lf 466999) (lf 990895278490615868) (lf 466999) (lf 466999)) (node (lf 7047274535) (lf 990882084149395492) (lf 7047274535) (lf 7047274535)) (node (lf 3359067) (lf 1044938475428446268) (lf 3359067) (lf 3359067))) (node (node (lf 1564827) (lf 1080958476085788716) (lf 1564827) (lf 1564827)) (node (lf 680003) (lf 738665108900970504) (lf 680003) (lf 680003)) (node (lf 62129722499121) (lf 828753594659766310) (lf 62129722499121) (lf 62129722499121)) (lf 13087211536)) (node (node (lf 57728185999369) (lf 138546787303496) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912858300615) (lf 7674755336560062316552) (lf 114912858300615) (lf 114912858300615)) (node (lf 114852675792889672658288700) (lf 846777889042399280) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 1080983770423492698)))) (node (node (node (node (lf 155655) (lf 92363808899088) (lf 155655) (lf 155655)) (node (lf 90068884478223274941366282) (lf 860277697908342792) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535523123217) (lf 7305649324896429572116) (lf 44535523123217) (lf 44535523123217)) (node (lf 2105591) (lf 1044942872669356080) (lf 2105591) (lf 2105591))) (node (node (lf 13624369291) (lf 119854821228560) (lf 13624369291) (lf 13624369291)) (node (lf 1089973376620322978) (lf 882810541734133802) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16980353181) (lf 8117477200926966628372) (lf 16980353181) (lf 16980353181)) (node (lf 3424567) (lf 7674737348549831868472) (lf 3424567) (lf 3424567))) (node (node (lf 1515671) (lf 819747496795750440) (lf 1515671) (lf 1515671)) (node (lf 138001394393259) (lf 990900782491205702) (lf 138001394393259) (lf 138001394393259)) (node (lf 108807751456828358694338600) (lf 828752498637864996) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309933) (lf 8560280149878373056580) (lf 3309933) (lf 3309933))) (node (node (lf 125905424130181) (lf 1080959575597318190) (lf 125905424130181) (lf 125905424130181)) (node (lf 126457663250626) (lf 765686710691774472) (lf 126457663250626) (lf 126457663250626)) (node (lf 16846315699) (lf 8560136018197622521894) (lf 16846315699) (lf 16846315699)) (lf 819750800632234030))) (node (node (node (lf 1409359877) (lf 94566053412880) (lf 1409359877) (lf 1409359877)) (node (lf 33538124898341) (lf 105012488142856) (lf 33538124898341) (lf 33538124898341)) (node (lf 119860928987282) (lf 765693308298412052) (lf 119860928987282) (lf 119860928987282)) (node (lf 1056881) (lf 115456506216496) (lf 1056881) (lf 1056881))) (node (node (lf 11745222795) (lf 6715389547731715719196) (lf 11745222795) (lf 11745222795)) (node (lf 7852236857) (lf 860288695843356722) (lf 7852236857) (lf 7852236857)) (node (lf 1876131) (lf 81371645968404) (lf 1876131) (lf 1876131)) (node (lf 3195205) (lf 990893080339775544) (lf 3195205) (lf 3195205))) (node (node (lf 12550627467) (lf 1080956277062549544) (lf 12550627467) (lf 12550627467)) (node (lf 499757) (lf 115455969452114) (lf 499757) (lf 499757)) (node (lf 16846250187) (lf 882795694166409252) (lf 16846250187) (lf 16846250187)) (node (lf 3187075) (lf 108859436662854) (lf 3187075) (lf 3187075))) (node (node (lf 127005875314855) (lf 100061195862070) (lf 127005875314855) (lf 127005875314855)) (node (lf 12101532530700077006856) (lf 6936804508817045258248) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 66528306077753) (lf 801734199408476202) (lf 66528306077753) (lf 66528306077753)) (lf 981891933633462330))) (node (node (node (lf 1105927) (lf 981884780365135888) (lf 1105927) (lf 1105927)) (node (lf 11142328842871013425166) (lf 1044940126843371540) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 12618104422856248672278) (lf 7674647256766074994708) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3440913) (lf 7674728338052042227762) (lf 3440913) (lf 3440913))) (node (node (lf 5570256915) (lf 837755297430192156) (lf 5570256915) (lf 5570256915)) (node (lf 101717107957911) (lf 990896933730746424) (lf 101717107957911) (lf 101717107957911)) (node (lf 7852630117) (lf 8117333094534983532580) (lf 7852630117) (lf 7852630117)) (node (lf 3440975) (lf 7674755365147364638780) (lf 3440975) (lf 3440975))) (node (node (lf 121508719730837) (lf 819749695013699628) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564859) (lf 6567707497755597504520) (lf 1564859) (lf 1564859)) (node (lf 16175194319) (lf 936838890231824420) (lf 16175194319) (lf 16175194319)) (node (lf 107213926793232) (lf 990906275016179792) (lf 107213926793232) (lf 107213926793232))) (node (node (lf 31338833174537) (lf 113255469662280) (lf 31338833174537) (lf 31338833174537)) (node (lf 7315628107) (lf 7453367386077380771848) (lf 7315628107) (lf 7315628107)) (node (lf 16846315707) (lf 8117504234619358806058) (lf 16846315707) (lf 16846315707)) (lf 981897981551394894))) (node (node (node (lf 40133315338245) (lf 8053653520) (lf 40133315338245) (lf 40133315338245)) (node (lf 62125695688721) (lf 945860936114782244) (lf 62125695688721) (lf 62125695688721)) (node (lf 1126020867820175514) (lf 846758101591228436) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3162407) (lf 7305757431078695960632) (lf 3162407) (lf 3162407))) (node (node (lf 10537312403) (lf 774711499716657192) (lf 10537312403) (lf 10537312403)) (node (lf 8120639543) (lf 105015977869372) (lf 8120639543) (lf 8120639543)) (node (lf 16577798375) (lf 6789203550022498926628) (lf 16577798375) (lf 16577798375)) (node (lf 3539291) (lf 7748524331441874059332) (lf 3539291) (lf 3539291))) (node (node (lf 104463940632718) (lf 1080958476622889004) (lf 104463940632718) (lf 104463940632718)) (node (lf 1728707) (lf 7231862342004387381256) (lf 1728707) (lf 1728707)) (node (lf 111225898279995991730552880) (lf 1044926379994775590) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 927848736091652124)) (node (node (lf 101716168335497) (lf 138546787582024) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912858267791) (lf 936823496532164616) (lf 114912858267791) (lf 114912858267791)) (node (lf 139105067049149) (lf 945857082320945200) (lf 139105067049149) (lf 139105067049149)) (lf 1135039060579942512)))) (node (node (node (node (lf 1204357) (lf 981877083783626768) (lf 1204357) (lf 1204357)) (node (lf 102815948431499) (lf 860288693024784392) (lf 102815948431499) (lf 102815948431499)) (node (lf 7583965201) (lf 8117306064141126238228) (lf 7583965201) (lf 7583965201)) (node (lf 2056431) (lf 1044943972181000240) (lf 2056431) (lf 2056431))) (node (node (lf 94568470102148) (lf 138546787581968) (lf 94568470102148) (lf 94568470102148)) (node (lf 4094107699) (lf 105014769909802) (lf 4094107699) (lf 4094107699)) (node (lf 778319) (lf 7748569341049868779540) (lf 778319) (lf 778319)) (node (lf 3391803) (lf 891813889074315320) (lf 3391803) (lf 3391803))) (node (node (lf 1515657) (lf 92364614467624) (lf 1515657) (lf 1515657)) (node (lf 9224227824150620029098) (lf 108858899685446) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 131957033582820) (lf 7453331372673524531236) (lf 131957033582820) (lf 131957033582820)) (node (lf 3457393) (lf 1044942873474957380) (lf 3457393) (lf 3457393))) (node (node (lf 1026913085091496068) (lf 927837188803641390) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1035941177349128326) (lf 891787497708060680) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727597867093) (lf 882796794214907942) (lf 68727597867093) (lf 68727597867093)) (lf 95668451049518))) (node (node (node (lf 4630683653) (lf 95662343831568) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416805) (lf 860278798225293332) (lf 59926672416805) (lf 59926672416805)) (node (lf 64327672045651) (lf 882786895388868628) (lf 64327672045651) (lf 64327672045651)) (node (lf 3162371) (lf 127551134302256) (lf 3162371) (lf 3162371))) (node (node (lf 13892968591) (lf 774704903452196892) (lf 13892968591) (lf 13892968591)) (node (lf 4093943829) (lf 882803389875388466) (lf 4093943829) (lf 4093943829)) (node (lf 1892515) (lf 7231871364596804927524) (lf 1892515) (lf 1892515)) (node (lf 3162439) (lf 101162855268408) (lf 3162439) (lf 3162439))) (node (node (lf 1286173) (lf 9298239969427482083368) (lf 1286173) (lf 1286173)) (node (lf 8389107757) (lf 120959097733212) (lf 8389107757) (lf 8389107757)) (node (lf 8389501035) (lf 8560181053094384680996) (lf 8389501035) (lf 8389501035)) (node (lf 3416479) (lf 936859780415881290) (lf 3416479) (lf 3416479))) (node (node (lf 8486322024707362447522) (lf 1080963973643927606) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 99740291233317385788735498) (lf 8117396129536604045320) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13872528070710259417144) (lf 828755797709619242) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 113262784528456))) (node (node (node (lf 9597689991) (lf 102259413696528) (lf 9597689991) (lf 9597689991)) (node (lf 131403384938639) (lf 105013293514772) (lf 131403384938639) (lf 131403384938639)) (node (lf 67626072694859) (lf 801722105317441556) (lf 67626072694859) (lf 67626072694859)) (node (lf 3326229) (lf 8560181060790966075442) (lf 3326229) (lf 3326229))) (node (node (lf 12013707411) (lf 1080949679992668188) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 105015709368376) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852564517) (lf 801730896981262372) (lf 7852564517) (lf 7852564517)) (node (lf 3162451) (lf 8560226102284798001212) (lf 3162451) (lf 3162451))) (node (node (lf 270359) (lf 8855274919476792344620) (lf 270359) (lf 270359)) (node (lf 1441184869865881632) (lf 7674512142180183867400) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 16040911055) (lf 990882085223497764) (lf 16040911055) (lf 16040911055)) (node (lf 10939334672) (lf 990907373990936658) (lf 10939334672) (lf 10939334672))) (node (node (lf 26940786647049) (lf 5772050504) (lf 26940786647049) (lf 26940786647049)) (node (lf 7315628101) (lf 8560172030501967134728) (lf 7315628101) (lf 7315628101)) (node (lf 9298289549712696230074) (lf 1044928579286925354) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 119859854393428))) (node (node (node (lf 11342520455) (lf 1080977167783411728) (lf 11342520455) (lf 11342520455)) (node (lf 62125695672337) (lf 105014367191076) (lf 62125695672337) (lf 62125695672337)) (node (lf 51133398294557) (lf 7748515297854340235284) (lf 51133398294557) (lf 51133398294557)) (node (lf 3326247) (lf 8117414170323392626744) (lf 3326247) (lf 3326247))) (node (node (lf 3691175943) (lf 774711502937882664) (lf 3691175943) (lf 3691175943)) (node (lf 8120639529) (lf 936856481008582724) (lf 8120639529) (lf 8120639529)) (node (lf 16040911015) (lf 7453286336677250744356) (lf 16040911015) (lf 16040911015)) (node (lf 3162467) (lf 891820486144081988) (lf 3162467) (lf 3162467))) (node (node (lf 303139) (lf 819750795330633774) (lf 303139) (lf 303139)) (node (lf 15302435010) (lf 8560027915313891016712) (lf 15302435010) (lf 15302435010)) (node (lf 140753663541480) (lf 801732000385220646) (lf 140753663541480) (lf 140753663541480)) (lf 107212853674012)) (node (node (lf 128105521160357) (lf 131948912230484) (lf 128105521160357) (lf 128105521160357)) (node (lf 131405532717199) (lf 8560280116893024223240) (lf 131405532717199) (lf 131405532717199)) (node (lf 1153060609606779068) (lf 882808885621522480) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 783712100156669968)))) (node (node (node (node (lf 1204359) (lf 783720896249823248) (lf 1204359) (lf 1204359)) (node (lf 8633913991695816810658) (lf 891817738707189768) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1728595) (lf 747678905225494548) (lf 1728595) (lf 1728595)) (node (lf 1958079) (lf 111057922768944) (lf 1958079) (lf 1958079))) (node (node (lf 94568470102148) (lf 6862945485923151052828) (lf 94568470102148) (lf 94568470102148)) (node (lf 4094058533) (lf 107764957872176) (lf 4094058533) (lf 4094058533)) (node (lf 17181671632) (lf 8117513229723985657876) (lf 17181671632) (lf 17181671632)) (node (lf 3375425) (lf 909828287046959160) (lf 3375425) (lf 3375425))) (node (node (lf 6107144219) (lf 1134999473396187176) (lf 6107144219) (lf 6107144219)) (node (lf 1548349) (lf 1044946177043005514) (lf 1548349) (lf 1548349)) (node (lf 131957033566376) (lf 846766897147379748) (lf 131957033566376) (lf 131957033566376)) (node (lf 3277173) (lf 936857581392625734) (lf 3277173) (lf 3277173))) (node (node (lf 56628003282983) (lf 95665565368366) (lf 56628003282983) (lf 56628003282983)) (node (lf 57729796874311) (lf 74774575710216) (lf 57729796874311) (lf 57729796874311)) (node (lf 112434676557187077582389332) (lf 945847188998209574) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 95668451344430))) (node (node (node (lf 11074084997) (lf 1080959575597105168) (lf 11074084997) (lf 11074084997)) (node (lf 103915460059301) (lf 860288693830090772) (lf 103915460059301) (lf 103915460059301)) (node (lf 64327135158293) (lf 990873288056373268) (lf 64327135158293) (lf 64327135158293)) (node (lf 3285391) (lf 7674674294856513683506) (lf 3285391) (lf 3285391))) (node (node (lf 44533509398537) (lf 774704905868115996) (lf 44533509398537) (lf 44533509398537)) (node (lf 11363716799950966112292) (lf 105015306715186) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1990851) (lf 747687705881919524) (lf 1990851) (lf 1990851)) (node (lf 3375433) (lf 8117450201319434911804) (lf 3375433) (lf 3375433))) (node (node (lf 10478164998020239958042) (lf 783720897994670124) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 103916399599773) (lf 127556167499880) (lf 103916399599773) (lf 103916399599773)) (node (lf 8389500973) (lf 8117477209723059650596) (lf 8389500973) (lf 8389500973)) (node (lf 3359103) (lf 8560280153176907939914) (lf 3359103) (lf 3359103))) (node (node (lf 1384489) (lf 1135009369000837178) (lf 1384489) (lf 1384489)) (node (lf 1053955576127045770) (lf 7231970428395444469768) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8389615707) (lf 8560136020396645777450) (lf 8389615707) (lf 8389615707)) (lf 131954482479176))) (node (node (node (lf 11208351879) (lf 1080966172666970128) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664227982) (lf 860285396368900132) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003542139091) (lf 7748461254658811691028) (lf 138003542139091) (lf 138003542139091)) (node (lf 3490077) (lf 8560226096787239862322) (lf 3490077) (lf 3490077))) (node (node (lf 12013756563) (lf 1080949679992766492) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 882808887433527356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15369543845) (lf 891802890870849572) (lf 15369543845) (lf 15369543845)) (node (lf 3359063) (lf 8560280145480326545468) (lf 3359063) (lf 3359063))) (node (node (lf 188431) (lf 94566053642284) (lf 188431) (lf 188431)) (node (lf 1441222253261226016) (lf 666607518889443336) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 1974385) (lf 90167738990628) (lf 1974385) (lf 1974385)) (node (lf 13086916624) (lf 1044956067614490716) (lf 13086916624) (lf 13086916624))) (node (node (lf 57727112224777) (lf 138546787287112) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929465414) (lf 8117459179931387346952) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727329366077) (lf 936846584397054000) (lf 68727329366077) (lf 68727329366077)) (lf 119859854393430))) (node (node (node (lf 5033517067) (lf 131948912214032) (lf 5033517067) (lf 5033517067)) (node (lf 91882494582086001678942224) (lf 860288695038050342) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8389369941) (lf 882786898610257940) (lf 8389369941) (lf 8389369941)) (node (lf 3309867) (lf 7305793459875714990136) (lf 3309867) (lf 3309867))) (node (node (lf 1499287) (lf 783718698971414568) (lf 1499287) (lf 1499287)) (node (lf 33539064487979) (lf 990899676537126980) (lf 33539064487979) (lf 33539064487979)) (node (lf 1908841) (lf 801730901410463780) (lf 1908841) (lf 1908841)) (node (lf 3342691) (lf 909834884653596740) (lf 3342691) (lf 3342691))) (node (node (lf 1351843) (lf 9297978763947629002798) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 6789149491433807593480) (lf 1630279) (lf 1630279)) (node (lf 140753663492304) (lf 7305739406784581795878) (lf 140753663492304) (lf 140753663492304)) (lf 981891932425502760)) (node (node (lf 1044936279962468516) (lf 131949449314388) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1071971074416656526) (lf 74774576201736) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1056891) (lf 1044938474622779440) (lf 1056891) (lf 1056891)) (lf 927827290380009488))))) (node (node (node (node (node (lf 286725) (lf 774711497837576208) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 111063492976714) (lf 1400875) (lf 1400875)) (node (lf 7583965263) (lf 6789140490831622602772) (lf 7583965263) (lf 7583965263)) (node (lf 974959) (lf 936856480001851440) (lf 974959) (lf 974959))) (node (node (lf 11476787339) (lf 8053768208) (lf 11476787339) (lf 11476787339)) (node (lf 133602945163411) (lf 860285396771553322) (lf 133602945163411) (lf 133602945163411)) (node (lf 16980353243) (lf 891794097865015316) (lf 16980353243) (lf 16980353243)) (node (lf 3424565) (lf 8560172056890246201400) (lf 3424565) (lf 3424565))) (node (node (lf 1237141) (lf 783718702192640040) (lf 1237141) (lf 1237141)) (node (lf 103916399648923) (lf 107764958265412) (lf 103916399648923) (lf 103916399648923)) (node (lf 108807751488355205487820872) (lf 7674674287159932289060) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3342697) (lf 8117513256112264724548) (lf 3342697) (lf 3342697))) (node (node (lf 88255274378863047984037892) (lf 95663149350958) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 8560036922513145774088) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577880275) (lf 7231970444888118886438) (lf 16577880275) (lf 16577880275)) (lf 107213927120940))) (node (node (node (lf 1597587) (lf 94563771711504) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 990866691188293640) (lf 26941055131685) (lf 26941055131685)) (node (lf 102158438020456222074355730) (lf 747678909788897300) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1056893) (lf 114356457701424) (lf 1056893) (lf 1056893))) (node (node (lf 3154255887) (lf 756690507358601244) (lf 3154255887) (lf 3154255887)) (node (lf 7852154901) (lf 12818677808) (lf 7852154901) (lf 7852154901)) (node (lf 1925349) (lf 990873289667346452) (lf 1925349) (lf 1925349)) (node (lf 3522881) (lf 936849885348102200) (lf 3522881) (lf 3522881))) (node (node (lf 14698127515) (lf 1080956277062533160) (lf 14698127515) (lf 14698127515)) (node (lf 8389107771) (lf 114356457824336) (lf 8389107771) (lf 8389107771)) (node (lf 7181262891) (lf 7748515306650433257508) (lf 7181262891) (lf 7181262891)) (node (lf 3449251) (lf 990900777458040902) (lf 3449251) (lf 3449251))) (node (node (lf 96218610196615) (lf 1080959576134516782) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259970569) (lf 8560090965708674318344) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577880247) (lf 882798990016774186) (lf 16577880247) (lf 16577880247)) (lf 107214866546746))) (node (node (node (lf 11074183301) (lf 927841584031383568) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 936830092729516052) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509879316) (lf 6936777493816350752788) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3326217) (lf 846774593728774194) (lf 3326217) (lf 3326217))) (node (node (lf 10035389090458612408328) (lf 8855220867485170778140) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 11437512781245968695318) (lf 891817741928415288) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 7852597349) (lf 7231889378995314442276) (lf 7852597349) (lf 7852597349)) (node (lf 3457357) (lf 8560181066288524214332) (lf 3457357) (lf 3457357))) (node (node (lf 14832345243) (lf 8855220876281263800364) (lf 14832345243) (lf 14832345243)) (node (lf 138551150198956) (lf 6051198663690790535176) (lf 138551150198956) (lf 138551150198956)) (node (lf 7449731119) (lf 8117504231320823922724) (lf 7449731119) (lf 7449731119)) (node (lf 3539327) (lf 8560235120479169036368) (lf 3539327) (lf 3539327))) (node (node (lf 31339370061863) (lf 9298239979323086733370) (lf 31339370061863) (lf 31339370061863)) (node (lf 7315529803) (lf 8560136001704948105224) (lf 7315529803) (lf 7315529803)) (node (lf 16980599003) (lf 882798993238163498) (lf 16980599003) (lf 16980599003)) (lf 138551552344136))) (node (node (node (lf 7305658333200028598407) (lf 5771952144) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288719401) (lf 891817740586237988) (lf 3288719401) (lf 3288719401)) (node (lf 1126020867820241098) (lf 7674692292762348781588) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3227941) (lf 1044932977870307378) (lf 3227941) (lf 3227941))) (node (node (lf 1946329093) (lf 1134992876326813724) (lf 1946329093) (lf 1946329093)) (node (lf 3825655849) (lf 1044940129527726140) (lf 3825655849) (lf 3825655849)) (node (lf 7986798631) (lf 1044925280483147812) (lf 7986798631) (lf 7986798631)) (node (lf 3391835) (lf 103361878523964) (lf 3391835) (lf 3391835))) (node (node (lf 1237135) (lf 94566053740588) (lf 1237135) (lf 1237135)) (node (lf 1614019) (lf 6567779555349635563528) (lf 1614019) (lf 1614019)) (node (lf 62129454063665) (lf 846767993437683750) (lf 62129454063665) (lf 62129454063665)) (lf 138551552344080)) (node (node (lf 101716168335525) (lf 1080983764853276744) (lf 101716168335525) (lf 101716168335525)) (node (lf 131405666967755) (lf 909801898767892488) (lf 131405666967755) (lf 131405666967755)) (node (lf 114852675792889672121417788) (lf 882806686598234160) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 119859854639194)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927833887449874448) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816082665643) (lf 860280996443275272) (lf 102816082665643) (lf 102816082665643)) (node (lf 62127843434513) (lf 7453223277486374420500) (lf 62127843434513) (lf 62127843434513)) (node (lf 2105583) (lf 107759387836464) (lf 2105583) (lf 2105583))) (node (node (lf 13624500363) (lf 1135026961187029008) (lf 13624500363) (lf 13624500363)) (node (lf 1089971177395601554) (lf 882798991828877354) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 138553297944732) (lf 8560199058696801173524) (lf 138553297944732) (lf 138553297944732)) (node (lf 3506487) (lf 8117459206319666413624) (lf 3506487) (lf 3506487))) (node (node (lf 12416360585) (lf 819747499211669544) (lf 12416360585) (lf 12416360585)) (node (lf 138001260109995) (lf 990900776048754758) (lf 138001260109995) (lf 138001260109995)) (node (lf 108807751488355205353373736) (lf 828752499174735908) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3285391) (lf 990899677409542212) (lf 3285391) (lf 3285391))) (node (node (lf 774711505958748292) (lf 95665565270062) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 113263053914246) (lf 828737101985349640) (lf 113263053914246) (lf 113263053914246)) (node (lf 16309182643) (lf 846767996659007526) (lf 16309182643) (lf 16309182643)) (lf 837765199141748782))) (node (node (node (lf 2483101701) (lf 1135001672419213328) (lf 2483101701) (lf 2483101701)) (node (lf 59926403964965) (lf 74774039224328) (lf 59926403964965) (lf 59926403964965)) (node (lf 133055068520594) (lf 801722100888240148) (lf 133055068520594) (lf 133055068520594)) (node (lf 17249050865) (lf 1044956066809086000) (lf 17249050865) (lf 17249050865))) (node (node (lf 13892706443) (lf 6862963500321660567580) (lf 13892706443) (lf 13892706443)) (node (lf 3825508373) (lf 860290894866645042) (lf 3825508373) (lf 3825508373)) (node (lf 1925351) (lf 747687701318516772) (lf 1925351) (lf 1925351)) (node (lf 3260741) (lf 990893080876646456) (lf 3260741) (lf 3260741))) (node (node (lf 14698111115) (lf 92367030501416) (lf 14698111115) (lf 14698111115)) (node (lf 499741) (lf 115461539659858) (lf 499741) (lf 499741)) (node (lf 16846250155) (lf 882795694703280164) (lf 16846250155) (lf 16846250155)) (node (lf 3219847) (lf 7748569370736682729546) (lf 3219847) (lf 3219847))) (node (node (lf 100617059360903) (lf 1080963973643829302) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 7231952413996934955016) (lf 1663051) (lf 1663051)) (node (lf 113643749955258445950943288) (lf 801734199945347114) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 1080971125435793466))) (node (node (node (lf 2617319431) (lf 1080963973643681808) (lf 2617319431) (lf 2617319431)) (node (lf 96218744414351) (lf 1044916484390510612) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104422856248573974) (lf 7748434233061047418900) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3457297) (lf 8560172053591711318066) (lf 3457297) (lf 3457297))) (node (node (lf 5570453523) (lf 837755298235498524) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669491) (lf 990893079467360312) (lf 135802102669491) (lf 135802102669491)) (node (lf 7315693637) (lf 8560054952304818077732) (lf 7315693637) (lf 7315693637)) (node (lf 3457359) (lf 8117477222917199183932) (lf 3457359) (lf 3457359))) (node (node (lf 14832607389) (lf 8855256905078282829868) (lf 14832607389) (lf 14832607389)) (node (lf 1564855) (lf 6789068426640514777096) (lf 1564855) (lf 1564855)) (node (lf 16175194287) (lf 8117513238520078680100) (lf 16175194287) (lf 16175194287)) (node (lf 95668450738192) (lf 1044949470544724048) (lf 95668450738192) (lf 95668450738192))) (node (node (lf 57728185999399) (lf 1080977167783411784) (lf 57728185999399) (lf 57728185999399)) (node (lf 6241787973) (lf 7674728314962298044424) (lf 6241787973) (lf 6241787973)) (node (lf 16846250203) (lf 936842188229836842) (lf 16846250203) (lf 16846250203)) (lf 113262784872526))) (node (node (node (lf 40134926016521) (lf 138546787188752) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288703017) (lf 990896932388569124) (lf 3288703017) (lf 3288703017)) (node (lf 1126020317460381850) (lf 7305793440084505690132) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211559) (lf 7453331383668640809016) (lf 3211559) (lf 3211559))) (node (node (lf 10537312389) (lf 7600833269868454576168) (lf 10537312389) (lf 10537312389)) (node (lf 466985) (lf 891820484734795844) (lf 466985) (lf 466985)) (node (lf 15638257863) (lf 6936777502612443775012) (lf 15638257863) (lf 15638257863)) (node (lf 3178845) (lf 8117459212916736180292) (lf 3178845) (lf 3178845))) (node (node (lf 2214830097) (lf 9298239971626505338924) (lf 2214830097) (lf 2214830097)) (node (lf 1613893) (lf 7305649318299359805448) (lf 1613893) (lf 1613893)) (node (lf 132507192074449) (lf 91267250126886) (lf 132507192074449) (lf 132507192074449)) (lf 107212853379100)) (node (node (lf 128105521160359) (lf 1080977167783460942) (lf 128105521160359) (lf 128105521160359)) (node (lf 131405666967695) (lf 936823497069035528) (lf 131405666967695) (lf 131405666967695)) (node (lf 141304224522429) (lf 1044936275599491120) (lf 141304224522429) (lf 141304224522429)) (lf 138551552344184)))) (node (node (node (node (lf 1335429) (lf 1080956277062172688) (lf 1335429) (lf 1335429)) (node (lf 129205167038635) (lf 860290892048072712) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843385361) (lf 8560027921910960783380) (lf 62127843385361) (lf 62127843385361)) (node (lf 2056383) (lf 108859436351536) (lf 2056383) (lf 2056383))) (node (node (lf 10470113412) (lf 6346436651858344083484) (lf 10470113412) (lf 10470113412)) (node (lf 3825623077) (lf 105015306240048) (lf 3825623077) (lf 3825623077)) (node (lf 1810641) (lf 8560226080294565445652) (lf 1810641) (lf 1810641)) (node (lf 3440955) (lf 7674755362948341383224) (lf 3440955) (lf 3440955))) (node (node (lf 101165137297544) (lf 92364748685352) (lf 101165137297544) (lf 101165137297544)) (node (lf 9224227824150620029082) (lf 108864469893190) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1080992019110461608) (lf 7674692301558441803812) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3482023) (lf 107759925035076) (lf 3482023) (lf 3482023))) (node (node (lf 1026915284114751620) (lf 9298086850338686091310) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453701) (lf 936823494652854280) (lf 44535120453701) (lf 44535120453701)) (node (lf 8389599349) (lf 8117504232420335550502) (lf 8389599349) (lf 8389599349)) (lf 107214061338670))) (node (node (node (lf 4630814725) (lf 927837185984806928) (lf 4630814725) (lf 4630814725)) (node (lf 59927477755949) (lf 860280997248581652) (lf 59927477755949) (lf 59927477755949)) (node (lf 51132995624981) (lf 909808493555744788) (lf 51132995624981) (lf 51132995624981)) (node (lf 3187075) (lf 7785513008) (lf 3187075) (lf 3187075))) (node (node (lf 927837190347636870) (lf 774704903586414620) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 7852236837) (lf 891817741525762098) (lf 7852236837) (lf 7852236837)) (node (lf 1990891) (lf 7674593222366639472676) (lf 1990891) (lf 1990891)) (node (lf 3211591) (lf 7305793462074738245692) (lf 3211591) (lf 3211591))) (node (node (lf 10478020867438799962132) (lf 1134999473396580392) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8389107741) (lf 120953527591004) (lf 8389107741) (lf 8389107741)) (node (lf 8389533805) (lf 891802893421166628) (lf 8389533805) (lf 8389533805)) (node (lf 3441021) (lf 936859780952752202) (lf 3441021) (lf 3441021))) (node (node (lf 8486285992611741450374) (lf 100063611879478) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129207314800843) (lf 8560117987306438590472) (lf 129207314800843) (lf 129207314800843)) (node (lf 13872528070710125199416) (lf 7231970447087142141994) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 13086916680))) (node (node (node (lf 10134560903) (lf 927843783054671888) (lf 10134560903) (lf 10134560903)) (node (lf 855780147877691534) (lf 860278799299035172) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 104576584825608357357961242) (lf 6936804515414115024916) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3375389) (lf 891810590539431986) (lf 3375389) (lf 3375389))) (node (node (lf 14161191059) (lf 85769960620060) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418983) (lf 101162318291000) (lf 135801968418983) (lf 135801968418983)) (node (lf 6778560549) (lf 828752495148138532) (lf 6778560549) (lf 6778560549)) (node (lf 3277139) (lf 936852083834486844) (lf 3277139) (lf 3277139))) (node (node (lf 270351) (lf 9297996777246626889772) (lf 270351) (lf 270351)) (node (lf 1441222253529727024) (lf 7748299118475156291592) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 16040911023) (lf 990882085760368676) (lf 16040911023) (lf 16040911023)) (node (lf 13086818320) (lf 990907374527807570) (lf 13086818320) (lf 13086818320))) (node (node (lf 57727649128485) (lf 119852807913544) (lf 57727649128485) (lf 57727649128485)) (node (lf 1495245659191197764) (lf 882780301003620360) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 2072701) (lf 93466273873962) (lf 2072701) (lf 2072701)) (lf 131954482479188))) (node (node (node (lf 11342520453) (lf 113257751363600) (lf 11342520453) (lf 11342520453)) (node (lf 3288670225) (lf 90167202013220) (lf 3288670225) (lf 3288670225)) (node (lf 8389369947) (lf 8117450179329202356244) (lf 8389369947) (lf 8389369947)) (node (lf 3162411) (lf 8560136028093227171896) (lf 3162411) (lf 3162411))) (node (node (lf 5838921751) (lf 9297933724652820332584) (lf 5838921751) (lf 5838921751)) (node (lf 12416639145) (lf 945863686705791044) (lf 12416639145) (lf 12416639145)) (node (lf 16577781959) (lf 7674647265562168016932) (lf 16577781959) (lf 16577781959)) (node (lf 3195235) (lf 7674755369545411149892) (lf 3195235) (lf 3195235))) (node (node (lf 319523) (lf 819750795464851502) (lf 319523) (lf 319523)) (node (lf 13222035588) (lf 738665112927502344) (lf 13222035588) (lf 13222035588)) (node (lf 132507124957392) (lf 801732000922091558) (lf 132507124957392) (lf 132507124957392)) (lf 1135014318951071772)) (node (node (lf 128104447385737) (lf 1080983764853276756) (lf 128104447385737) (lf 128104447385737)) (node (lf 131405532684431) (lf 990866692597579784) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153060609606779068) (lf 909830483788398640) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 819740897712504848)))) (node (node (node (node (lf 1335431) (lf 819749693805658128) (lf 1335431) (lf 1335431)) (node (lf 8633859947400709554314) (lf 891787499385962504) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 50033618231379) (lf 7231871355800711905300) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153058960071049406) (lf 111058459639856) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 11544002692) (lf 756690504137375772) (lf 11544002692) (lf 11544002692)) (node (lf 4094058517) (lf 111063492804656) (lf 4094058517) (lf 4094058517)) (node (lf 942183) (lf 8560235087493820203028) (lf 942183) (lf 942183)) (node (lf 3408193) (lf 909828287583830072) (lf 3408193) (lf 3408193))) (node (node (lf 6107389979) (lf 927833890268758056) (lf 6107389979) (lf 6107389979)) (node (lf 499771) (lf 111057922941002) (lf 499771) (lf 499771)) (node (lf 1925227) (lf 846766897684250660) (lf 1925227) (lf 1925227)) (node (lf 3252619) (lf 936857581929496646) (lf 3252619) (lf 3252619))) (node (node (lf 88858040197222780681601030) (lf 1135002771931168814) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120453641) (lf 7231925392399170682888) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023543) (lf 1044926380263669798) (lf 2023543) (lf 2023543)) (lf 1135002774548742190))) (node (node (node (lf 13221568645) (lf 95665565057040) (lf 13221568645) (lf 13221568645)) (node (lf 11611234469) (lf 860290892853379092) (lf 11611234469) (lf 11611234469)) (node (lf 64327672045637) (lf 1044916484390125588) (lf 64327672045637) (lf 64327672045637)) (node (lf 3350935) (lf 828760195219259442) (lf 3350935) (lf 3350935))) (node (node (lf 10035389081661512728584) (lf 9297933718055750565916) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 11363716799950966112276) (lf 105015306780722) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1990819) (lf 765702099828031524) (lf 1990819) (lf 1990819)) (node (lf 3424585) (lf 8560172059089269456956) (lf 3424585) (lf 3424585))) (node (node (lf 10478164998020038606868) (lf 7600842279266732589100) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 139100906021037) (lf 127550597431391) (lf 139100906021037) (lf 139100906021037)) (node (lf 110016824881924623630630956) (lf 8560199067492894195748) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3383707) (lf 990902975944425546) (lf 3383707) (lf 3383707))) (node (node (lf 26940786663461) (lf 1080966172667183162) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053962173196812426) (lf 7305757404690416893960) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8389615675) (lf 846770195682263082) (lf 8389615675) (lf 8389615675)) (lf 10939727944))) (node (node (node (lf 13355835527) (lf 102262634922000) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 860288694903832612) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510733439131) (lf 8117396136133673811988) (lf 121510733439131) (lf 121510733439131)) (node (lf 3522845) (lf 936846586276347954) (lf 3522845) (lf 3522845))) (node (node (lf 14161240211) (lf 85769960718364) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 891817742196850748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 127558718357668) (lf 909817289648767012) (lf 127558718357668) (lf 127558718357668)) (node (lf 3424599) (lf 990895279363031100) (lf 3424599) (lf 3424599))) (node (node (lf 10551960966120767406094) (lf 1135001672419442732) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 565315) (lf 666607519426314248) (lf 565315) (lf 565315)) (node (lf 62129722695761) (lf 6936741474914936373286) (lf 62129722695761) (lf 62129722695761)) (node (lf 131952334995472) (lf 120954064568412) (lf 131952334995472) (lf 131952334995472))) (node (node (lf 31339370061833) (lf 119852807929928) (lf 31339370061833) (lf 31339370061833)) (node (lf 100948774286038799349235726) (lf 8560181037701221892104) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727329235005) (lf 990889780730806320) (lf 68727329235005) (lf 68727329235005)) (lf 131954482479190))) (node (node (node (lf 1171595) (lf 8053751824) (lf 1171595) (lf 1171595)) (node (lf 1466419) (lf 860290894061338662) (lf 1466419) (lf 1466419)) (node (lf 6241820701) (lf 7674737328758622568468) (lf 6241820701) (lf 6241820701)) (node (lf 3391789) (lf 7453367412465659838520) (lf 3391789) (lf 3391789))) (node (node (lf 12282159251) (lf 7600842277067709333544) (lf 12282159251) (lf 12282159251)) (node (lf 11584825526706189451290) (lf 1044942878508122180) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 66528037642313) (lf 6936804524210208047140) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178857) (lf 7748569367438147846212) (lf 3178857) (lf 3178857))) (node (node (lf 1368227) (lf 837765193034842158) (lf 1368227) (lf 1368227)) (node (lf 47834058006599) (lf 6936723444023752441864) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990771) (lf 7674674288259443916838) (lf 1990771) (lf 1990771)) (lf 1080956280485314600)) (node (node (lf 1044928033423917192) (lf 1135039055815114836) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1071971074416623758) (lf 6125057704176870785044) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1056887) (lf 103361341259824) (lf 1056887) (lf 1056887)) (lf 85767544340496))))) (node (node (node (node (node (lf 548869) (lf 783718697226534928) (lf 548869) (lf 548869)) (node (lf 32438747504683) (lf 12818677855) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465169) (lf 6936714443421567451156) (lf 5436465169) (lf 5436465169)) (node (lf 14093889000144529899614) (lf 945863679390810160) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 13624270987) (lf 138546787303440) (lf 13624270987) (lf 13624270987)) (node (lf 133603213598867) (lf 860288695306485802) (lf 133603213598867) (lf 133603213598867)) (node (lf 14832853149) (lf 7674755343157132083220) (lf 14832853149) (lf 14832853149)) (node (lf 3522869) (lf 882806689282687032) (lf 3522869) (lf 3522869))) (node (node (lf 12416376969) (lf 9297942731852075089960) (lf 12416376969) (lf 12416376969)) (node (lf 138001394393267) (lf 107759924928580) (lf 138001394393267) (lf 138001394393267)) (node (lf 108807751488355205487820840) (lf 8117396144929766834212) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178861) (lf 8560235113882099269700) (lf 3178861) (lf 3178861))) (node (node (lf 95119098552453) (lf 95663283568686) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217821732469624815622) (lf 747672312719130632) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577880243) (lf 7453331373773036159014) (lf 16577880243) (lf 16577880243)) (lf 1080958476085461027))) (node (node (node (lf 7158066364012550996100) (lf 981879282806915088) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538393350187) (lf 1044940126038065160) (lf 33538393350187) (lf 33538393350187)) (node (lf 133605361344659) (lf 6567806583544469602324) (lf 133605361344659) (lf 133605361344659)) (node (lf 8658034801) (lf 114356994572336) (lf 8658034801) (lf 8658034801))) (node (node (lf 5301739535) (lf 9297915703657241051164) (lf 5301739535) (lf 5301739535)) (node (lf 4094107685) (lf 7248535600) (lf 4094107685) (lf 4094107685)) (node (lf 1990885) (lf 1044916484659019796) (lf 1990885) (lf 1990885)) (node (lf 3547567) (lf 945857084602859576) (lf 3547567) (lf 3547567))) (node (node (lf 12550627475) (lf 92367030485032) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860077) (lf 114356994695248) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040943819) (lf 8117450188125295378468) (lf 16040943819) (lf 16040943819)) (node (lf 3506553) (lf 1044943972449714246) (lf 3506553) (lf 3506553))) (node (node (lf 127005338443943) (lf 9298239972726016966702) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729796874249) (lf 801715507710803976) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781943) (lf 936842186350526506) (lf 16577781943) (lf 16577781943)) (lf 927848738104918074))) (node (node (node (lf 13221666949) (lf 100061195714576) (lf 13221666949) (lf 13221666949)) (node (lf 26941189349415) (lf 945860935041040404) (lf 26941189349415) (lf 26941189349415)) (node (lf 12544308438262509764628) (lf 7231925398996240449556) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3375377) (lf 846774594265645106) (lf 3375377) (lf 3375377))) (node (node (lf 1204243) (lf 783712105122873372) (lf 1204243) (lf 1204243)) (node (lf 11437512781245968597014) (lf 909832140437930040) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 7047258181) (lf 7305676355290286866468) (lf 7047258181) (lf 7047258181)) (node (lf 3359055) (lf 891816087560699964) (lf 3359055) (lf 3359055))) (node (node (lf 12684861589) (lf 783720901215895596) (lf 12684861589) (lf 12684861589)) (node (lf 138551150198940) (lf 6124985639985762959368) (lf 138551150198940) (lf 138551150198940)) (node (lf 16175194347) (lf 8560226089090658467876) (lf 16175194347) (lf 16175194347)) (node (lf 92369915805712) (lf 945870278742392912) (lf 92369915805712) (lf 92369915805712))) (node (node (lf 26940786663433) (lf 1135009369001230394) (lf 26940786663433) (lf 26940786663433)) (node (lf 6241738821) (lf 846751503984590856) (lf 6241738821) (lf 6241738821)) (node (lf 16980598971) (lf 891806191956049962) (lf 16980598971) (lf 16980598971)) (lf 113262784577614))) (node (node (node (lf 1122313) (lf 119852807815184) (lf 1122313) (lf 1122313)) (node (lf 3288719377) (lf 909832139095752740) (lf 3288719377) (lf 3288719377)) (node (lf 990912328639266970) (lf 8117414150532183326740) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3309861) (lf 97864320385074) (lf 3309861) (lf 3309861))) (node (node (lf 5704491029) (lf 6420241649148895789096) (lf 5704491029) (lf 5704491029)) (node (lf 8120639543) (lf 105015977803836) (lf 8120639543) (lf 8120639543)) (node (lf 6912794663) (lf 90167201628196) (lf 6912794663) (lf 6912794663)) (node (lf 3473755) (lf 7453376426261984362564) (lf 3473755) (lf 3473755))) (node (node (lf 1564823) (lf 1080958476085805100) (lf 1564823) (lf 1564823)) (node (lf 1630403) (lf 6789140484234552836104) (lf 1630403) (lf 1630403)) (node (lf 111225898279995991999184976) (lf 882796790993518630) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 878296495806578716)) (node (node (lf 92919941079177) (lf 131949449314376) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912858300559) (lf 8117504215927661133832) (lf 114912858300559) (lf 114912858300559)) (node (lf 114852565098911132447113276) (lf 891813885987192880) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 1135026965952036954)))) (node (node (node (node (lf 1106053) (lf 92364614205456) (lf 1106053) (lf 1106053)) (node (lf 96218878664843) (lf 105012487651336) (lf 96218878664843) (lf 96218878664843)) (node (lf 7583965257) (lf 7674584206371291693076) (lf 7583965257) (lf 7583965257)) (node (lf 2105535) (lf 107759924707376) (lf 2105535) (lf 2105535))) (node (node (lf 11611119755) (lf 131949449314320) (lf 11611119755) (lf 11611119755)) (node (lf 1089973376418857106) (lf 1044940128319766570) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 778331) (lf 909808495837659156) (lf 778331) (lf 778331)) (node (lf 3522871) (lf 8560181064089500958776) (lf 3522871) (lf 3522871))) (node (node (lf 1220745) (lf 837761895305265192) (lf 1220745) (lf 1220745)) (node (lf 138001260109979) (lf 1044943978019749958) (lf 138001260109979) (lf 138001260109979)) (node (lf 132506789404841) (lf 7231970443788607258660) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375473) (lf 990899677946413124) (lf 3375473) (lf 3375473))) (node (node (lf 1026915284316102818) (lf 1135002771931070510) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1035941177349128326) (lf 846751500763267080) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528306159701) (lf 7748515307749944885286) (lf 66528306159701) (lf 66528306159701)) (lf 878304193596047406))) (node (node (node (lf 4630585349) (lf 819750793317302288) (lf 4630585349) (lf 4630585349)) (node (lf 59927477723179) (lf 105012488208392) (lf 59927477723179) (lf 59927477723179)) (node (lf 1089990970752647314) (lf 828743699055116308) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2105597) (lf 120953527566384) (lf 2105597) (lf 2105597))) (node (node (lf 11745222791) (lf 774704902646890524) (lf 11745222791) (lf 11745222791)) (node (lf 7852204069) (lf 846774592856358962) (lf 7852204069) (lf 7852204069)) (node (lf 1990887) (lf 6789149506826970382372) (lf 1990887) (lf 1990887)) (node (lf 3293509) (lf 1044936275868319800) (lf 3293509) (lf 3293509))) (node (node (lf 14698373275) (lf 981877085797302312) (lf 14698373275) (lf 14698373275)) (node (lf 1024061) (lf 1044956072647655516) (lf 1024061) (lf 1024061)) (node (lf 15772246187) (lf 7674737337554715590692) (lf 15772246187) (lf 15772246187)) (node (lf 3375485) (lf 8117504252211544850506) (lf 3375485) (lf 3375485))) (node (node (lf 127005875364007) (lf 100063611781174) (lf 127005875364007) (lf 127005875364007)) (node (lf 6107553867) (lf 7305739390291907379208) (lf 6107553867) (lf 6107553867)) (node (lf 13872528070710259515448) (lf 6936804527508742930474) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1135014320964337722))) (node (node (node (lf 4764803079) (lf 100063611633680) (lf 4764803079) (lf 4764803079)) (node (lf 131403384971431) (lf 105013293449236) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038389123694614) (lf 8560090972305744085012) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3490065) (lf 882803391284674610) (lf 3490065) (lf 3490065))) (node (node (lf 10134659219) (lf 8855274910680699322396) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 1044940129259290680) (lf 101717107859607) (lf 101717107859607)) (node (lf 7315693605) (lf 765702103854563364) (lf 7315693605) (lf 7315693605)) (node (lf 3490127) (lf 909830486070214716) (lf 3490127) (lf 3490127))) (node (node (lf 990895282651873428) (lf 819749698234925100) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564847) (lf 7231790284410349322248) (lf 1564847) (lf 1564847)) (node (lf 16040943823) (lf 945846089486581796) (lf 16040943823) (lf 16040943823)) (node (lf 107214061027344) (lf 114356994801744) (lf 107214061027344) (lf 107214061027344))) (node (node (lf 57727112241161) (lf 113257751363656) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315529797) (lf 7748515291257270468616) (lf 7315529797) (lf 7315529797)) (node (lf 16846250171) (lf 936842188766707754) (lf 16846250171) (lf 16846250171)) (lf 1135020368882270286))) (node (node (node (lf 79791760605864921497911300) (lf 113255335444496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288702993) (lf 990882084351082532) (lf 3288702993) (lf 3288702993)) (node (lf 1810525) (lf 7453367392674450538516) (lf 1810525) (lf 1810525)) (node (lf 3227943) (lf 7674692312553558081592) (lf 3227943) (lf 3227943))) (node (node (lf 85771907383428) (lf 8043555127638289121320) (lf 85771907383428) (lf 85771907383428)) (node (lf 991289) (lf 909834889686761540) (lf 991289) (lf 991289)) (node (lf 15638257831) (lf 7231925407792333471780) (lf 15638257831) (lf 15638257831)) (node (lf 3318163) (lf 8560181070686570725444) (lf 3318163) (lf 3318163))) (node (node (lf 270365) (lf 1135001672419835948) (lf 270365) (lf 270365)) (node (lf 5704851525) (lf 7674584199774221926408) (lf 5704851525) (lf 5704851525)) (node (lf 141303419314385) (lf 6789203551122010554406) (lf 141303419314385) (lf 141303419314385)) (lf 107212853395484)) (node (node (lf 128104447402121) (lf 113257751412814) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405532717255) (lf 8117513223126915891208) (lf 131405532717255) (lf 131405532717255)) (node (lf 140754468946140) (lf 101162317971504) (lf 140754468946140) (lf 140754468946140)) (lf 756690501989793808)))) (node (node (node (node (lf 1597573) (lf 92367030124560) (lf 1597573) (lf 1597573)) (node (lf 102816082649227) (lf 882810539452432392) (lf 102816082649227) (lf 102816082649227)) (node (lf 16174948559) (lf 738671709997269012) (lf 16174948559) (lf 16174948559)) (node (lf 2023663) (lf 936859778536783920) (lf 2023663) (lf 2023663))) (node (node (lf 11543855236) (lf 6420223628153316507676) (lf 11543855236) (lf 11543855236)) (node (lf 3825623061) (lf 105015708942384) (lf 3825623061) (lf 3825623061)) (node (lf 2105565) (lf 936830093601931284) (lf 2105565) (lf 2105565)) (node (lf 3506491) (lf 8117477220718175928376) (lf 3506491) (lf 3506491))) (node (node (lf 1269787) (lf 1080956277062434856) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 936859779543466058) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 128108541542568) (lf 8117414159328276348964) (lf 128108541542568) (lf 128108541542568)) (node (lf 3506545) (lf 8117504250012521594950) (lf 3506545) (lf 3506545))) (node (node (lf 1368103) (lf 95663283666990) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 990866690986606600) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121131093) (lf 8560226090190170095654) (lf 8121131093) (lf 8121131093)) (lf 981891932828155950))) (node (node (node (lf 1122437) (lf 95663149137936) (lf 1122437) (lf 1122437)) (node (lf 59927477723173) (lf 105013292957716) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327135158341) (lf 936830091722620948) (lf 64327135158341) (lf 64327135158341)) (node (lf 3195139) (lf 6936804531906789441586) (lf 3195139) (lf 3195139))) (node (node (lf 26939175854089) (lf 8043555121041219354652) (lf 26939175854089) (lf 26939175854089)) (node (lf 7852236821) (lf 990896933328093234) (lf 7852236821) (lf 7852236821)) (node (lf 1925315) (lf 8560036937906308562980) (lf 1925315) (lf 1925315)) (node (lf 3260743) (lf 7453367414664683094076) (lf 3260743) (lf 3260743))) (node (node (lf 10478164982626875818004) (lf 6715398563727063498796) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8389107741) (lf 120959097798748) (lf 8389107741) (lf 8389107741)) (node (lf 68727060930605) (lf 891802893958037540) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506557) (lf 8117513259410799607882) (lf 3506557) (lf 3506557))) (node (node (lf 8486322021408760414342) (lf 102260219117626) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053962173398212802) (lf 828737105475076104) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2056315) (lf 7453331375972059414570) (lf 2056315) (lf 2056315)) (lf 13086933064))) (node (node (node (lf 11208302727) (lf 102260219002896) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664260774) (lf 860280998322323492) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 104576584825608357357895706) (lf 7231952420594004721684) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3391773) (lf 909824988512075826) (lf 3391773) (lf 3391773))) (node (node (lf 12013723795) (lf 1134992876326420508) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 105015709433912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15638241477) (lf 846766893926055972) (lf 15638241477) (lf 15638241477)) (node (lf 3293523) (lf 936852084371357756) (lf 3293523) (lf 3293523))) (node (node (lf 221207) (lf 94563637723180) (lf 221207) (lf 221207)) (node (lf 1441222253529727008) (lf 8117233999950018412552) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 16040714415) (lf 1044925280752042020) (lf 16040714415) (lf 16040714415)) (node (lf 113260637044752) (lf 1044950570056351826) (lf 113260637044752) (lf 113260637044752))) (node (node (lf 31338833158153) (lf 131948912214088) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695823) (lf 882780301540491272) (lf 1695823) (lf 1695823)) (node (lf 68727732019261) (lf 828760191729549360) (lf 68727732019261) (lf 68727732019261)) (lf 13087211604))) (node (node (node (lf 92368171745412) (lf 1135020364117164048) (lf 92368171745412) (lf 92368171745412)) (node (lf 7583703081) (lf 105014367256612) (lf 7583703081) (lf 7583703081)) (node (lf 6241869853) (lf 8560172037099036901396) (lf 6241869853) (lf 6241869853)) (node (lf 3195179) (lf 846777892263657528) (lf 3195179) (lf 3195179))) (node (node (lf 1237139) (lf 6715398561528040243240) (lf 1237139) (lf 1237139)) (node (lf 12416630952) (lf 945863680263340100) (lf 12416630952) (lf 12416630952)) (node (lf 16577781927) (lf 8560090981101837107236) (lf 16577781927) (lf 16577781927)) (node (lf 3260771) (lf 8117477227315245695044) (lf 3260771) (lf 3260771))) (node (node (lf 352291) (lf 8855256906177794457646) (lf 352291) (lf 352291)) (node (lf 125357547602052) (lf 738665113464373256) (lf 125357547602052) (lf 125357547602052)) (node (lf 140753663541456) (lf 6936804525309719674918) (lf 140753663541456) (lf 140753663541456)) (lf 783718705078321192)) (node (node (lf 128105521160329) (lf 119854821228628) (lf 128105521160329) (lf 128105521160329)) (node (lf 1071971074416656582) (lf 1044909887589253128) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 139104999932092) (lf 936852081955274800) (lf 139104999932092) (lf 139104999932092)) (lf 837755296490422288)))) (node (node (node (node (lf 1204363) (lf 94562832187408) (lf 1204363) (lf 1204363)) (node (lf 8633913990596238000266) (lf 909832137216704520) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 50033618214931) (lf 7748380189865518874644) (lf 50033618214931) (lf 50033618214931)) (node (lf 2105473) (lf 945870276460675120) (lf 2105473) (lf 2105473))) (node (node (lf 1171471) (lf 756690504942682140) (lf 1171471) (lf 1171471)) (node (lf 7852236851) (lf 115461539381296) (lf 7852236851) (lf 7852236851)) (node (lf 942187) (lf 945837293393559572) (lf 942187) (lf 942187)) (node (lf 3440961) (lf 8117504242315940200504) (lf 3440961) (lf 3440961))) (node (node (lf 10537361555) (lf 9298086847040151207976) (lf 10537361555) (lf 10537361555)) (node (lf 4094124061) (lf 111063493148746) (lf 4094124061) (lf 4094124061)) (node (lf 8255283307) (lf 7305793448880598712356) (lf 8255283307) (lf 8255283307)) (node (lf 3375481) (lf 8117513257211776352326) (lf 3375481) (lf 3375481))) (node (node (lf 88859811084653856798556166) (lf 1080959575597432878) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259986953) (lf 7305712368694143107080) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121147479) (lf 1044926380800540710) (lf 8121147479) (lf 8121147479)) (lf 100066497577014))) (node (node (node (lf 1220741) (lf 1135002771930857488) (lf 1220741) (lf 1220741)) (node (lf 12684992683) (lf 882810540257738772) (lf 12684992683) (lf 12684992683)) (node (lf 51132995510293) (lf 81371108605972) (lf 51132995510293) (lf 51132995510293)) (node (lf 3178761) (lf 828760195756130354) (lf 3178761) (lf 3178761))) (node (node (lf 10035389090457605750792) (lf 6715398554930970476572) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1499191) (lf 860290895269298232) (lf 1499191) (lf 1499191)) (node (lf 8929278100447367282850) (lf 6567806592340562624548) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3539273) (lf 882808888305942588) (lf 3539273) (lf 3539273))) (node (node (lf 10478164998020239958036) (lf 783720898799976492) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 139100906021021) (lf 127556167565416) (lf 139100906021021) (lf 139100906021021)) (node (lf 1957999) (lf 909817291930681380) (lf 1957999) (lf 1957999)) (node (lf 3408255) (lf 990902976481296458) (lf 3408255) (lf 3408255))) (node (node (lf 31338833174565) (lf 102262635135034) (lf 31338833174565) (lf 31338833174565)) (node (lf 8634058124478159274122) (lf 7453331357280361742344) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255135803) (lf 846770196219133994) (lf 8255135803) (lf 8255135803)) (lf 13087211592))) (node (node (node (lf 11208417415) (lf 1135009369000722448) (lf 11208417415) (lf 11208417415)) (node (lf 3288719405) (lf 860290893927120932) (lf 3288719405) (lf 3288719405)) (node (lf 121510733373595) (lf 828743702544842772) (lf 121510733373595) (lf 121510733373595)) (node (lf 3490079) (lf 936846586813218866) (lf 3490079) (lf 3490079))) (node (node (lf 14161436819) (lf 1134992876326518812) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 936852082962071612) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892455) (lf 936838887815643172) (lf 1892455) (lf 1892455)) (node (lf 3490135) (lf 990895279899902012) (lf 3490135) (lf 3490135))) (node (node (lf 1269911) (lf 8855364991469339918380) (lf 1269911) (lf 1269911)) (node (lf 581699) (lf 6125057697579801018376) (lf 581699) (lf 581699)) (node (lf 62129722695729) (lf 765703203366191142) (lf 62129722695729) (lf 62129722695729)) (node (lf 131954482479120) (lf 127551134335080) (lf 131954482479120) (lf 131954482479120))) (node (node (lf 57728186064937) (lf 131948912230472) (lf 57728186064937) (lf 57728186064937)) (node (lf 100949364644900102929465358) (lf 891787500258377736) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792364093) (lf 97863783039024) (lf 68726792364093) (lf 68726792364093)) (lf 13087211606))) (node (node (node (lf 1269899) (lf 138546787287056) (lf 1269899) (lf 1269899)) (node (lf 3959873587) (lf 882796792805621798) (lf 3959873587) (lf 3959873587)) (node (lf 68725718556701) (lf 8117459186528457113620) (lf 68725718556701) (lf 68725718556701)) (node (lf 3359023) (lf 7674728341350577111096) (lf 3359023) (lf 3359023))) (node (node (lf 12282159239) (lf 783718699776720936) (lf 12282159239) (lf 12282159239)) (node (lf 11585104750433446281242) (lf 1044942872669577284) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 66528037642281) (lf 7231952429390097743908) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211625) (lf 8560226106682844512324) (lf 3211625) (lf 3211625))) (node (node (lf 1400995) (lf 8855274920576303972398) (lf 1400995) (lf 1400995)) (node (lf 47834057990151) (lf 7231871349203642138632) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852679251) (lf 8560118003799113007142) (lf 7852679251) (lf 7852679251)) (lf 92369916461096)) (node (node (lf 8560118005452542083208) (lf 138546787582036) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1071970524325265550) (lf 6272631656766815633428) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1056879) (lf 103361878130736) (lf 1056879) (lf 1056879)) (lf 85767678558224))))))
set_option maxRecDepth 524288 in
private def p25384 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ffe0bf8ffe9fdf05ec7f74fad83023eb281cc0431f2915d60be8574a06f016c0da503580660dc236fc6f10dbd1a2e392868aa067016c0b550318a9a15ca612c1b10366003c2518192983b3074612502f825a17e26c7c61d04a605aa60fc0af0156009a1b8c35d06e110b61b5842c983b307460f84431b1d307621d8437183940b6251809c9e0f110c21d8f068cbb1a9c32e4455823a16fc20e84549827304c6928c09086a349a1bcc03d06f140ae2778516a05315242a384be85af0d3407d82d6a04f047c01347238e4a1c8a812c4ef0a29408e6528f0f08723d52810c60b0c2217ba216c58d0859366e31685f0984b30946cd84391b25407e6358ed908723b02715ce0f188210e4715442d81be10b280ec62d1f62404425f501b86d214bc25f431586960c5280cc15f0229405e08a815f029d405606a842ea027404402b81b6a02313dc279861ca01f083418948dd91ba0c7c4df4d4d86d603542164c139a9a30442188c129a9b10fc21c8d4c9f6318b47d8500d86d610b2285c4e1009e142c038900b8e06190e3778642a01303ec16e500786ce13b41c750059de63bec1ec8f028d6705f427781b28cff1acc33f5003814a092a18bc34b062d40061a585c7062d3ffe297808d043d3ff631085950bc5096e1a7825a9ff7131c2854ff984ae3fde2aa8551097d3fd61d284c706e13fce4c6826710d53fc60bd824103291abe37786ae9fdf136c02481929fdb01040c6419580820652329c6b10d32194a5f7cbef17ea10dc5e845d3895a12bc2e94feb81ce04e20d7c6150c2618440d782df02ca097229bc5430a6e15a27f4c62506ad000e047800300b6009a7f3c4d91a553f9666c85631a453f8e03d820a9fc3083c10883bc9fbf05ec02281929fbb3f7426984cf1e293f7669584cb1a593f6e0e981c71965359e66c81c11acd3f6632086aa9faf136404e439386ce017405983929eeb0b247ba4fd5804e3dfc14282da9fa7010404e4fd181060ee27e7c12502420ee27e6c027023e05aa7e5c69b1f931cf433f4fc79802070460d46578e66195a7e2c5c30b8212fa0c8ccdf1ad207045ca409d82f6064204cc099002202720dac17d03693f0e04183ba9eeb05f47ba4fc19c4a0f2470b4fbf8a560eec1db80210b9212fa5f1cbcd17d60f245f14fbd82b203022fbc0b30bed3eee04183bc9f730d040034fb7807e02e40134fb58b7e047417f4fb38696173c7d8c5470c393ebe1a585d10c393eb62c680df05193eae2738051070d1cb633186418e5a19027d4c54d0aed3e9e02780709f4b171c30e4f8f829a026a7b2c62d0bdd370600286a8999707541128172923f12a4251838e8e13024c383c14102d51b06184816a8d6b3e2c38346778e3a1c22336c54b0aed19ae2a6825a8c7316cc344873d0e3d17e62e28468831f13640c7457b8102024a068c36901a115d627781ed059e017c0db43778aea18342bd40d18a5e02341dd40cf9cee07946c640b981a2033c0b5406b82f607940c64001816e0004035802d19cd01ae1bb802f1c1901a66e0866a800302dc05280b900d601a4053809f00021b047c745f78aae0fea12cc34f04b109562ab83fe845f08bc66540038282023c0b580cf0005001e2fb86090bf1000e0be8095004e05047b2400184aa0ddc017802b186605ec01780291f4a088c11e8a9b1b4a000c33b86390cda1ad400080071ace247c7008141011e0d9c031816b019e009a7d2c02f0052027404b814901063e867048f9b8796380a339cf7d02d509561bb82548c7b18f4339437789b60d9401483769f1b19c435cc6ef0d710956017802b04aa3e946194255805e00a4120823d1f1a3e6c7d0819704a93e960178029013a025c0a480831f0a13647c48f8387963c2a360c02906e91ace39e870e8c6b1cac36040058c6a1aca000c0050002138c0cf4dc18e561bf2362c7150d8919d639586748007001400185230415247e0178029000a000c7028d671f06088c120823d1c1a3694291820b0cee18e435a80071c02247c6e08e0e9f470f2c7044dc1848237cc0bd819303ca0aac6f2491f89f2018c6f98e0d153605ec0c481b51c1e09642ed860d0c260fa42f8891e8dab148c2908dc08c7718ec36a4007800e000437fc4e10709166e31c86fe893b142c24e859a9f4300bc7c6817b0052382c6b381e903253e7e31c86b486eb0d941ba4f9d86ca136c1bb4f8f805e00b466c42559536095447d8f8f0556383a7cdcf871be53e66396866c9f2f135c6964f9586ca135c1bb4f93869e09527c8c66d0e5a19da7c7ce0b03e637927c6c4d909b6382a7c5c72b0cd53e2626c84db1df13e1e1b283768cf31c7433c4f8582f606527c1c02901393e0606a80ee8c9b1c543264f7f81fe03f40134f7d81f203dc0134f7b8b8a3de609284689eef029413380c29eeb018c0db4f7381a60a32486c2ef05c60bb44864f6f8aca158c7574f6b87a62f9a0c2c121024a0ef20b9c17303091e660be84af050606e23afc7991ed61d7c68e82951c8d1e667b782ab05260a9c67d475f85320abc676474f8e9e1e64133875e9ee30da41b28ec11da20f1c76f4f6b9ed63dbe7b7829f056a33aa7b7cd0d053638fa7b6c269106309e44184f6b99fa38dc1518e789ed33da42b1855d1bf53da66fe85651dc11d3e13482790e9d3d9e02d8f6580be05aa7b1c26904f220f27b0c03f01dd) (q (ReplayFast.packedGroup 6 0x75c67250ed89aa0dc2875d0eb21da34240e98deca1db07840ed8cd4a1d72e345da81d516cd3ede040817f1f6d43a62cf85ae81b3037406c816aa1cf14441bb50e58696048c0b550e3890e126a870c123062d437e304857685a71e6416950b7843a153c85b50dd8aae02cc1fe50cd81ea4332180c3010d261a72851c0810439415e19f90a29fd716fc82b470f85c6213a239c11b08e63faa28dc6f70e1d146628c84a30a353ef60b6864f0cb63ef2378c557203a02cc12d86f1034a069c1c883fe8d1b03d42d1815d0d1a0b1286dc0370125433e2ab90cea1b3004c04b452d8a5a087a2b4c26b0ad13ed613f8fb48d1f03d434750d781a60a22347c4910b4609fc162868f0c0d435605380a51325434e60f825aa1a30dac1b48466a19f02cc12d50cd8b460b1283bd0770d95432e094816aa1931ce409d46978cb61a5a863c03f012543161078258a187166c37a50c18346095c7c9861702ca0b72172c19905ca358a85fc20d203b02cc80e50bd8c2a17d285dc5cf042a0c5a84dc34b213542e601e8374a16f14bc1fd50b59f823812859c18d1fa60044252821ca0eb325c7a7844320e942c68358358a15f196c35150ad814e0302820c62f208142ae3168fa8a153184c82c50a780ae009a852c4d90a2d420e08c90828243047c0908026a1070ca484142d385a60a32364c6e50d911c3e38785688e3314040368718a147048c80050a18c4a0ccc83e509f8d8e0f7a84ec3af0a8a0f7a84dc5cb062a161e2c3861ca13301147c250978b36198a843c123210d42562e78316a127171424285f49fab02942a18fd4a123083482c81612001423e08c831f0275423619a862506b1422e0528267018142260228114a10f083482c90858c260c5a841c5bd06014206318849aa0ff1c6c34e507d82e209bc82e507b82e2417283cc0ed01d6009a83bc6dd089941d6780907380860dd22a8cf9304b6154410f415982b24172838c6690d6141be0b28114a0db16fc1d784569eff3dfc16e506b8d46196c09d506981520f82833c5d108d941962d180f50899418e07d82daa0c3099c052905ca0bf00fc04a505d86b2416e82580c0850f172c09382870631416610682588cab1b8c32a47398cba1ce232cc6590181415e08e8456a0ab015c0da4fbd9f7a04ea829c4ef036941468258358a083122c24d4fc9824a11aa39bc43b1df914de27c839084931a6439b42078b7a14dc2a182070e1e3f2434890410491413e09785d108d541360b7862b06b1412e32786a2a0931c4c2b550478a820df41f0504580763f82821c10502d541060ac8300a07f3f6c03b503d8a9a096280ec55704b1404e2768516a01f09047f6471981861c642b546598c9a1962804c63b0d593fe60e78ce49feb1abc31b4fe3808a3f8626c81929fb7014c02a816a9fab03042b487198ca21c627dfc0a701853ec601d818c9eef10dc6194d8f81563e4a6b3c54d04ad332e06f858d051d1d16007801b01dd1d0e38d85e88e8305f480e4003807e000a39fc34f1b1d1c2601f87088e7b0d347ea449d898a1272399c34d20111cc61a78ff88a170e7c285472b82fa404a392cfdb1acd14de311853688ab123c22a471d805e3fd22e1c5c31f611c561a7900e8dff14947f146f186d23f82377c35f0dfd1ba61b48fbe8d4f00dc03b43b38992332a104c1770411082e0bb820a86c30d841d9442182e23dda1c0c35f07010e1e1af8386834305d40d0419f82ea067a0cec17503390e0e1af8382870b0d7c1c2438986be0e221b1c363084110961b1842488af123c22b43df89260f7a352c6a70d491a3e353868e8d0f1a9c34346818d4e1a02328c6a70ca10576378815c8cb71bc432d46cf8de21b3a34cc6f10dd1193e378864e8cd31a6433446458d32191236bc6ef0dad1c4e38a87128d9b1c5436646858e4a1a1236ec7250db91af639286bc8e371ccc39846e58e661b92349c7330d2519f6399867c8def1cf437b46e38e7a1b8a36dc73d0db51b1e39e86c68d231cf434846898e7a1a22386c70d0e351a0e38e86828de71cac37946338e5618ca369c72b0da5181e3a286068e771cfc30346fb8e86181a37cc7410c0d1bde39d860689431bdc25046f58dea1282379c6f30941197e37d84a08c6f1be4250415d8cbe0572006c637001918ce319800c88931244224444b8922112a227c491089d1136248844c87bb124c1ee43db89260f6a1f0c49307c1108e1b1842286f30d941bc501b82fe406a80ac36b20293f9e26b8fe69eeb13e47ba419582f606527f6c17b1fd93f3e1b48fce9fa30da47e84fbb86d23eea48fc059123d063e0bd818e9f870da47e14fab86be3eaa335c34f0cd53dee2448f7a9f2f13647cb406b808a01aa81dc04706e9095e1a7825684bb0d3c12e419382f6064a0c6c17b031908660bf8218843b05fc10e421b82fe086a1b9c36506e50efe1b483be87730da41dc43b786d20eda7b9c1811ee50b661a682d885bb0d3416e42df869a0b7a214c36b08510c661a5831886270d2c189431186960c420dbc17d036d06ce0be81b2837305f40dc421f82fe087a144c18105110a360c0828c88570dac21541b182fa06c21c8c36707210b6e1a682da85230604148428b83020a2a147c181051d08860bf8220871f0d9c1c7438b86ce0e2a1c6c36707190eee1b483ba877b0da41de442f86d610ba0c2c3690309) (ReplayFast.packedGroup 6 0x28bc3969089005244948a091230436160c0dd8ffb0e061abc1b884430e0900a6892802900661c165048f85094e299414c8a108b070d341a7902d0365086e1cb83a5143501ae3228705224a086c0178033228228240358a130e5a3fec0ef8a0e8437191438286b106e2160c892912302ce0d341a784a3036606e40dd81e50316006c2868115043603ba286cad3158a13848a2421b82ce04540a4850d07a6086c550450d968210f4599421b87a6157c59b85ab0a190276893912522460d341a78afd161e289c01783990436027432285830d62128c1b881b3167e10f4221843703ca062c5978a4b165228847c0409da2462c3c8928a270732013c017834d069e02742518acf036502768918b0f224a289c1cc804f005e0274567c1bb00e1160e892809d03ca160c7c24a2182ce052408a458382ce422204ec34d069e06c4007809c84372cec8938afd04362a3c0bb9123161e44945138399009e0d741a6834f0a46288488f81bb036206cc5848019095a137c55c83c916360eec1de83d7070a3e7c37a858307a62ca422c8b2e94432bf48918b0f224a289c1cc804f03060d341a7863f000a0f2458d824114422b940d98acf16460a4c55c511fa2462c3c8928a270732013c0178070843744ec58d83c9167508661a5834d069e086c88f8218a24f449c57e84cd1675449e26184c7160144960f391068a6344bc29891250992131c530512595fa13545384531a25e14c45194b1584ce239a532c34b069a034c1484a0b85d226d2396ca2f0b56284a298c5311646449c3968a7105462ae2396cb2322460d343968a6514e6296c1cb858105322c5452e8a0b224a06ec17b472d9646448c1a6834f054600d455a8abb072e1cb40d881bb227205cc1198a94a24f29841518ab0a24b13840bc835d0792299c89d8a570a4644c431b4b158c36183c88381eb0ae6296452e855f0b56279a584c34b069a0d3c0d881b3003644a2298c531167e2c24891834b069a0d3c58a8b051646296c55d8035224e12b439681b1037644e40b98223045a449289cc1bb09c2198c2cd85090abe2a52396d127095a00d41a5834f0032015c1108a11150a076c396822d02e5449e01a834b069a0d3c0d981b90376006402b8a110e5a05cc111822d224d2c8e1a5834d069e2c7e1458289095e006c0dc4b09960a448c8a345318a62287e50f8afc953f02041104a83829a090a510c4ad09be3f0c1eb8384943f2cec1e983cf165e12545914531963e29dc2988a17220e07ac506c295158114c62988a2b220e07ac14a8ad28a630f24298913b143e148c506910703d60a545434a1f879214c48a1857d0b062882298c0352282448c50f8b090a62441c1cb81bb227128861a6834f150606ec0d881b3220e00642568a21077a11641e98a2295070d341a78a8314420f4c89f8a22950700d48a09123069a0d3c02b81b9095a2a0c0b986630b3645242af8a9f07a6442455051498a12451e1cb8b14a28b2b1454b83972269450e1e4803506ba45040bc834b0dea197c7cf8669228606ec0b98295044608b42988fff150e07ac5065143a2460d341a781b10366441c0258019095a286c50f83bb072e0f5c3775141a2460d341a784df09c206e402b8a1a8a6318541a5861b069a0d3c1118a83095a14c40dc801904312a0e1a5834f044608cc116821b15052c7e58f81db14ed2c7e8918b1ea27f1164041842f077a006c25681b8a26300bc1cf804f22611cb6017872ca27b44dc38e472d873e013c396513b86960d3c888513982e6198c54e859b226b157c2844b1f86960d3c5828b1514ee2d0401a83a5226a2a4c1e48b1f2223020c88851378d6219140385135809e08b4899c72d02e544c63218070a25f28cc1b9834f069a128c0dc800f06e944b625683baa2571b7c2265129895e0a42396c72d00e12b3e53881e5159d449e10c8a84a24b086c5425123869a0d3c890c4f900c606e288fc4ad003206e288ac01901290e062708380a21311647dd4f9580b20e42540c34b069a29f606f858d0521011e0238f9494f719dc29e4a7986960d3c88a4a5580923e72519ca791466295453d8a7c94ab442452a8a810c2a0d2c3078241223b0d0c0a685eea237059c08a4a81a21229541a58241068929ee15b8a8094f32a041a6834b21ae29e488d8a7b0696442452a8241068529ee1a6834b21ae29e430a860f14f644740a585ef068929ee1a6834b21ae29e453d910914aa06247f8911d9502446e14f8a7ca233020c04a51118a5e0882884d111221229e288bc1491ec144560408218870f013c1c3510d89ae059c886511389da0e42888c34b069a435c51982b91501443e1a5834d05160a242538013032544367c3910b008e0452885c4d706f144261518a8094f7442453c8a81054a0a64519811114f544261a5834d05160a2486b84a7002628cc0c98a8105722952883c34d069e015c0d845698a8615a2882c32f1fd1440e19080f50b4609fc17182c51fd24406344869aa0bb18ac0b8827920b941c68388172a1ff05fc0be82568b0f162c2c350fd8b4209fc17382c28bcb16f42f250fb98b23a9415c8d04a18b009c60f90c4827705b409d41a784b2096c10881a7097d43e630586170ae543de09785d108d1412e825835aa0030cf480050f58b4e0b7a879c5a301ea0b1a34ac68b0d291a4e349873aa1e3384c1cc8e0aa1df))) (q (ReplayFast.packedGroup 6 0x4112599c163165f161c1474b2d965a0f4c1e48ecc965b3aec1e58eb69653020410f4b238c1a184c2f74b1b82de423a32cc16f014e19648474b11872e40d2587c05703ce01da585c4a703252c26020819295bb034c0774ad3828e431a567c1e51fdd18fe7c5863e959705dc11382470dfd2b260a38f60958f0b24145450d899207542864ac5828e0d2255ac28d0631141e86185068c67165c4fe427b848e09ea20fc4e3009a073c0cf437f883e0dfc3194aa181a60a3a544c7230df10e1602884e707092a1e009842a950312d42174a738e4616ca329c27914e503a632980e894ef0d042fa4a738c5615040b8840d14e60d6a349c5bf0d263ed2539d0490d4129c6123819e8daf142436b806e94db01641c641598902104c0b68623066a09e40ac90b094d71744097831694cf05f40bd81fa8a6f018c29b4a658c5a3e9252fc2f505b9296e0f0913494af0b243cc828c94a701440cf4a4f89de197a525ca4b05460a945a24a4b96960ae45b244658b8a1192523c52f0779290e84b81729473042c0b5446d824a11b251ac2bf051928ce270839f009e0e1232fc2c9036d18f631e865e9437286c0b94a319f320032517c2c9051928ae29a89d6944f022c04683169447129425183e3071e1a0e00c83ba8427084c095831084f7067c13d86830cdd28860de817294373e6433147058196002c382470b8c520d5c2c085ae8e0b1c143854a13803e025a501c16f21611cb611f8a788e1728e415c8abc8e0b0a8c1508a528daf09ac0cf468d809a01c22c0c6a50e51032e0058a5b019629740888a31054a29da065ca5b053229da063c63d0d61002e00580cb0b022a045358a6106960d341a7828921ae0a2c063801f146212bc2be84b5094e088453b8a570d1a1c141a38345029a1b5c53685d914e51c165358a61146218541a5860f0baa447436bc22314e6148c36b835d005205d438586370a7a138c2ad851314e11b5e21c86d7084611441e48fbb14cd1a3653b8a31056e297a2c0c0cb150200a40ba834b069a0d3c396858105120a2c887801f0afa12d425382210e0a2c145298b2d15260d747f884390a462bac554835115ae07c40f98a2f0d1a2cfa382c72d069a0d2c14584a70e0a0ac47f882ab14791c161a5834d05120a2c25384b5069e007c110910f0b021cb401486150c36183c3828a3b146a3fc40f985f1147a28dc52585730bb6091c2af89a68e0b0d2c1a682890516129c25a834f003e08842be910f0b02032c3828ff1056e2b62382cff108860d740148175056e2afc54481f103e6148c50a8ae50d1b1c742718ff48b032d043968b01149e110c2c0868d15a51c0e11e8a788d1b0d2c1a6828b094e3fc45738351154916061ae802906960d34145910f096a06ec0f881f30e0a28ac59d8aa51522013438e84e3048e1aa41d9cf8b033d032e06584d109962c02065cb05099a2d02005c00b09aa134c582400b87661cb42c0800b05720d2c1a682b3051219a4575814d0e062d02035c019012d002e1a5834d14960a2c5408a4700d6294c2bf843704fa28dc25a8705146a129c2578a3b140600d40148175037a091c11281730cc2199433a8f8b0da61a0c37f8a431f76144c28b84510ab607dc211836304f6282400580cb02e202dc346819c80d70b840358a528e5b0d2c1a690d68e0b0d2c1a78a9e8e070f4c59b43b386960d3486b858115020ecc5238703086e294a381c03506ba00a40e18703141201341d2913c8e07294c089806a8cd3004c00f80948767160401a802909c60d2c1a6834f05720a24145801f0afa12d41108a930cd20ecc554466986ba00a40ba86610de6148c5a0458186960d3486b8b05057228fa298c3e3083114362b285088a171bf4284421989c21422035c2af057228ea014ca33225e00a40358219069a0d3c35981e914ee0a545918abc84330d341a786b303da07bc10c911a84373e9c7ec8370843301ac1a6834f09de06e410c8a9b0032003c04a814706a22b6210cc34d069e13bc0dc8019001e1acc0dd81ef03d2448c10c821b087a0abc536421b89a2086c017850b06e21ac43348097012a088c0a3817314be0d4452c450b87322c2c1e98b108437288c1e98a2a84330d341a784ef0372006c007814901dd027601783711fb201ba035c34d069e13bc0dc8019001e1acc0f68ac1012a0d341a786b303da01ac0a48acb07a62b4a035c34d069e1acc0f681ef223500a68978a33224614c48929127013a00a403581bb03ca2b045628b2306ba086c2708aab02f2142c10c851d0de6160456b421995ae448c5628a13009e00140bc8ac106ba1604379821902f2284c8918ac5009e2b04017835d069a0d3c03c8019003e06e42578633019a4034564450b8dfa143210cc34b069e08845628a87070a14941eb83bb158d00a60be834d069e309489280291646086450882410526285210cc0291646448c10c8ab50482142a2c1c34b069a216c13f884c8a170a4c56e421980522c8c10c8a9504820d445564219843200bc893809d037600a4120850b0b560a4c575421980522c8c558824105262b62035c17d069a0d3c6124029813a449c10c858303ca00a45458a9b1582186c3078b050b562c042b9855f045225aa014d123224a086c035858303ca00a401781bb069a0d3c038804b0372128c0ca4583869a0d3c0d8800f0b0500a68928a1302ce) (q (ReplayFast.packedGroup 6 0xe161388930819f0274067827b9a360d4468540cf8c1a129425186130c2e136c2f880cf037614cc89a85910aca18f4477827b1fae247c13483511b023a1c74d8e9100a20e5c62486710cde1ae433c838515960f5c6d88559042e412213dc60d0c2617c42c88269065e23a2067c60d0c2617c4067827b0912141c47888f309fa23aa474c32d129222f412790e08c7b0d447514591865e0c744aa45339dca39dc2d5896b04d20b8c4a3894f03461cca283c1c903be3602244c60d019e184c2f884a921be0c5c0958127223e077c0f08bb70076429a13dd10f04ee23d419088e8819f3b9473b85ab03be23ca04ec4fb094a122404e827b046a08a428380cf1985141e04e848904f6184c26d81e5031632c41148235094a141c1e78da119760f245948db68a0f2ca46da427b8abe13ec13d8d8f0a0d142e68783c9079e344c8a08d148a0f184c30685f112da443c68e83f38b32258a13dc55f0f0e1e240dd84a50982184c30684db03ca07c489a85f112da14cc283863d0a16289c47783bb04f6155c1f990b68a1713042af87890f0e184c30685f112da14cc283863d1976142a283cec11b0a16442ca84e30a0d18f629983c91b0e2efc76884e3074a164486183268a1712942608b2904f714cc2af87870f12142c1e7913d177636d4271804d017609ea285cbc11b123b5c6dc804d09c61644123863d1891033e040821d049e41240fe409d813a122427d80cf1a361374113804311ce333a067c0cf0c26062c65840cf83e20b842528dab1b420cac26d81bb094a130475f80cf178e2ca489384e31b7a091c28591289b5707c426d81bb05c212941958ebf019e2f1c59480bb1b7a091c31f4da196523f526c7cc2903fa00dc6b94c29894e12942518613218a0b24146801b024e06e412783168e570c744a9409d8912027427d84a709ba356c39581fd007a35cc614472b813a356c27d84dd094e12943958c299a360a7c15b8cf91542305a395c61300864474499409d8c2607940f8818b013a44d42b2872b196230a26b9c6131963239c4994c29894e32c46148bfb053e0adc5d38aa116b532ee25284a307ca3ffc2ac8d8f077530a625384a51652450465d8d731baa0a7c15b8dab154230a26b9c24715963e4420f4cbb9e860a7c15b8e571542323a658cf4f053e0adc72e8aa1192d1cae30984a7094a368439589330102087404d825102460c5487282cb1847035c1464933862e4384095809a8e570a7c15b8d731542308a04ec6130c1a17c40c581f109b606ec17084c11d7e033c7728bc7074a01343958ed50aca02ec4b6859901391cae3958dbd11cf020404b472b848e44a433786790dfe025c0418ece89133fb4244855f11ce07240f0872b046a08a465890df19851cae25289330c2618342f8896d221e176c65d8b770e564312499c11316d1239e309860d0be224ca244cfed0912346c309860d0392078465c90df199e089c891448991ce1222285c63f1f1609cc285463f805e0e94026841f0c7e01ba473cfed0656346a244cfed1a361294309860d228617d489c831d11d212244735145a0922dd2477c61307ca289c1dd4489810208742ab88ed01a234fc1d788ef09120262473ccb9199e0c5c12381611f26239a89ccd1b094e129430990df199e44e47fb88e905f633e28a1cfed227e346a499c8f10a7624ca8a0c3e51f8544fe19788f4a23f23d419088e90246447a893c3a5072e449c5e3513d9b0a0e844ac513b80b20e3a891c5f1224544e686283170592036c14651358c261834898c5f1225f0cbc4b65129883e31245e38051224f3b1c48fc3e9123d437e25284a321bd4496022818ca24712942518b7500ae197c8628277221d447e47a83351129447612790a2a21f25b419089528daf013435486b10d563e2c322859b0dad441e2ed896ca1bf093c0da8019043943163098313062a093c84ec08904391cae164872a9fef129c25182c90cbe006c148411f823e03827eacfd5046a089c6e64fd59daa08a46dc400382fa000a32cc26f0cb12d0687f90c4834f3fdc0d3473d8c26437a135c26b1fa912ee25d873c94b705c45a043278986296a169c05f05a5081e1938206a0c305c4830472ba20e1caa599c0db16652c462638b1094cb0d2c532508781524272836c33b210d047608e906ca11705c484550478812411a0d4c0ff0351297e07d8a5ea11b05bc846471d86ba1c7237fc1770dfd3e0601d8f80a1df0e6c1d08d1ea1630d141a481230631423e26d8ff0a11343ac0e881df16e5412601b8096a08b11641de414b808a052c077502d817203ba7fdc4e909d618727ecc5a105893f5e0fc84d904013f2e19d820d14d53ed624390809f4b02047ccc07d04b13e060fa8fd69e330ab41588b76896312c425485129dff01841c64ecd89e20e3a5e4c05d02d506a60d482dc969707740f190ee9683099c1a98fcb20052cfe5e48b3f16960e7c5a04b3f97922cfc5e6839b17a52f265e48b4b1d9a2d025e4cb3f17913b365a583a71dd12d065a08efe96970e8c5a54c85872e0e846974c4f989e0e5c1ca8f4c989f3ca41d08f1c9893138c0cf4c25984a0a8415c8e5e984b32641518c4a97bb2f7415182a119092f7662482b91ca92f665ec8e650572313a5ecc2a3054232a25a5c3a507323c625a0c3a7073a3bba59fcb3f17d20e5c5ec4b3f87420e545ee4b3b83ea) (ReplayFast.packedGroup 6 0xe4e2ab861b071e0e4c00c86c08a3f158c28f48f184e2062a2b1c5650ac6329a28fcc970abe325216ec419167d062e04e818b05ba25a44ac856111e20c6c30b896b0c52147c27d81ef14be20a44a6817105d61684539451f863623c42b0896b0c52019c0fd882904ce05c44a285570346257c4a6840b05d60d5c351864f0a3d23c625188f1040607e426b896b12b20bbc5b38cff1b020e8c6b98d0491e323c44b582f30a3243aa52dc6210b2a16ba4b4c11305ba0274565896912d60c6c17084fb05ea25342d08cb0944f18a40b883570d3e1c8c51385ac92d3027418d818b05ba2b2c170853f03fa065c4b58253128a296c414425385ea25340fe819705c2186c3098253049e25a40b788b9028628e24b4c5a10c520c6c1ab869f0d461a2c32d82c321fa09f44a98319024604bc45c896908e6258a565c2dd0ac323c413a882885bb062c04e8acb05ba1582683cd4b053233d216ecd3b094e185c28c81ef1a0e19bc4a790c105ba0b6418180fd051d158604e818b159634ec18d8d8f1b1215824a7c2ef05c6253a2b0c5611a15363e0c58acb0a3234ea6c0ccff1b022d9a69dcd3b1b130bbc4a440c7818e2c426c3c61b0aae401c00c80af0d8301842a886c11f251ae633886b91f5536162ab8418859f0b3c0db495d8a6a2572565c18b159535ce1f48063071d34be03f8143013532ee7e18d3e95972b2c1f981f70cde155c6978d0307e607dc6ab84fd12912b2e3378557094635cc26b8d031596158c20c838b19752b2e4a48acb1ab535ce33783f303fa06942ab8ecd1a0609ec697c5630abe10646a3427b9aae09ec5ba4d0384f2207a680cb77073234da65dcb6f1fca256e1cc8d2e8ac3158426b8cff03f22d9c4ad8cbb0ac6341425284a30ab20f941e48d029977065c27d8d850b4232ec2d9495b96ce07e44ad8d730732155c0d290071a011aee22686db0d75341e68585631a0a343424a8d07164617644774d858aae068c0d29007129636061cc8d009ae709a44a34d3b9a16157c6844cbb8e3e1ca434486a5058e054c1ab4309861202242a8427b873e34d20c5c18b04f6136465d896b05de289c7584cbb8316027413d896b1fda0bd44a685a112d60b8418d8cb190522ad6314817114e70d5c3c4ca730d3d062e0c5827b0f1125b635283568f1313644a482ef12922b2c75847018c360a34145830501ae05aa0c5c09d031609ec7f6894905c2158418d866f0aae09e441082f5103a168413c87010b66055439386cf103e411c412478782ca3df40408f928e030d5c34f8723159616d2193c37d089909ee0c584db0abe0c9c4b5827b05de1c042af82ef1052099c4a28557144e3a245dc807312b23b341cb8e928e03157c55a8a271d1109ee4b5827b11e10c9e04e818b1fda157c4b582f5129a1684314855f05c21e1c3c4831b098214fc414826702e225141ab85570d461a6c4af864f0d9e124c37b8327080e147e05380bc864f147c053855f01760f84270839f064e1bf438086f30cee16e429e450ba14637120c5c09d0a1632c426c8f5f12d6184c3068595031625b2658c4d91ebe2524565c59704f2208a55ac3a512b1289e2cb896291eb0e7c1d28ef08a17027428588f492df402c03748f59052099c4a2855712be101c4b580cf164623d42ca896c8cf3184c306867892a312542f7494984f220aa48fc6130c1a19bc33cc1a3049e19e42f7814d01260d0c00f807f156919e612786130c1a185c1a28349024619e439f450b813a159428585d50692053447a82790b2a20aa47ac4db094a3c547a78f5d078e45047a1467998460c62337c26904f2206a285c6130c1a23bc0c5c5ef019f053404c409d813a033c0c5850b046a19e43378cfc8cf308d426c8e750cdf09c4337450b8c1a0274067818b0c26142c33c88f506a217c48838d0c91eb183430985f112da0e144b546798c1a062c25286130cf223d426b85f10a6a09a41a8894919fe155c1e48fc31a0523d633c818b06a2342233cc60d0316184c30b8cfd0be214d433c826912de2524175895111d3068c52f450b8c1a184c26c85f111d225b44b5838506a2176c75843db87ca03420c5c6130c1a17c40c5850b046a23d41ed896d0bbe176c6aa8d591f2e07dc5bb8959074612546a543db8c2618342f8818b0a160f6c2ed891e92c316842d9495592aa349c1e58d2092ab0f241e98d3a923f08d4309860d0be223ba1edc5610ac623d411a82e10a7e35647cb81f716ee247c4b7895d04d20e644a485b50aae1c9c4b086cf07920f6a48fc5631a96177c24a8d5491eb08d489782350a6a19e2285c18b0a16346233cc27711e9142e26b84a50a150fce13c82771009062e26c8fed03160fcc11a82290cf236ea1f9c6130c1a17c41f948ef84f220b21f9c3f31fda062c6b9859087e7136477188e907e625b2474c2790a6a20b233cc4a51ae62ca2283cd9f038e2fe2067c09d0a0e033a31ec7230e21141e309860d0be20cac89a8279065e20b2067cee109b2346a04ec0cf013a141c309860d0be218f2337c26f05de223a31ec55f04de14ec44845339052099c4a245078abe183430985f112da25ac89a83858b2a0bbc73c427b8a062562067c0cf013a09ec195838489130aac6ea43858c2e12a425386131dca39dc2d581df070a062c14c82b11c8a31a40698aa1051a06a4013812b062e085c138825f1349)))) (q (q (ReplayFast.packedGroup 6 0x439c285482784be361a285c50b015202742a5854d04da097c65d450b8152100404e90e7015202742a5854d11da3092054c09d0a9a02a42888804815302742a680a904be09bc402883d1b0e152c41a84a3071620e441b837d06de142c2a68e571b9902a604e83770152136c04e854d17d220142a584a3092a0e2c49e8b2310422094411882d06fa0dbc23d8eec903720ac13389468153128c04e854b0a9a20145f48377189e184c29f8617092a395c49e881b1042209441180a906fa294c1b78eed103a11c423e82f520c6209c6dc87f0927b02742a5854d0c2614fc30b8267127a250449f80a706fa294c1b78eed126e11c423e82f520c6250c6dc88a89caf42e41ba820303fa003c17a81b897d324ec133881e8a17136c252836f0b2e2fa4114850a9b9b347c1198ef09b7310b47bc4db786ee2546306861312a136ae19085bd1b43164c2f1414b81a6052a6c4c0b502d5361e13788329b0b1c9c1be80f5225535ce2cb8595125134ee3008ffc99ef021410e4cf593d6165c4ed46c9823a1b248434cf1880602a4529c0f514a5331e1d78eca997723f420188fa94a70df42d18a5291db23b413284031279309661288ea996307540de8b84990b3a8474583971cfd313e6b9913b03f930a66278f1307363bca612c265127523b6476840311d52fde0f081c703a632da5f4c4db1e292f76133893c97b3123c3494b15803e006c05a4805962a201413682651035201658a880504be201a58ac27504de2c52544c0f5089525165ec89451512356231ecc251a96303c1528cf4827f04fc6c445678ace18f42da4a89854a0ae467b4a7b872a34a235cc6b90bad294e83b83e0949725ac6a34a2785d62582337c6c10cdd286e6278f0292d73214691464192d607840ea8b6e801b1904006496b9a8e074c5f4495386fa167c226494597b2305248fcbdd19e123be0ad83e08f0f1b0433785328e870e941cf8d1e8e572dbc69183a51a8d0276255809c81b7036c0b547018e861a7233cc5df0bb63ab2339c4e7071118e60978127085d158608981fa87670ecc330430984f22082129cbf71e220e64793425194f6199204ec2530d82155c20c84a9013a0b74129863906121b04119822500e615842ab896919620942184c225046608c40c186c10aae1064360855712d232c4184463984e2094a128c0370c36373404082510ce50e4e6e98b8b074a370a184c4a317d63b546e6824f03fa135c1c98f0107323c6a129c53f04a6019c184882912b2099c0b889450aae257c053840b017a191c36383e106fa259a184c25305ba027430b866f1a06155c08980731d9a23a420c83088ac300dc03f902721b50c2633785570ac209140dd81830982054418481fb09ae25241758e7f0c7200d450d46399afa3a2c2ebc4e714a50c260f78f6f055a043c28f425385ba02740c183091052099c4a28253040607e427d8197034625ac4a686290b420bac4b3863921e5094e41489590aae1064170855712be102c309860d05ea25344b585a104a613ec513831b2261094e4b582f5129a129c12981fd1852254c145872b04fe3902184c66f0aae1064681866f0aae158416e809d0306129c184820303f213ec0d1894902a216844a790fb0bae00fc48f43099a0619bc2ab856105ba027425382e1129213f417a81510b42175c1848c250e020a3405590d88baf189c309860d0a7e17c447785951dae2c9c7a785ad0bae2a222b0c415081220820a8c279103904fe0c18a4b16ba0a845d4413d827a054409f43f3806205ca184c61b028e431c08180ab00fe05aa16ec56307e615820f3c38f015e3e4a0c5cccd00c6155c766409d813a062c16e86791da2079c01b84a90c361b0465d81ef06121e1c6dc4cbb8d82155c20c86c103f6093c6c280570aae12942518d8712d20e3c1cd8cc683cf079c36080371b5600dc4738f9296c3077c0e28cb68cf30b740c5809d094a128c7688fd70cf2135c26c8cbb1ae634ec6d090a316c134ee26c84d7094a155c72b4cbb89b2135c2528d871a7612942ab824f1b6e0f3c1e08cba8cf3080c0208fd7094e19e43604f6f9ede3a8c2af8ea08d8309c43604f9780be06da7c8cf91176a07245bd4f9183c2071c6bf4ed18ac6062a5b0cb611b6e0e646634e5d83ba07145af4e579f8612544aa4e459aae2dd41d28d2a9a6f0a945ff4cf19a6e302c1528cf09b6f36dc6954cc7998e08a469a496984e225a26eac083012d158e138856285bb044c16e4db982d636ae05580969a77135c25290a316c234ec6d08dab074636de1148cc49b4309c46d04dab9fce2dd41d18d489b43097c4c54d9f825e0c6269fc53b13d125564aa8d3f1a560f1c6a94d859b3e355a666c0630369329e5af81c916e50b3e02f82ce85bb0b740c5809d04e2329c6c286c084f72d8413d8229199a0e7c6634d9f84523332034c4e3083e01a42844b6196ea08a45b04d8f9f2e0e8c5bb4d8994962dda6c3d11d1a7735241148cc8994f09c436085570ac625a465384d703da361c4ad8cb184de100c439495b96de256c6914ca78aae07f40d2824f1d9a09ec1148ccd19920e9c5b046338b2a18ca184c16106123e4a565cbe117f20e5c5eb468780c20e42303c6870c0d23c6182828e85bb23c404e818b09b2136c2b186c103ca155c4b482dd09460e4a4b4c26f10d11b06137825f1075158e137826d1029) (q (ReplayFast.packedGroup 6 0x15b40f982e109f6183429f82f514ee438c8408145029a21d41218e3704fa18a47b787270e3e1c8c36786890e8212442cf90cd0df221442dd884a8e83219441c88710f022202098c8830ada13ec17a8741021621cc2a582e102a2186c309860d0a7e126c49e88e5090a19a478080b502d604c44c9c33d1b3523961338b8312e51d0627d88e50636152c170853f10ea18a47ea8f6f02de1c9c3fc87ff0ff61fd436f874091cb152c27484fb0716152c17086131b36239243ac86b107a213c43a8cf11109239647286291ede1c9c36f89931faa05bc3fc87ff0ff61d043fa4993865e0cb440148e590d621d4442887d112623941be85991d9125ce0b8862904ce25ca4bac5a112e924f613390d512f226344c9893d13413f563148e570b023dba444c2690eb9220e0f982e109f6186c306855920523d8c441810b05ea3f54444815114ee153c3098243153e048c18a827d04f218cc2d8871f0d12433476cc26712ed220e0f98559205218340a88f630a9e0b8427d861b0c2629dc088810b05ea220c444c143029a41ac0b548839106090c54f8123062a053c13e8fad090e4224448888910f618cc197841d1db142263138f6f0e3e1a24866882f84d220ba835c3ed093540a627d81f703e613a428984a720520b84309860d1ec6262c08882f51faa167c83585ef0cd23c0424a828d20ef0e4439c506b84f2411e13388c5134e1e0c4cc502985c20bd47b18ffb1106167c813c2691e4e2002805c83f04d222424c5c27913153c9e0b78f269ff71fcc417816f0b423c9a7e6cfcd10d13f967ea8883910620e27eac26704f2267a441c26911053f3613488329ec73f347b1826713493f367b1888e9f5725344004f6f8b6625842cf88489e4f0cb45134f1b802a008404a4cf98c2e12ec16d8cf920513c0600791149dab19a4147498b84ce262a768c397043123c630d861705be05ac4788e958c36036e06b80da94ef184c306848b14ed07ae16d81eb05bd02260448dc69d1713f44a24e578c520d5a2b3c4fd0c4e159a67cc025051d314660b82a519f1270e0b78a270b3e270a539c2a318a1289e3148a7292e70d5c34f8723144e16c44b9859312f538de309823f062a371a6e6c05f1069371e29482209053135c4144db989e20e2a6d8ce7918aa0a9471b4daf8c26361e30685f0897706a425d4d858b3e1b923cfc62906ae1a7c39189610b66167c3cf48d1863a0cb419788d09a070bbc4d74cbb8c5218ac4f34cb58b263c3a2acc61b0c2618347fd8829094a15624e1cbdd023604644e14c4f9daa3ae41e48eca98530f2474a4385865e0e12612c16f065a2534857813491cb0cb419788e497bb05bc196906b1299209607c810b1049294e529826917070cb419788c894a70cb419788e2928f186c309860d128d20d630d86130c1a20d250dc527077525b67878f5b072e3c924b3cf2307323c2a4a3c20303fa0bd441a4825904a259a439c61b0e9701fc03e816a82a305443a588729283003c00880b491df01741c7487382a22012370c59f06fa23bc226427b84fe433212fc27b044a08cc6e98dc7073e2e2a0a8c25f02a209c4137888f0c2e1b04474884d0aae25a42d082eb0c5221cc29f832b1106100c193ca53064e05544b686e0906b40440dc482589d213cc100425f82a2152c2a685490d2a209c1c5882505ea09bc12f883510720df417789411d2520962a688270a9609bc12f88250c5220bc41a88390b420c9c36d871f21d225062a68597106d22b61198dbc904b09bc175882e9043050404d481d851e0b7a34ac25f04de20f217ec69505f904e62dd8479023604e22a8c019015e154240dc0410af51e663cc8235044e36c23cccdaf045239da3a4c229198511ce196847285b32e0c0e98cb482a3054416c881a8e83168419347398c7a04fc1ce891e8a6716846c28a2685b305442998be90e72152c2cb82d905de207216cc533128e05442a58be90e72165c41082ef0c2e418c0d48a5f02a20274306882509361d243cc82d909161d0445648258c2e418c0d48a5f02a212543a4879916460b62410c2e105ea2076314881d0b4216bc39386df10422f741338327128120864128820929b05bc1968356928f0544402466f9852286a299c66f02a214ca40ec93704ce2072456c3431cf11e0e0b783351fd216044a347818806421a3b3c4af096a1562372c493023a16fc37247498a92151c0a8809d0e921d9c13387808ecf15242a38151013a1d2481482670f051ce649f8267104504e609c87391ff91d06456831b0a8e184c6128741065a1d9a3a0c61b0c26185c814874102fe06044a648ad865a0c7445642d9868a164473c41b585b60b6407f81b4984b0a0c189909d062925364a682de92cf06e4100495f905208024a6c15f063125260be818105b11cee29490a28dcb1b9439d49439d4a1254756482989d2144a337c55b0cde05462a68151128620a24a3c6210b2616ba4a1c1510e96155c2a6895f014e14fc30b88e9129a25644b3893d8816294a476c0170046026a184cf7d1f9905463a585570c2e340c4a488e902a2168431384fd06120bbc4b087270dbe09e4412c825064f03d4193482d834a0192415c18106d6163425f474b8a9a0b722fecd33073234a22dac40b014e294a2d8c5b50bfa16c23a4c74b0e9212fa285c59f0b6502a684481dd21d5027604e80a90802) (ReplayFast.packedGroup 6 0xf341e18e028fbb1f743f1841d0fa90ede29383b697270e541d08ec491cb3d5c21c8ca890ef21dc4728c1890ef10dc2218c108e0321dc3808e2a970b2e14620843d18652e16220843f1c1d271e13282771331242e175890a90e3271c4384b7992320bac4844b5f971a37b40e78d6296bb0dbc27e83af1df12d566f68de5074a2e32557c3a507323ca253bc5030a0227ea4fcc17f02f6090a4e3cbf71962329a4e1c8ff04d224924d1cc5718c210dc62d41d783ae2de2269c4d31c6925d64d1897516e62d7c0e68b6692eb25d40ec81bf170925d64ba8bb49347268c0f181cb03ae32da4d1c9a3195e073c68449a383b607046bf49a197c60f041e78be4930335241e48d3892f338d42218c3e92eb070c5bd463f839e18fa4afc95f088610e4753495f9d1210ec7404947928e2d3c5aa843716b9251e4a3844308722fc24a3cbd708762f3a472c4391a9d21c64728b9910e22d8a472c8e51ff232b2472c1db038235aa449cb9903b22d8a43bc8771c55222e61a8c3b078e30ca43bc43b0886381a438c1db03862de242ecd25181210ec696484b9096381442e8b909097212c42e83951725212e4258b9490bb0e741d18e0090b321645ca8e23074a381242cc85907420e9c5c8485997320e8c705485590aa2e645c9839717212156878839f074a3802427cc7707462d623fdc58d0ff521362668fdc90970e647084849878a0f3c70148459b4a08b466c4693908a1a4c70583951c2521167028e11072e388a420cfd712bd20be4f382eb1359209664283a1073639ea3ffc61b0feb0364215474f89fa15aa3a0cc9b086e31d239cc62b06b50b0e2d082c28e033ddc61c469387360e8470044498b3e1122347c20d02460cec18b424988ea0922303c20d067a090a2f2c31d138d14a6133898f132a261a1f2c11303f90c9e1978327129906860d091048443044439c40898a4e0f941db40858c3614a41108089010a05aa2c0cfd909d3055c17f43f584f22392124c6250642047412485e4864f120438041a18b02296a028c051034106a64268740804b054430b802507ea152c4a38091011e0c9c17a80fb14ce06a441780b50952439467c4327928e05441fa8025064e090442c8870864f0fd401283770802152c4a386130a8e05447e1888d14ee023c29f87ff047a438427481830d1e181c1938267070a1fd2193c70f064d181e0c182e1064e099c0b887f50b2a441434f872310ed0c9e3148693064e181a274c289003613a2303c841108a212c4128848864f165419786290b420c9c13f85bd155e181c15d4327864e2152347c74f11161c3c427889310ba22142dd86250d1d1ffe43882430ffe048c6e34859811e09040a187fe8e9f099c0b8874f12f2260488189a0864f16843148859064e214a446c4871f9121de133862921d225d42d748519cd239dc1e48e6c8d2718a4428887710be22342d08493063a1a4a412c4751b090cde01b809482730cdc09c47f7890211dc23e89f88acf0c8419a87f687eb00940a8861b0c1a159c2008f63093620944a38091208205141ba816b07ea268c209898b0c6619ba4d1d00b1f9a165433743f589e20fd41c5456782a2159c53b8947804a251c439882581f6042441249479e02251c04a45678ace09e47b188e51fca26562ca862102e20bbc88289738b0243a22b3c15112e602447b1900b0b2a159c43d847b1f9a0dd41b7897b9e0612547874973804a25cc7b18f0104f2251c04a887301f62134173897a928f010403a894692f73d8c7f2859f208d25ce7b186292016159c4008a5309020bbc7d5869f0d3a1c8c38d8d3b14b5159e7b1900b0a7e3f3429a859505de159a4b0cf4f092a3d724a1c2b3193122fe13c88be927b1c7c52d48e584ce269a45fc2671331220e43d8269106d1ffe17a854b0a92186c3ff81fd00e6041c6c448758c26183412085f090e3080c0fd80571069213613c8ed8905f185c0d49063016a3a540134829840607ec03981b88fff186c6e6903303711d3e13389a889d302d474a413184d21fca012c13109d21d3c2b6860d0c2e297c07d87ff03de045424d8025222d1d3e27481310e9e1ffe30b81a91292297c07d906303de21cc08a803f01a641e407747fb81be10ba394c4850bdd1a965dc83991d1115664ad82af0a673c0c78e839917d913a629f84e90a66152c49e82ef0c1a14cc2b6849b0a9614fc274893d09f6054423786130c1a14fc0b882670ab229dc24285f10c520c6c19e8781138622fa2acc2670fea0cbc4b9453389d213ec0a88f6305de3f942cf827902e2099c7938a27118a0cbc53b89a689d304c427d81510c1a1c3c274856d0a96126c2ac86291ede1ca4352894d0a6629dc0a68385105d15662a5853f10e913a6387813109d213ec0a8860d1ec6156441485130c5206247f28f6f0e3e1a243fd849b0b3e1d0407a8fd904fa1d7c0a690271ff51fee309860d080212541f285ef0df23a744a183c71d111c3e177870e8feb25ec4ca898f0b6a268a299c6290ff21fec3fa85330ffd20be314886d10a221dc29988868f0316841758a268ce701443394741905e213237cc5950b2e21fa098c8830a9615b40f982e109f6054429f8131011e1be417a8a77210205140a6893d048638dc13e826702e225cc3a0832f12f51d0631489610e3e1ca434486a5219a44144d146f982a204c404788830a96))) (q (q (ReplayFast.packedGroup 6 0x24fe0058ab1153624f44428b010696186c307834d069e2bf42b9855f12fe09fc4bb48f7927e2a6c49e888506960d3c4ee89e103ee23dc47c49e194c2002c5068ab091ef24f40058ab1153622141a6834f04fe23da4eec93f00162ac454d893d110a2a2c443834b069e09040fa8ad905f623e249fca9b005206f40e48a6116762bf249ec887047a2c04382803f01020d3c1a5911115de0f2c7d58af8910f29e45808a9b06960d341a78a8b110a08a449c8937110e435c49e4887869a0d3c49b834b127228fc443893d84fe2ac2443c34b069a0d3c53e8af5160a10ec49f48858052091c54548818102412243cc0c9087615fc21147838f06314c21b8c4c8f07110c21c8e608d13010c04a43b3876605ca2c0c2e704fe16842de893d0d121a442c046fd96f202cc79446f5824a121c0a746b7869e155430e45f989da0e2a096c4850bf104a609681288b9b178c83f8e568b1f43242f1457185d61e0a292c12f07de10b42924565825e14962e883148a0b13b47ca44259456276a094c129004d0fbe0979066876b17242e684be82f30ed40bc83ef166215941e68afe87df0fbc1e683d120722c0a1f7d039076a409c57d43b5891e12441da89dd082222021dacf6f090a12441da83ef0822278c2c989e087df221c2c98884876b274c208887882f33dbc20084fb0a4a15741e78179084a15941e28af1010612a457b83b51f863eec1f78491092e121c5028571148210ec4f943b5895a149c28283b5071e121c7804505891e12448238a008953116482284b50851109625483730a4a0f3c81941798a4a0f3c0bc8565206505e629283cf095205e41cd83a715da0de450e41798a4a0f3c254817906e62bb20bcc5250aba0f147b783cf098a12a41af84e107021adc0028f9f0c761bf4282817906e62bdc5788083084905e6262837315e2116488487fb15a21474559858f02f21bd2292c5250acb12a41b945259faa2c0c7b784fb0802149421b8aa706ee15944eb45258a4a0f0458e4525879a0eb45958b351452116425a90151ff629421b0c4fb0af101ee249848f00f614941b04fd589520e841b98b02895341cc2544fcd87e223ba254cf6f0952402458183c515e23f547e68afe95b70ad456d4fd59ede12a48048b03078a2bc40418fd509f61374825c0410129411e24b8570a0670f4457d502984460262804c4a915f60f4458144a989524022813c3cf166940261e783cd16692936099809889533dbc25484c1201229340178033079e0f045288a2d163a05247fc500988de12941e783c11451281601f8095010601f403f8a0520853fee2218ad1891e2752526c43706e240241b14a29966a2c748848b2a86c7123c248857f06c512a62548ffb07460e84514810f022629341588ad09ff712a42518aff07360e9c5768f9514313fe601b9118895312a458183d1078a2bec5788fcd9f9a3f560a4814d14820adc56d4fcd810613645318095007e0ae452044258afe123c2488425019229047e4c03f1f57052404a4a07821e2902254c3a3072a12ac25484a509460f3c1e08a07162628b458e8fc307e200dc02c86871f76020c86580269edf41cc7b78b068703124c24883809eef03540134f6f879e2d0a510c4d51441012602484db1f093d5e2ed84cb0a792c3e01d8b0e8e3309d43158718948f02345234f2980c63ca2677c09d0aed284e0098a12988f005401080968e873d9c0dc45fd99de0ae41518c468a5b14b43a185fc9e5313e41c7452d96e62dac1cb8b6c86170c2c2964cef98120a94677421f8a9a19ac10f82569e3b12b425285168d2f161c145413b8232420c34b813a99eb33d42cc859513b13b6676c87d90b2e1fb276cc5990b2a1f5a647cca318f20f1c6474ecd847e0262764c11b027516162c485850c39087e055821e9d4f401c27688ef00c619aa74ec1ed205525ce0b8862912e60d6a74ac5c7063139b6199835885030a041624d3784f21ce265fc4170a9618c42bc46058c0a15aa5e7cd37197d240e31685768e33150c0528718917f39b448182671029220e45f888289e72f3c27981d9039a32b2654cca912253a4e1c58db91c5713d430e4d739ae638aa33fc32f0cfd262e4c58fcc8d4b1a947494e818732383a736c27904d2201a71bc53704b6155c6dc4e2b924e166449a4e13902e09e44984e07837a07446bf482d80e620b248ac915123535ae0b883588cff0c744dd424b8a86092c33f874f8c4e1d3a38bc5410c4e13f42b587110e2e1b746b54dcda09603026c2c0fb022935ae36786e09a9f13bc2894d3b9a7609e41378962903f25a440f827912b134ee43d8271104534e627e85b291cb23947894d25a0a2031267cc4af11dd2e165c28e091c62110c61d4cf1887e381a666c40d20b92f3e6f68bcf19a9245648a8919132a202a65bc39100ba0fea658c05900ed32a649384fd12491e263c4835a994f38247148439187513a634f869b0d161a4427482c49937184c3048572990b184c3048c110ae5316e54f8242987303ec16f4c118a1e14447e248e38642238a5fbc1c503be362a412cc85104a3a141ca8e8e97e307140ef8d9685a7035c169420784c6081a2a2c54520d12de627c8ccc935f149c8a0437f86be0dfa38cc4150e3113ce6b581bf19c90ba65bc82f305d1062e279818a85d30ba44d74be587d23b325e7c1c31ac52e661e28e7c8787) (ReplayFast.packedGroup 6 0x3c3a236c6fb064a115423d87630b2618842de8f9f1f1a1dbc248846d0dee14fc1b2836706d212541fb876b0ed2401237dc3250ec63e7c7c690668d330f044b0432588aa11ec3b1859306ca0da419285bf9e7e3c3c1e48f5c864b0dac22a87630b261bac1b2848d029a0524192901e88db18843978daa88ab1bac1b387e109223e7c3ba846d0ec6309c3ec83690dca1edc3f384550d321ecc3c887eb0c4e16fc37d87cf0a7e12541fb47b78dd63e7c7c687748dcb11bc7b88f6e8b7f189c372446d86d20dac2db85bf08da1f9a3d9c7d90fce1f243e247918fc20d941b390090f9e1f14201836f06fa1254774477b890211f43ec4755965a3b3c75f83c71db9003600680708dd7008c375801706d63dec04a46eb9f3e1dec375846f08e2381c3aa876c8dd71bac3b6848b1c0e1d561a090688dd71e5c3bd87cb0eaa122c3bd86eb08aa1f243db47558916194420087c90f663d443c8908b0ea91f263b1836506d60dbc5ed8f05083a1f2480487dd096213f478547cb8f2e1dec1b2836b0ede107424a8f050ed30dbc3b447b98f9a1d8a372c5410dc91dee3bd8797a0823b9a3bdc77b092a1e5c3f187d30ec60d941b484b10f720dbc27e8f831df11e5e3f187d30ec60d9425887b906de13f4788477b8f9641043b8811921561e5c3e9862f0ec611f4314831f140615dc13280250ef51f2e3e98023002e12543e580948fa3107454447cd8b3e1f423dfcc99086e31c23b9c443029232223b1c77320121f343eb87630f7e3b9c7c687e5092a2f6a3b1c7db0ee640243e68763080e008c1b2801706d23bd41d787e50fd33e3404a47db8fd21f5a3b9c023002e1dcc3ed896d0fd91fa61b787be8fb71f5c3f485350fb61dcc01180170ec60254209814920e91f6e3b98023002e1f6c4b6d04101291f6e3f487d706ca0dac3f6847b0a6a3d4c78684371eb91dce3eb87bf09623fd43f687db0fca3e343b9847f092a0d941b3836b12da354c0878bef1cc20e941cc8eee9feb28743ed87e497b70d941b48471075e0dbc77b47df97a22f6c1cb8bf28fb71efc3eb836506d611c41b784950fb61f7a588c4c7162213847fa5071804a0fda615cab30ae5309e2cf87e097ff2ffc61382a3185508b66d18cd5045a37ba835c2ef14b541a60118017012d419e2cf876e970306f45c0505186fa1512823c62b04d215aa822c5bb0c4a178a819c26f1405409e0918310a02b13540b9405189ce0142506c26f141913ce56884f29eef0d9c1b48f76a0130d9c1b4854b082e0fda50ec4851f450a6e50e829a9ff704344a24fd585a206da7d5c61704ad3c8e1b4836b0f4a0fbc3dc4f219aaa0a847314eef86ca0d9c1b58f231dde10c47904f2f87923cba7d1c36906d611927cfc023002e3e5e09980949f1b121c7b84f518aae0d9c1b480b307fd3c7e2fa86130ae5354e1b2836b1aa63746782843b18e9354e1b3836b1aa60e5c78f843918fd354e7a88439194108be6e8822f1aa5374611582371ba13dde2a583f69de3381c3e58ee78046005c04a47db883a3c123e5cf71110e0d941b383690f660dbc7bb87cb1f1a1f6c1be8ee707963bc27c6c36506ce3bb41be87da9eef0dbc1b2836906d611c47828ef7083a0ebc3e447b386d20dac3d987b908e20ebc79b841d0f6d3dc609290d09edf11ec23887e69cc30d941b38f0b17a2384e1cf8eec84ab02cc12a4e07800e1f6419780071db23dc26c4c58908511bf637e82589afb34b474482ad18f534e66348d1b05723b92692cd25056a0a6a692cd2518320a7c6014d25853a0adc67d4b8d8b0a10ba5b0c0590d4d226e13388fa9133226c453858111312b660898ad195a22d8456c497786de0ea22fec5fd12ed1dde3a382670eed27163a58d8891c713545c648cf91c6233c19a89c491c70c7c4714c4da19e286c6264ccd9002099c4624c4d81a2095a5c6c03520e20dc2582ce1304ee09d44474b0190f609d44924afda19e034257cc3cf078a3be257ac26504ea20da108c4b504212bbe13b826504ea20ea56ccad1195e07246844ad183aa381a560c1c91af92ace2a68024956302041214aa789de2a6a2b4c4130ad12a6e07d8f96951737841508c4092ef25dc696421184221cc220fca331f1a107a53ec3e31e512986523901d077128fe25784a70a2528c60db86b300b60962511ca2307c63e1c0078011225a0e3a515c3e3071d28a622c842e943b0a8c15a82b918890a6e14d82a10566391a14dcc6b0536314a50bcedf08863aea506c17106623492302c59f1a7105563818704818b12bc2538516807300e47bb40bf817e055406245b38c4e1a7c35087230e2618142d94a05814e3332500c3c91f450c0618f904d02320c0217fc60105fd268e1528ce8847314ec11c4581864a16020dfc1bf03822e320ebc1d71ac5116e22d842892bf257c4d142e584ca0b924f0cebd1d720e6c75a49dd896612ac2894977830617f472782a118f525c626684c709a23d7a49fc4b30956145249ec4a3072124de25684a50a2523de1a786310a9a1872443c4172101067e518819e910b0d341a7827f126d0676014834b069a0d3c54d8887127a2a2c442800b156224fc47b8a17038e06741208ad905f625c447c82c103e62b020ceca9b005224fc47b8a17038e01340058ab1160224f45458523110a221c1118a61099e00b40b986610cea3e2c104827f0339)) (q (ReplayFast.packedGroup 6 0x51c060864d06e61a844aa8353055e2a2a2e4c62520c1109e2e484271ef101860308bc88f930234297821c8f8f029c137817120fa0ebc2ffc0c10bfe427c32347c59a3a0a9467647bb8162009a18cc31902d6093481b47b984de202a01ec05900791ede0f98fde8f6b032421147b380fe20821f7cfc307dd1ebe8398eec89e313c471541a185de068200bc01721a5084600b82108073005c01c43b5802e0ed2094c01702511eb600b8c848243005c09047ab802e30423d4c0171efd1e9e00b8b40834f005c0d347a5802e41e23cec0171f6d1cc600b87308007005c001479b802e3f12348c0171ef9009e00b8026897f005c25f42c58d3e1a6c345869105890c2600b834f1f4a0c2486d479781a229841db8f988f2b268c66944f3822613ca3c9c4ab0966145a375c1710dd51e462a190468f1f0cf4848478d863634920dfc1bd037d181631386048e3300d4510428182e21c62078c0f1050112f6057882c897712f425d478b806a405222dc58908b51e160b88d3684e30204138417982f229123bdc17915e51dd60bc8b208ee705e4534477182f22c923b7c179162d1db60bc8b268ed7005c12285e7183d0c9e31283268ed30db44d0476585de3c9a25dc5a509751d8e3128daa8eb743bc4b5474d89b2363a239c16f08e51d2608e8cad19aa072c5b147358bce099c44485e68e5f27e462346fb882e4102375c26706b51b9e0bd817d09e6044c43846c988ee1b22372c62f21251b360bc8ade8d8b0f2c5e8469982fa05fc6b343439d2a0d0a2f3c17f02fa179c87f8d67219e3c6c306841902f605fc24d8a83188d179e2f38c468beb089445645e98e92346a2f3cf1b0bce27e41a0879d08f61e4a2f3c5e70f1a27e418d83410f3a1d342de81710bd21a7438d8ffd0f3517a6197818102fa3fa417082e305ae1e2a2f3c18102fe0cec81342ff927e13ca162c2ff058917862f485fb0bcd16fe0a485af8106417a2c9c4d5098e339228dce27186e12de15c8cde81d300cc06480e906e100f601e8076878712dc1e18e190782382225bce171c420f1c70244b195de22fa236cb0104f209dc40743dd87ba2eec1cf8ebc87bb0e641cb8bc486d713441b84369873e39ea1b2c64d0d420d4a186c30d051d09c611f830a84d72ebc1cb8bb484d30e641d28e8e83af168c3e8411d837e075a011c59705de25ca00bc11d06d20dac134801708023ddc011845107de1e9c2018f22804709ac134801704e20f742008f770ec60da41b5848d08da0d9425880231e7112c61b4836b086e1dca1b2c36506d23bec2c987cf08061f12236c27104d609a400b84011eee1d8c1b283c1078a11b42c98f1487bb10048404271802e10043cb4023887205246484017802e09ac138802306ca0da41b583dd092a3bdc21b8f3687bb0d941b4836b1dea10dc796402386d23cd424a8f3e802f008c00b87e904e209a4804826b0ec60d941ee846d0b2625841e4897a88db1f9c1d787ce87bb0474134900907ba1eac1d787a684e309a4135811d08de11c423e82711de23e8c3d5833f0ee111562e3899286cf168417585ae84d33b9c1b58369023a09a43d683ef04d61d8c1b287dd06ce41043f585931eb23d1c1e78f0886cf0dac1b4811d04d21eb41f7826b0fc611c43dd84950f9109c63bd847b0dca1dd2134c26b023a09a4138836708aa3e8c3d5847108d90d9e138826904d604743b183670f5d1156134845484e309a422a836b06d20fbc13582711ede11b2138c5c70c5e09c42f9446d86ca0dac7188e29086e382222ac36506d211547018e1b079e12547e0445586ca115470683c1092a389222ac36506d221241e484951c09114e7178a011c310d9e2c985351c6909a6135811d0ec60d9c1b4836b08a609e4134845507de1ebc3c7859308f614d47a88f2b1e8625841ec87a688ab09ac3b1836506d23dbc3b285930a6a3d0c34c8f1488a7047450e83dd0f5609ac08e876306ca0da4134878f1ea212c43d28b5d0f4d0f762e38271064b18bc2f84271867a0cfc476426b823a1d8c3dc87a904d61f641ee87d50c4e11b43b68325067a11541388784864b0c9413c875a864b12dc1b5836907de1f4c236876d0b8e0c943c284530a7e150c848879488a718bc2fa849508a512de20787b488a7123c1b2836906d6385c70f8e0508a60f2428d446d867e122c703445586d60da41f787d3067a0c943c243dd823a1ea413587d90b8e264c3b1862906d60da408e87a907de1f4c3c283dd0eda046c23b833120661d6a1eec78504d61f641b58369023a1ea41f787d3004612dc19f9057043a3d443e383af07ba09bc3ad43dd86d20cac6fa4325823611dc1988a0284d71d8c1b4836b023a1ea41f787d30f7218842ea832507ba09ac80487c7075e1d6c20384951db23cd2135c5bb091e1f543ad841302e209e4135851b0f2a15047a887c687bb17541b58369023a1ea41f787d308ea3b6423643258046005c7cb836b06d20fbc3e985350faa40243e383af0a761e143b6833b1c0e1d6c24a84071e6a176c765411d9f3e1154192876d1f1a1f4c23a85bf0a6a1f5480487c7023a0ebc3ad86e7080e029c32686c50d9a0f741ea8171017a0e643da45bf88aa0c947cf876d1f1a1f4c23a87b90ec618842de86eb1db2178439a872305de16ba236c36506d216fa192c45508f61d8c2c98f9f06ca0c942368f710ed2) (ReplayFast.packedGroup 6 0x18b4873850f044a08cc5b483d9017621823bfc0710446207c2b181fd0efe08d45b483a3073a343c68884d70f951dfe0388b7507460e747f387cb1a691cae0388d15046a352231fc3ef00e216ec127863f06ee15dc316870904da08945b48d15017621ac40581a303da210c1758cfc844b08d45ba8d4901760892384c37700e21cac38483768c7f01c431f89690e121cae11a8b691a2a0e8c3e6463f80e218fc4b4470996ea35241d187ce8c7f18fc11a87b71a3118fe5ba8d49074e355a2f4c161029d15ee395857b16d60e9c694457b87420e8c5b94315828a05aa119c52f077e08cc231852f1ffe08cc415831487df01c43e285e8871f07b481243338eb2303a119c0810a5e3ffc1f783be84633e948244225866621b2038c63f046608c41128dbd0b76088c03887090f62433c4408bc707323b1c276838f0d0e23bc007855121ca15ea384c34f0e5e09341278309178e1ec4277808107323b1c34387091a7101c631f8233046208946de85bb048a088c3ce90cf1b1a06f44408bc7103e3a9c76385d70ce2190c0384309806e015c184463f846208cc77082251b7a0204111863f0bea1dfc75f463f846608c43ed8d8d0b763b841128dbd048a088c2fa8ebf0fb22f1c139c26104e618fa3edc2330462088c1128dbd0b761e76126834f1a720204384805f0f391f661118233046208944408dbc8f7309b43dc47d79d8a0e945de47d584de218a3e9ce79057231523a8c7511dad1f467618bc107323ae23e7d0391a551f3681c8d0e8f9713b428945f58086239a2ddc32b0b76088c68d82291986428c25287c91a260dcc2fa47c5844e08d466743d99a260f6468847bd9a320e945b44107820e1d2a3dbcd15074e2da2130c04d09c6078401784c704c11ec681c8ebe8b771ec41198225046216ec1118dbd214612b4252851703ee2f1c41384ad20723afc1cc8ec70722003c47347b18466089411882231b7a3b848518081094a0dcc75f8223104e1dfe1d29049178d0986034850904c225ba2fac3c91a1d16ee2dd85f50efe080c0fc87b116d2209c81c8d0f073214dc68847b184662f1c41390391d7e0e6429b8ec68beb088c44085f48f470ac468e45f58b7617d42f447a18e7a0c5a2fac5bb0be91e7e08487958e96025a3c9c10902d51dfe11188048b770d442dd8231046a342a3bec12102d516ee67e82331ced163e2ec85df1bfd046e08d85bb0b1d127e24f87948ef31e6c2f74777855a0ac46744761855a337a094c12908d11d7630586170aed1d6615682b11a95127e15c8a8a8847127c28e842308a20efa3abc26710c91d4e419826510151d4615c8c648e8f161c146446b8e6613ac28b43b5876a11aa37ec2b3056a3102093c127004d040601f81010e961bf404a81411fb51d0685a87359092386c1e08e0c85370d3407d816a842f0a6c3e28c068257085c095908504b11bf600a874b0de700fc3d280948daf11fc36b454f82c23f3c0c2854f07f91b9e06f858d145d1b8e26890348317062c37e8b7888631b8c2188c9f087a31ca218c431086631ea371c741194914e629c895d12b114e629c8d3e87730eec1dc852b08d102a61708b4b0152224a36bc6211b411b0e030838e8c47139c37942198cc6166c10c4515894e14522a1c443226e0daa259c23d1fd90d4e0e48352895708ec1818ff71fa5031e063805080e300b402681c100e1115e0f68a4e87bf07cc1eac4d916110d4e1d286d70e390c9e26c8ff083032a041df417f85e6282a0bec01900ed01ae007806a82f7046c1d783d50d861b1c37183df0c06115a086c5a31511030662882b914e5008617785950a6a0c9a00ec4d90f6d005600a80c10a96007401087930219008600e818102fa182c0108c390f6100862f382450041043620b8578803b05fc00e85e7030205ec0be8757021a091c6578d83054635ba00ec353003a1ef21a9c3530ea6007600a80c1030200740bd84b3082e0444089907686a712ac1a9818102f6150c0888113027d150e397831b02f605f403381fd09f6150a2b4c6310a96105c2bb454382e21e02255c18102fa0bd416b435382fe1d442f387a302f605f4133854307ca13ec397831b02e21e7a0bfc18102fa0b8416b82ef02fd0bfe15c8c428333188c29a856882ff0b8c3d1410d830205ec0bf8da919820a8c6d940c181821d743b08199021a1d1c49f8776821b0664060875d0ec206040bd817d13ba07f40868e8b0ea5066606084ab096606642898a66833305ec0be82ff0e8d03060c0817d03320d4c3d182d705ea03043bf454385de1d5a1a9c7350e5e0c6c2f3818102fa1d6416b82e105ea24fc373877d02e20d4c2a186a10ef21c4c20a874e8eef06040bd817d09fe3fec43847598e6a1e843d84199857e1cd42f3875903321dda3d8c2f7121a1d5a3bbc7350eb21e843bc8777082a1df23d0c4b30956144c2f3824502f605f40fe811310511dde2f380a50e5e0c6c3bb819920ba1e823bbc5e7014a1cbc18d905d0ef91d660c0817b02fa1d623abc18102f619366f88cd50546375a00ac0150eae19323accd61195a0a8c6b64757880e10443d8464d8eae005420187528973310461682a31801030649f86e6802b005478d402184ca1dda00ac72f095600540108f870ea6051c0c0817b0bfa0dbc3ac40218bce029425c802107761cbc18d818102f612ac0b88267029a))))) (q (q (q (ReplayFast.packedGroup 6 0x425c3c541bf823a33545b381c7195d047608e81bf03a607445bd42e592960b9449d482b878a2f2a1a4c307165d0d0e1a18348904f0e7468f4821a1ee10b42e847ed805240423f3ceff0fcd1fae25684b50b523eca3f4c4f10efd1f9e5bc90f507151f9614690b0815302a487547e38e4a2e4211ac43f04690c6603783188f9f01841c647cd9bf62e3c1d28df28f7337ec5c781cf1ac90c6618c8e0c8eb313ac2d44737874a2a8a395c51103291b0661882b91bfd158e5b183a319b1134e5b18cdb073233621dacdfd1bea0f246f943338aee151c7e18740863301bc422422d80de08b2185c03318010c263ae82da8607133c269425b86661d641578c98849f093c14c82b11895093e64c82971cbd08c64bd873718e1087e4a383a3128e0e747798c6d08763baa068c10f0fc901be068856304b60444085811301a2088c402854d069e093c118806f0f72087c2778e9d0e56135c22b8071060615bc30e82710317062c3ea43038e7a15dc3168349068a050c18c421f81a21ee41188f1d04b604440898223100a093c0378d67219e087c75383030d81096e111806f04620344402854d002a3e94569825b0cd613bc1848a9b0229096e05786a720dd093e11180d1031e08c2068c22302a20c2c068823100de3e9456983b5103e093c0fb81ed05ea096c86782570b4e02bc80386c1a0721f52127c223046205447d2806f15a6207c49b824f09de07bc29b851320de135c12c8b2906061f521dac1e900820ed22d3c303051612d459443b591ce095a127c24f03f10c2e36080d18f9a08c406881ef044622046b340d18f9a0d3c118806f044618c47d484171d4e0ed40f981ed0cd6359c05580d106160bd41118151046201bc81c809915a6033c509888d0e8e2e342d343b584621f343188fa9082e3a9c1a7822302a21444287801500de3e9481c809915a6033c04b8143008207e40d1906f207a034413883b50c3a1fd42d485870b4f1f542d347cd84621f34885822300de08c40849029028e00dc7c087050f291f36118806f04461f8c81c87cd082e02640a381430e0a1f3c03e8941012d1f9608881f88fc7088c0a887e18c6215da3e7c29b14721f3c0fc47dd89a213544268d5a8fb7020c1ff47d989b242623ebc07f2085026e082809a8fab247c2fe8399027d1f467eb8ff103f11f3e27787428f9b08c428887cc8f6700fc3d947cd9fe201ba3e5cc8307322d6a2d2c34b0c3a3ecc2d247c59d0e2edc1cc8e9081af035c3a345d18ba2367a3adc75b149629ec69947bd8c5a15ca04dc74b01351ede31689510ae508c6118822302a21ec631885728f3b050c3a589c5001e025a3ccc58520191dfe03083908e5f007c05a472b801e34bc7b3423184621b022b8c5a10ae10e4e2f583928e13097c30e46958c220c1c16d41b780b606da338cd0d19d60a946024231844a088c11882dc8c7f0ae47564235846a3d722d3c5a70fa917d621f84308b7710c4221902282f711dc0bd45a78bfa304c21882a10f0516962e584be84630894118452b90fe21f4423858110ad08c6118852b0446054412c80ab0446010404b452b844608c4244c04111cd036606c900c872717b430e426f84de10fc2208e8884df3a0c2218eac84db10f462e426384c631dc5ac83991901098e13183a5072e2d42131cb4f073e31b2130cc7f18ea0e645ab425f8b4e169425f424f9102095a119c52b0c3908c61118151046207f4101834f00de088c8148143103e08cc80e8f2904bd093625a85a8846b110c2208f0c8467093451c42298bfa04fc1d28944844f1a5c070409d8a822f62037c06f044602747f641f18fa207c45de8395177507c61ce83a31d6902ee837903c813b01bc1118195094a136404e90a301761e640f8826d0d2a16ac77282291b7d07c61138235091102ee111806f032a129404e90a309b201240f281f104c609b412780bb04de08cc1304263844e08d41c98262813b088c0378195013a01047d280968a5f2eac73483991cd50f66307861b0ae509be130824f07b20e9413744f7833a28541d28ae487df27845c98ed3072e3b0a129c25311ea2f541cb8bde87b33b841d28ebe84e70f743eb8eb484df08a46dd426d9b7608a47704263844e08d46af8dd3171608cc6e14261978e08a45c4424f9b6a08a475f423384e6098c13040bb9aba08a46c6407189ee3f52037c22300e20fbc0408233046a01bc8248b6880df088c2dd807107de020405d806f046608d42fa8d0f049e433c1cc85f91a21093e82487bc8467088c1f7808100e2451411185bb00e20fbc04085f5017601bc1198d2b219e0e6469a84ed200e23bc343800f0aa243940494233a0923912037c5bb0176433c11183ef0bea01c403782351a1e0f240688d1280df088c2dd80bb219e207c3dc83ef010241240fe8ea704da17d40388245197234ac5ba802f009a34d42eb86710c8609bc03740bb844602ec1f785f500e216ec397824d049e08cc1ec8d1b1a1e0c245b483991a2229f41e48d1287b308cc11185bb07de093412785f500e21cbc11a8d2b06122dd41cc85371a6908ce038832b044616ec1f7824f046625a405d856f09de346c2fa8d0f0f72144404c83c91a2614bc7ff81852136406a119c9690b760896318903081770fbc040822320921cac1f7808100e216ec111863f219e1dfc2a683770e7a15dc38487b91d4e) (q (ReplayFast.packedGroup 6 0x1f1c23582b105323112235c46b18d515c64688db088d70a5c7234215a1360854518411d81ae031408e846b0ae20cf455082d7121a3f8c2758ad715560a8c52e457188d604741a3834b09d514be1f586c289d704143d9446b804a36144868b00823b035c08e8fe30e5504760128f1d01ae15b4837866b023a11ac2758a6507aa316a235cf1d0a2e136422a8c5a823b41bc33585710e6611ac27584d9023a245453d852f0eee2c9c1778a688ae31e841ea890d023a15c4297c52f123e36023d0c4ed0f411f6678091128f671d2c82f472b9562417a06bc0250ade026406b80eb01da1f6453381f91e3a031440281050e560b5c3998aa10c22439424a8cf70bde2b14870472b9ee6243432640d7804a15b42b7906f022a361406b872b121a16ec293479b882e0e2a2f8c79b0be108b60378be8804b08b401281492101009644e802515661f82012c22d113a00943d989450a1e212c343887320bd08b644e802512121ecc1168945048201042878015164a23b4559835103e2446452548ed8a1e251442587a18d0e0452012c22d113a2424120823d11da00943168a4f002a406459287a111a12426116804109b23e1244ec3d50459072e46881cb03ba07145be422d83f21ecc4868a4f0459097e12f8732845b07e41168015164a19a43ae8733018a0a3412d8a0b079e17f23d9c75d0e6508b60fc8a13045a04143d9803f012e299c03e874b100a0a6c4868a96845b045407c906f03f219ac78e90a3045915c648c8909123622742b88912845b07e483785bb0cd61d74399822d2226212a593c819070a205a592c091011e2c8634881149463426c51848279642209c5b54b21872a0e8c5b646838e96431a219c0d3165d0da61c5838d095a1a0a135cb55086509a61b4826904d5247e15a86a4804b359c2bb8025123d2c5e3d58f649603105c78e84951f8623ba395c72b03f12bd61ca8b5095e70cac89f46798cf23acc2ee8eaa95df37fc6fe85d91bf1072e6b281cb171d08ce1198fba8fb70e545f0450980fa1f6a219cde51ac637b466a859309c61422046c08d08652a2e123806884df0f245d8426d84de315c1368c608f5318443d443699d0a0da45d648ef95de2a2c1e988ee95df3a1c75583c71d352b7e00a85a50c224382569cdd510a12b06048808f0f512a2e74183cb1cf9226e3a580948ea71d4c44d4a8997720ae45a64a838b0a10a2540ca81055e0a645b24a8197520a545bb4a7b9e020e42539ce6907a639da10ac215097d226e44d880a94d3099c4824a4f949e052445f4a678a9a005a530c2ed05de2462527c5af1275292e65b85f884a309440b9493b92763a1c5cc8e7e948b0f1c70d4a03814e42823a4ca031c7506fe276877e81630ff40589052823b1d240df811d1cb9290e2ab80b304b928c684a84be944313bc51841b5836a1aca50ec06f1cd9282e7598d0b05720a8c62f8f731c79280e75282a31a09270e14c8cd28fa71f4c67e494381b60a3a43bcbff13860a8415c8dac89e313c41c8486f856a250a3a8c7511a291f1e3e38335063e270242ec87710b91e36202841310dd0c16165830502d5085e3c6821689e3174c27849f9948e17da4f0c55d187d277651b8aa9054a2a524e3c14302d51d8661b82b71c4d17d63b08c008b770b743358804886316ec21884410be9270e5e78cd0934730346a082a519e51dde3bb8960934308cc1de4527985e37c41528dd68467149c1194993856e38ca16fc28505bd25ee22c842a8eef1ddc60082af18811d8615b8ce883a3077c0e88d468e7f132452146b78ec230da25cc4b919c90b3e35b82cf0e7d1b063608cd6928f251c682496f986e0ae471344b9987a0ae4719449f893e12e2384c3e3225a44ea2b2c34d0e1110ce6268564846308c477e84331e0525ae4b58e33056230f24b6c45d085d25ae0e68c1b056235b2487c9c7138515965238565222123366ff8c31088637ca28ac4af0a292076487832112511f1e466832111bd1eb612f87a88e2f0cc483e45a7880e1f1a1b3c0fb103903a621c80e882cf08fc2d340d782ce035a19cc62906cd005e87f8016842312941084239867208e234cc6990f59102620487168277120409d41a7802a069a398c0150e6125260228948903708f440d4489847a12224b4c23d216504ae055812a8fdb00d4876471980de1c6225ec0f909790ca60cb87ec833f05d40cf423980de08e209dc329027501a60e7806892c330bc66a82b91be1257615982b518c124ee49d83cf185124ee74d83c11d4522fe49d88be90e721cc3a5860f0aed23ae57a895c85cb383c66c82b9186508b6174822d05ca23aa12dc25b21f52576407826711fd1d4e13a875292b300dc04a817d802205f24a8c3d31c41252e7108be703a635124a4cb0b154117d621a85f51e11247e48f8de8927724ec1e683d11d0d251e0ea8ea08b9b18842e647a992921ea24a2c2e31a0524fe7418e8d07322eca49dcea31cfe0f4c74f491f9bde0f3c6f2490b8b42068247ac90b124d23be1e48e9691db39dc73783cf1cd122fe7558e83079e3a7a456c755054e2552449c89d066a246a444ce751bc607845d548819f222d7a43ecbf71aca07346fd484d9aee378c0e48e7490933a845608de8827b42bc09e45ad8c4216542d645bba04616ec6e8484783a63542422c7ab0c3920b61ce8e7a893f038c24f45098a12) (ReplayFast.packedGroup 6 0x39c473c84371cd11d0e0cb80291b0a40643a1420792ae26144db89d7040e276a4b8c2a51dc513164b884c51e26132c78844c58986131478a4a43873231f250ec60f217924fe61e83a5169120b611582371b851f165f2885488c71f1435285d9127d097612e8ba507422e7212ec3a7074639320c0c82d1759037629b825d148636e2045c0dd0116118c0c0437989b60de2470d0e511c2053c0b1894291c3050c14d828a9073238441c45b389fa16ca50bce351bbe0a9461f40e182ca038405649f9839e38ca415c3cd1c191fae3f584be8fc720ac5ea47258fc61c945b581bd16fd257e5d383d317451b165ea86c51795164e1e983c9191507ae2c98cd90992382a07ec42d201a03f40f5495d8346433a4adcb4914d22e6a4a3c1510f0e0d3c30e4747942e1d1a478c03f0f290ee61dc84668e5f0a3c39788f0908f01f405a41d992ba38c20e8c1d903a2251a0ecce2319be07646f44839908e2fca263c32903710d4e263835284272f140e38d8a824f0c441098126904f099441c400381d6000a1a9c02f06a51646413895a869318241a4432b8656164223cc6251439084600a8210823711e408d435389c60d4a43ec35f1621213643e884c8693184c1a4475f854e3dcc3af495d98760a946ee421592be08540e68c1c90bf27e452147d395fa1f223d1c2f51b09000e0cb802900050a9e3e982a710be1e8c603485f85560aa460c47d38fa6257468682b71809200e42f8802854f0ab415382af18d52b166f18df1053e375a42fc85f18820aa46ff485f85560ac461848039bc637c415b8c2e8acf159c42f831f10052abe1fb860d093505a60b4861b07f529ee6338d1705723b7a539c3fb07f2154c1c84a6985722d8a532cf2119491e9e0e78c1a834b06943d34a5d8026197e51784af0cbd021604283fe90af110442b4a4f90da09e44f44a4b859a0c1c30e43fd815a0ff2518cc6305723b0250bc34b0511282e10788ec9407275c27f89d8938338547408b9a936b079c89049758572098a48fc397173d117622e87bb8f760e841d18bf887eb0fd480541e7a03a079a48bce37015e02cc1c642878e620a1c476488198e232541d28b5283cf220479484a303cd07066748d6d03822e6a484c78d10f6101c4f648fb838e06f45b748999132229247ac4431c0923b63b58f9290df21bc6328ed7054a3902472c1c903c22e1a470c1e103aa2dc23a2c495086103be3a2902d0e5e03ba44ec89d04ea09dc43448cba03a291c12a4435886a329a456c78d13ad229e4eb827910c510d621a8cf0913b202c13c891691270b2458f4881a03a3ca43988cf91f2521ce0f28f7490df21bc62582b71cbd21be14e829f1931215e21e8c62887f31ac21f8ec08ec31d846fb42df9f560b7a320c64119be388c0ed8b94900b1dac12c47fd99c638b40ed8b9685bf1cc47c9816505be1daa3f3ca6b04260ef2187c34d07161f9c7498eff071a12bc02e830e8f772f5c1d38f12815b02b43dd47e1863a232a22ecf4d1e060e945f6445b98720bda1ecc45b07b21fa422e87f48fa30acc15a8c7a8f8f103c20888148f671ff418f88568f4329ac3e343b389c60eca2c5d0d71ee6162c870430f82d60c3c4a147678b8a362234bc86d082627a206dc2890d2e0a2c06d83ed0ecd1d4600d865e8e5711f423d88a68c7311ec23e847111c11626197831d13810c4e53587fb06260c442c486388d87285c63345c98ff629ac66545bb8ea221bc6a582b7181d09ae15881ca842b23947838c9d086e31da0e5cacb155e3bcc1cf8f12823b0dbc47540d78fb21f52012c0250402035c08e41959936366a08ec11d032a00944408147029208042e48d731d663a241e98eac832b065410a811c832b009408e8195039618b40a481471e3d072e6c28025039604740ca862d004a16ec0a6826a8b7704740ca848b202d06560128201032a009406b4195804a04740ca80ed01d62b24100912512ea2bcc56941ff85de0b8c4da41959b0a065401281ca832b1b0c88d901920de0094134877f09461b0c012819503fe16ec5aa46c3804a1b0c1008fec8d8725d40ff89148cd7255c43189db140627222f8cc4f078b0f3c1e28eb68b9318b478f417f82fe23d21ecc16102d21fa20e5c2011219047601283d9004a080406b8025039618b408e826b86ee15cc4d788ee8397446c837901901320094100811d04d6206c12083770cd6326c20083170d86072c46885c90be209ca361c8d114e639ca135c025040209ac06bd0f901ad09ae012911b20de080413583770cd6326c3a982690be318c420b8e9284d700944ba80990446156c13545c99126246c40585c911f50f6682f807d00fe0f64821457180fa410a08ec025092a0dda06bc7331219009600a80d7023a2c940a38571004a047400a80d7092a2c940758105082e17e42b7856d011e05043d2806502d21e641dc88ad09b20f5411e850f15be2cbc3aa858585560d441498de08ae3047400a80d7164a051c012811d092a405c0758105082e17e42b780d70ada005404781410f4a01940b48799077223ba10ac0151649047610a80d7023a07e40c3846b8cd203ba10ac11d0fa2361400a80250ade15b406b811d0a22143c80c8215223617c434b85710d86161424a846a8d8700942b7856d2236047400a85110a1e17c406b9019042a1a5c2b8911b20de125406c846b8862))) (q (q (ReplayFast.packedGroup 6 0x14341d0839b1c9e39542b0803c8a1b14342838cfb0062314c55e81008a1b018c6ba808d1cca138c2838cfb0386012c72f84cd9bc201bc39f850c811b155c0258e5f079e399a025cde100c635d42838cfb00de06f473384cf0096198438c83f3099a393a025c04b1cb202342838cfb00c635d40de8f8b0bae39541b4c3e306d1012e046850719f6399c0318d75037a0f247279039008639942bc86611f16175c6248e55009624f22bcce670792393c2838cfb099e018c6ba81bd00de0fcc266d03b18a502360318d75048e36b412284cd1cb2023411f87c8899b399c1e4857880c7018c7328de1099a399c839850719f637840318e6503aa13240378e4f0f16198c2cd83c91da2396472a83cf14fa397a2bcd0731c9d018e2da85791bc2018c733850719f6074c03790391c9e238c1e483d31cb2398c0a685bf0cd225ec3c140638b82395403184ef072117061cc85568af3141c2bc82168b6b2ea42d9c1ef0b27015c35345799cce15e42abd0391c9d0866264821907e514fe26481db073e013c51845078aae012672380491c7e0d446f044cd8abe399a024c113175201242668e6503e63fbc72783990a7d1336024811317520e94283404982262ea473384cd003a399426180491cce13342bcc3d30792398c2df8e58899b133472385579cce09048478e4f07a6033c73144cd82262ea473380410a8a399426184cd0093393c56780491bc235d411e855f151636b22a2c1f31fc1133673384cd02262ea42a281e51aea37842af80690912091c6d6454580820c6c58484b31fda12946f081e107a60f247318e59010644243f38fbb012a1e0c7bd881c8a7f3954297c4d903e6404a283ca551c9d141629789c689172394283442f8d821bf42fa411f81d6047a1d5c73d1b350d063e88a02867f07cc53b424b858e1bec317848b067e001c2f783410c2a092c085879c8497122c12582c7000e0d0431785ef14261bec30a90210b8a08cc591833f00d6050c4e29073171a10c407d839583fe23ba115c22b0ea90cfe2458fb9067d09462678250867f18bc24580070bde0cfc2e083ab072a1086509828e8757122c00382c70c5e17bc34c900e872b122c163834f204218bc2f78699072a0eac22d82eb00490eae1ca848b058e18bc2f7824b0df617142e08f29069e0bac509842f0862127c3ea88fa872b122c003833f058e0d3c81085c3072a18bc2f786990a9a095c2b983a989ae40aa16cc787093d037606e8254858f0b1c8399041049618bc2458007164640842f78341067e0b640a185c5142608cc5978b8d086234ec1d483eb138e1a1c2518ff1093d0ea669d801507fe0384020849e872b0d045944237895a12943bc422f991e164c63a83cb18dd08ae4aa882d045e08ac11b83c71b91076650b88d903b10bae01b879e85cf00dc81f42d98c5e122c30a85ee844f2a0c11342c788324102125c24b0682122c003424b828e122c50e810511e107d625384a30ea228ba0ebc03b03ea32c20c8c72502ba0e8c1ca85911702212a0aec2d90321030e35b8de880e307b4038406d9176030c45888b3115e1514036815d12ee0df445a415d8d7e19443f880c31162029c457854500da05c405e40c3915e1fc420888b302ba22e4457836f0c62105c03687f10496075c0618cef0af20dcc5e6850521ba108445440c3916a167c125806d1166057445c8631115e105c0eb836f116a1fc40b88421018622a40ad90dd06f61aec1d441d786de192c35e8361075505763f882e7117622bc096c2ef016d04361638197219d02de13c85b30f0901b645d88b30fe222bc036889500ce14fc45e88b5021a02dc455834d01f61a0c6c240b7916a03d4175862909221fc40b880b6821b12443f8817105c20bd445d88ab0c5203d405bc0230b2e02dc87487270dbe057408681d7022e106c09688b68a7f22ec45a89950fe1092e12588b90a9a22a42a588b10fe2155c45d88af02a214fc30b88b50b3e0df482885b50d961b4445586dd0d021944226900302a6065c7df8a5f00da2252125c557117622bc0a887f10496102445a4557915e1514458854b081e22e22a2c40b0fe10b9e20987f0849722c42ab88a9014a155c454854b1172054429f8617115e22d43a7824b0e22065c391860505c21ccc17388aa88cb0f4c797444990220ddc20090f91936205c318841711ee15cc405880d100e1b841be8545101e1b2c36e8449083610744098495205e286c23246e190320ddc54088170a96203429f86e09503205c2cf872720d51b8620086df0d9e1b844054a2b89da28aa53bc1e903ea0092518c02d2265047608e87529403004c00d8076930f014c05a47578eae261a09bc16d026d25e64bc8e0c8427084c0f081c916f9097612e8ba11cb60e9472548d994020f4c701447588ea1fdc46c493d927a3e1a501ca311a1d25d629689750395255e24a8b848b1f17742c78e348bb738bc2ed8e30927f24fc61948fb80de255a16cc8fb05b126062e383248fc30cb43f0490f9302348a424c1e5047a3e4a0e6c84917e2388c0e68d6882ff1464501817f121e37b23d3cc3d0f4e2d22352cf1517f60e647954559928a24ea0c0c5910ab206041578a81052a0e8c72741818d4a060415183951c7115662ac8748940732a453b8a02813700fc04d4a698bfa18f41e780c18182399c6ad82a119551f763ee8fdc886f) (ReplayFast.packedGroup 6 0x9041238885127113ae1a682f6836b13bc0da44cd809e139c0e38a708987257c5ce44a992f6007c254446589fe246a231c91304ea218a1d3c46d14ce23aa1a1c881109e22041d383428837106c1d18a4288372bd45a9435f83e64292139c35f0c4507ee0fd8c0f00562dba0e5c27303960adc13143bb89de1cc2043c087015a0eea1fbc39b07ee106c1e49073007e31dc15c8f128737106c1e490731e26106c1e4907307ee0e6c15c8c768737106c1e49073086e05240ce839a889702545588098886f0fdc20d83c907963c2c81d8ca105723d6a1fbc41b07920f2c1fb8f0b14aa35421fbc41b079241cc69483f7009231da1fbc41b07920fdc75e82b71e25106e21b8ef907a63cec20d84951e6110de21b903b191910de21b8a551a7910de15c8f40883741cc57c43f78482033a04dc01d0135037605980dc875f0f3c232422d8c5e08b21a4c6170aad047e07b811e864318541a4431f86da1d02049c03f0126007438342318e8a08c211bc413080e2732116c5c50e51054e11682370ff2092c0a9886c846f08b413388c10496054c4c7422d93161d4c55986310aee105c1168153046e099c19089831312263c23b83af08aa25f458d86551fd508de4c58753156618c42bb8401082e054c116883310da218422a8853046e1b24433423782de262c318815310da0054116845510a60c7c1fb8485046d0fde00a898b0ea62acc31881dd0f56144427d8ff30aca1e04421415387ee218c2cc8753131611ec318832f0c4a2acc7f982ef0eae167c87481a10e4e1c840a986df0e36112c2bb90450ec6106c24a886721ee214a1fbc5d50a523fca190c267131a099c116862905de0c844c7824b07ee23044be811917ba11f44c2432193161d4c55982ef02e2099c3188321220a25f434f8faf0e46167452d43f7867a1b92190c3210b7a3fcc0b8826705de16542e6847b13090e8664d8f6486a70f3c1e683c11e790d0e5ac83a1169d07ee016803116a505a62a983fb02c20fdc27684f902d207ec17343398aa60fdc27685f70686154c1fb84ed06ee154c1fb85f71fca3d8c27a84f906f6297c0d4888320ca165c36d871f06710d0e1bb84b086530a0c64c8cab20e60f3c63d4283a0e60a0c63d406389b2018a192c083002a00dc7fc869106290a563a9803b161e280414a42fb8ea60a56533889c850732ac24a83d31949095e14a803c83bb18c4615405f832e00a4780805b00be0c520dbc161030a29ca0d6c1fb065220a2093c16505b606da08bcaef0b1e176a080c3d314890126088810f0202050402490991fda005400e8fd71ece15c43d2410181320126088804881ab0dcc42a4049809209040808de31bfe035414c8dd881ab02e411e824101a600fc06a4101817208f4120803f0202034c06acadd011e162c06a82fa82030124120811680930074141801501720404024905f003a050404787a500c212f205cc111017200fc0698241047a252458484a7051a035407d801d1135035601f808f21c2000c3d440b9807e3f841498241020208f405c80d5022f161456240d5971e378c6fd8dff03c616ac49888171ed218ac8308a05120a407448e40b9820a00743a582930482040411e8015007e038c0248b05024e095c0ee80d5208602e47c98259022e050401381ad1b5e24343148c25113103563b58fef01aa11b41778436824f049c057850c84af09040808049047a00fc19288ed04ae03ac6d788d0864b007401f834282030c94088801d007e04047f7834300490c960888325003a00fc08082010687000c1cd4325899a3f8a0d5cf0120a50126088804901a612c40c4823d0482005400e803f020a1d2c1cd81410b1606ac17dc4bb051d0a4e00e810083570c5c0d585cb1ee501261638a55011e05040b18241002a007401f80eb021e044482187a5110602b402e824b07ea166420c898b03e2118c1498048858f0074275428380fa1f5a0b1c149019719a488b401d868640ec0ce85c10196058c00e82830b7e18541a5834f064a170c1fa888311a2166457542838c1e40ec2e080cb02c618542f9801d00160d0c1a5834f09860fd41a988d10b0500760878343029240ec2e080cb02c6002c00e8353058e1c0c0148aa900922a4c12382fb05050d4e81d85c10196058c00585b4858f00741a182c72076002c1a785dd053e0fd454a401d829240ec2e080cb02c6002c0ce834300520d341a78aeb155a285454c8ae1087a0d4c572801d157e0b040d445c1830640ec0ce83430052065c1a6834f0222043c2e080d1141e2a5c28c873705d1170e55283c91539170606884b08b6b2cdc55b829f15c1160e57585d915cd130e5548a95053e2a620b1d03b001609040b143438c36183c2b98029032e043c0238111004901a60148069048e2a445428a8f0abe099c2c14069869a0d3c0d48029050609fc5088abb1572130c2af806885070d2c1a7883112fd058e53c8163028e0d0a12fc6791cf239cc2ec8e7683570c4485d8283097e06ac12f4579802a023c04886908ac337a41588e268aaf182c16687468a1b42a438a41dd9112077c0ee8bc485e718a417982750f11141e43189c9080e19aa266ca55067d0e6e082889a811b110c371406383d24092025c5192056009201ec50719f6018c6ba804b1cbe023473281c309c600f45d4802d074e133201ec50700c60234732804b1cbe)) (q (ReplayFast.packedGroup 6 0xc08a906f203203e43438eff095a12bc53980d908d23eea001c141029203b407584f50ed60054056903b0222043c08284eb010e12d40768111020a126c3058147009207240018ac10ebd021e00a80eb01da13d43b5824b2076021c2c3908107870e6c1e14587802a03ac07684f50ed602b481d8111021e0414275c419004a13ac27042498aaa161c4df89f713fe27bc29a82488b0f16542c386f88a7f2fd46aa853f1e49066605c852b0dd61a8c35086cf0e26161c0cc89ed210e27d22c3c9fd053e27c22c2c1711b99021612a80848b0700dc0a2819280e7005403a80730349046e0b6811a881307343034361956615da05cc12d130a266c4cb859f081226741b08837130a0b0447f824b1186179c3b284fb1b6e02e21b0c88306c1102641b899b132a265a160c17105810d864c889990812265a096c12d1332105c31883610b060cbc196899d0496230a1b0c54b06c1160e41b817113360bbc513859f132d04b641b8985082a04b44cd45558c6627ea17fc86312e62762151c67105460ca4150803c85470a8c17f45058aaa096204ec9ab13b227244ea89d7136e1684314809c8017002c28242278016089a2b9c00b0f390b9e00582e685d7002c175430580160c122b8c00b1495159e005889a87b3002c1ec40ef801603ba06dc00b01b510ce00584328acb002c5414233801608ca278c00b09e1155e00587988aa3002c4a141bf801606fa2a7c00b1341149e00589c68a1b002c3f444f980161f3a1c9c00b072513de005877e89eb002c82144f380161e4a275c00b1ecd0186005806089c3002c4e244c9801628e2245c00b0fe910de0058b2e881b002c3a5440b80163a4a1fec00b0b0d0fe60058fda87cb002c30e416b801605aa1d9c9c9080e218a193c887147e18bc4439039064e0364059839a81b3002c06c43279a9a403421686690dea0c9c24f439b82a60fd44418f6306de11ec65a4379843e054c380432581ce165c1944323855e0ca218ac32306990bee24a8e2e853f05c413c80a720b61e120bec29d053e0ca2083c00b020e0cda008c01102f90aa626483b2850f0cec10681cd04850a0619d819c8427079412141cd83ca06240c38286838b005405586f320dd0696005877c82fb007c505412f8006417a00bc1a5002d02e687c800b0c5a21142b9403b817213cc09781bb017200ec00a817d140201dc348876b042623b2097c0b906f202e40dd8fb1048204ba0c9c00b207d04be00580b90076064c0dd804905520a040e6812f038a32c403b869300a61e4c17d831502463fe41fc4315801602e40dd803b00ee014c0e28cb10d260054500804905520734426903f05f60fe41fe854f10ea234217dc1c5085a1c0445642958016042481f812311350a0600581bb017200ec09781c5002a05f450084190d2202b419b824b00920c544ab8117133a27f443f828113b502168888084842b233c2098566825f01240c982a9025e0a542c68214825f064c0dd80b900760124154807700a632c487c873312d2243400580b9037628040e28ded1ac637c46f28c2f1bde368c6f381750a4621f42be857f052237ac3c9812f0ff50aa60e2896b0a4d0a5600580b9007606ec500807700a61e4c0e2821512da2e120e4c00b0f29071605c811301722b441bc800b017206ec56881c9052a07147578e85007601dc02983c91d320c941e98ea8852b2b440dd80b9009207246bf8c211f6209041548d8a842725a440d823d21ca15420efca0105f507260e481bb01720a5456c41c9837602e456c81c903be2d840898d7b072e29546bc4193822602e605c83e510e206ec0c981e1038e3fbc6c8419387ca21c40dd819303923fbc5bf419390e206ec7f78bd281730f9443881bb0326102c109839b081a02e45ac440d87ca21c40dd81c901722d1a205c8710376403a1cdc3e5056e122a0c9c00b07ca21c40dd81e1038e01048078d8b1b3a064c25984a5094e122c14f8d71079e365c1cd8fc31f760f9c535894287cb21c40dd83e501721e9a1f2c1bb10e20f9480782b70f7102e605c912487cb2e6c4fc8d6c83eb07940fa819286a30ebc79983c71e9102c62a590dd01610d361a6907318c50d3e6268152869b31a41e78c65092a0f4c633434b80e60452143c20d050d0c4618889ed082a2722188c40d0816275a160c50305e506b6089885883530cf44c0419d841a0c440b0850c82ab2ac419b4069886e3d7a014ce2309c2384200ecfc90651002e0059039003a186c307834f09d605540348029032e0f920aac01d0c36183c1a78155096215cc886800a82ab01a400586150c1e0d341a7910d035901a652a800a803b002c52a8aa914b2007415c8a36801701a400e800b13b901a61a584fb033a186c307801d02aa002c38281a9022615cc160824100d20e9427b8a11053a2822160c61b0c1e0d2c27d857309f106a61a584fb0c2a186c307861909ea0074382800b069613ec30d860f069a0d3c120857303520d440148abf05822ab2275c57309610d2e50f834b09d600740058a37053a2a52275c34b003a002c38284eb06a10d2e1a58ae5003a002c51e8705155a13ac14b8abe82ab00740aa435186a228ec14e8aaa8a5301cc03a802689f3186430a89468697007427c834a89d707cc27544f9864e1c1227ac573128d0d2e551806f00520d2c1a7800b157200743968705151e) (ReplayFast.packedGroup 6 0x27412a80150112023c0488691082e1254001824b00ca149c19d824101b603b2032c003011e024400a8b2100b2009c0098499003e027412a8691092a053c2f4812302420ffc04280650aa6084c0d9409d9f7612b405640898026009c20b824b0932007c03880590006022407d840d20921e8c28c82dd10aa03aa044c06b004e004c05783ed0112042403986a68113004c013841700b2126400f809d00e2000c3c38495015e0224445843500d620d405980410392042c420817e8167004c013841700b2126400f809d00e2000c3c38495015e0224445843500d620d405981f902fd02ce0098027082e016424c801f013a01c40018787092a02bc044888b086a1cec1f6824b08020b8408590e50a4e08ac1038965104602dc4b140af8026009c02c8499003e02741258003092a284c2848097008202bc25684af077a08741ff85e90fca17a41258a13016502be02c80270a12025c0208013082e126400f809d0f0e092c0018495142602b41ff85e9015e0f94059c32101d902be2d483fd093d02b67dd824d046502760598255148e3eec11985050499017667a80e8804f41cc01380130286048c24a801f00063f4424c807104961d1402e4027804e004c24a801f00063f4424c807109920a6c3a28394804f004c24a801f0006106424c807100b2092c0b285e920e610340138941016a15cc4c3801b00b60cec1208745013a15b421b849f0faa054a04ec4dd007607f448a83a701a9009e0018013092a17a40b290730832126400f807100b2092c2a6802705d6284c0e4811500820d143a285070faa15c43a34027815e15340018013092a05840b2840d0bd2126400f8071002a024419d823f004e089c8188d67023e0a142d98ac7038901c6245856507da10642a680dc803f004c24c84950006092c09286f520e602b400f810b0992103404e842d0aae006c5098241047e03b420c84e10f62359c0f68071059e1184117895505420ae401e40ed882e02cc076839b12ad03b6441849e813b119c1f383b8803f004c00186f50496027400f40e985fe274a00fc4950932007a056c613135e223204ec013092a049483980030dea126400a8091011e090411f8b210d220b9c27983f9004e109c05683e7013a0ee2056c22f12aa0ab4477409d87ce26bc230841909c20f943d88d6703461d6200fca13068a208487b904f07b6155a009c003002a004c08490b90226007c24381250dea438c1fc860b0c1200dc20686a7004e11a40e48427085a090407e88bf128a07fc1b785fc803f000c02c80ad002642e40898109081a007c49b8a3f0a322cec1de84290e8203b4153825b029a10c4484401f8006004c85c8113021200dc206801f085a10ac2148a01096a12ec1de893b128a1c3c208824e803f092c0018059015a004c85c8113021200dc0e4801f09122c3c120803b013a19bc41282ab07dd0276075891502a6232c3cb90c10ab1007e00990b90496000c02c8113098a04cc00f8cf506520a9c12d8d7d029a0f340748f54803f19bc41282af0eb5004e04e80ad002624dc7dd8519207201643a0801f01db232c838401f802640e4125800300b202b451f809d085224dc7dd80ed029a14643d180f912121d0410f8379103e33d44a2801e81f31e8c2dd886f03e6308c08a40ed813a02b400989371f7628fc21480030a321e8c125903900b2126c557860908621d041e189091a761a3c1a88f0303fe092204ec013015a24dc243812521c618244468469064e3f0a009c0ad00b2000c1258013090e049437a90e320e6182459f8469085a02741208cf50c7a17f41e68a64813b10b429c881f142d004e02c80ed002501a654383748027004c056881f20e6004c0a9805911961e5c12580ad113a33d400187a3128a12f4527806f002a24ec00f8091050e01a4090867f029e0274120847b0a7d007e49d814d050e19fc2f88ee4802703e421584290026007c25a8375077a1d0207cc0ad00b2000c12580eb01db41cc59f40eb99ea38d48398701084902b6056837681bb1ffc58a842a815b02b43188fb500b2000c27d903901ba031421480eb01da3ea4475811d043e08c2076c6311f52054a075c84b0e02244c4ec886313a6167c0b882f2815b18c47da90b9015a03761b085770cda0edc3a040ad8b064202043c743004901661258059092a02b427b84a306e6121c24b808701ba0fc419c874081bb02b427b84a306e6016424b824b090e018427881bf092a14dc043885f07b2000c87284c909e60a6c2bc80250f0e1c04100817e815b051402c408789f20e2c20581230ba5016602c808702c20fac27c408780b20da424c80030496021c0b584f909ee01840a7850d01ee105c1f484a304e2155c06e846709e20cec1838ff105b1021e02c84990496048c09284f102be0da4245800f06ea000c218824b0a4e01762c4875480b30164839805c80b3000c043810900b23e5453684ad036e05ac0a783f1006e05a412081c880bb0b8424d860d0c16187c84085370006092c056801b00c201740918125091603ac1fd885f030a12d41b384310a5604b444180a50b0a104420989d681d702b402e8061024a122c091806b0036042c170849b0c16187c84085370006092c1c584a3095e23841b3843108b614ac0d38311033102b61c68391095a06dc125838d021642040b580b307e20f0a043c49b0c12)))) (q (q (ReplayFast.packedGroup 6 0x541cc80b51d3a016c83780d900b902d61a78ce2806b006405a80e107a600d400c81bb11c602bc81c80750a22143c00a86310ad2000c24d838b0ada1e8c13082a10cd203441fe87eb0521034626183991ca100d600c8075015e02d41b783cf03760f4c3c583c90cce190c01a8015162e33d45fa8f3f1e963e9c1b48f24816b40e419f80af016a03a40688ca281d302d40dd801901d210f447183cd01c20064057903900ea08bc3e58369192d03a605a9039067e034419440b5803206ec81c80af046a238c03a850f016a0f3415c86a50f363d3a05ac2b91eb900660749039067e006469582b91e29006607681ed016a2acc07580e901c602bc81c833f00ea144428787dd01f2349c5b589551a5a32cc1e885d91a4615bc00c8d1f01fa0ff42fe40fd802a156c25f901b0a3a331429e86b5099903e681c833f0fba03b40f680b501d603a40dd83f30cc23e2c55980e3015e40e419f80750a22143c2fe82b91e1e2f5c6c983d107963c0c77d856f00320ff4779901b099a3712076c0e920720cfc0768cff05723a22076c0e9055a40e419f82b11a5902d60749039067e02d2075c0e9015e40e419f8511044601bc18c8cd91c1a03ac74e82ad1bc903ae70487d31f3503a681c833f01d603a4111806f063230cc01f88e681d740e419f80d1181103a681c833f01a240e42b48631015e01d40dd855b186631d45a78c7906c200b41178fc30a3a09442ec828281c340e419f80d180b6034206ec3c91c39036e1e48cdc81ab0ae47a740b79e063bcc1ce8bd6816b3364059c2b91c1d02be24a80938c6240e42b4809280a7014c2934075821201d40018566815b08fc153409b855a0c8a049c3610665024669a8d2b07322dd202dc105081a04bc082840d002a026c049805b0f49023e01c83368117158c66f408984f204c2042c1d3038e2ff2040c2cd05aa07e203dc0a50b09009e01386f6806300c41858cd8806300d40188c3280e701cc712882b1c5d01ce0398e0507a23822039c3cf12a101c6026913680cb03ec0d2406190ae10fa02ec46902be40641a580750251012e03e807f0991006600c805d00c240e40388e0900de14840258d2700ca133c02b8bd103a605cc33286770ab613b43438f0f1eae3aec005905f057231d200cc019222501c61e580608097075c297833f09b2012a030c05d09da40e470180711a4201840dd81d316c21b12038c4fb1f120cfc28b406180c2017481c8e0300de13b4343855b00ca094436a80710eaa0ad477d40719d9a002e0a1800a80cb00b401886c5021e08ba030c05d20723bdc2ec8efa80bb0f8c2fc40598006025202bc03900060cda01cc07d00fe13ca013d073004d00ce04a81030819009e0138089006600e457d84411482012453182af00f500e60198089004e10f402c804914de0abc0888acc8067022401c8033009201c402b83d3011e009c2d78147056a2ba202bc089007200cc0248071004e017459a4033811200e4019802700ca020402b86d300e60d8c042808b07a60182045c085166a0f241b48b188103022401c8033005e009c2688067010a1aa438e837107320ae4038807301162cd459883c90a6e14bc0408b18811700cc01c8067010a0f4c1e38b3d07be2c7429b8081804a14c2039cb0d07a62c4a038ca6f07a629d2032c0ad149100e60448027091e2c0c57d85d907962bc404180390dda120c09985af012a022c5204039804e2c0c0448afb07962bc401c80490b5e051c0404039804e00140428b0301122bec1e58af10066290401c836915d900e62498491009e28cc1c48aff09be0ae41588a6306be2b0a019c01501120214013848f00662c0c57d8a190bb201941e58af101061c247fc8aed026600e42418a410dda001403982b914fe2c3c5314039891e04cc0a0848307f21bb431a86d300e20d8c01c8af680cb00cc50c808915f6009c2208a06806702240138033087a019402c40338112009c0488b35144a00cc524804914de01761e48b190b5e051c15a8ae28067022459a8085004e00cc1e48b1901061c24586805d16620ae459d8a6e812302441e98a2d004e0f4c08982b115a901865958061011d02b61e98a5081230f4c52882931459023e1e38b1c81032b6c53140578732015c6e0808c80e3020c04080708117010415c8a6281131254042c08520e61dea042c085004e1dc4044877307920ae43b785bf02f102260428771004e01040448179029211aa044c04107921dbc15b80830d9a09047c740858ee21dd404283d30ef50216013903b02f20dcc26d82b90ee501ee0888ac280e7124c248867280c30f8c1c6808b00c101c6546807b15e101960878a2480bb0e5c1b58dc10701016621e84431491009e0138b4280af124c248804f07320e0a013c76d20e62c1c1e984951671007e03781d302e5004e6808d2c800741cc0098499003e01c400187450112092c00180590026126400f8071004e105c032805d1b0a03ec24a80570de201cc44185e904821dda02bc0890496000c02c80130932007c0388027082e019402e8d850122064c353829500ae2b0416b861716650176170811305ea14643a2846d10aa0172032c0890026009c20b8499003e01c424a805900060054048808f013a1a4412a8065022602142f480730962222c21a817e810b024429381430676036c070406580b2009c0098499003e) (q (ReplayFast.packedGroup 6 0x57e0af80031145057e495801d0b3e249440a816d0b2e0cb4177870a82bb18a41778bdc8113022466641519eda25fc133885a8297015c59f4149829605220a7d05f042d052e00c82f702960b3400c80c5025a03a455882430c6215a4001814f075615dc24d8fa91b8e3f0c292848c829f18c42b683e50cd20c320a4c14b042e052c0a480e8829700641ea4149956204ee001905e80b74304107805a81af035c11441298fee04ea007c1f5001e2972036ca4d000601b2091c5970e1501163a480451a0d02ae15180ab055e04a2090cc4f078a3b3c1e08ebe819f000c04b872b113e12044944097812e11f423b822d1245025e44f8471045a228202ac59f00a9021e19785e480fb054c7b183f50b2a02da035c06b1c860adc01e406b853a25c2032c09900ca01046ea9073010e05241258f85031a129c64d8a1311ce025c402807d00d642c429382eb019d01ae499812280cb010404b807d002a0264035812111ce092c0378dd520e6052464d8065099223bc0a690e106562142032c065129d021e52a8613010e153439d809921c2092c0a880411baa048e19583b4819f108461182d305960802043c54b0a9a01ac42381510082375406782eb142601240438f85094e0764091828c810f15342a48086829300640c740b1803202c20a3c405053d05161a98350828705d4139402d882208da00fc02d003d0506397828a827b070c1544085810a3f1a097c275104d0496092869682530a641588c0281c30ae475840ab865200f414b82a2803b007458280ab003a24c43158129049622940b7813d06b21a8c070846f025d038609480e1000d04f6094824b065a2292070c01d124e038418d80ab003a24c412588a5209a1a8c23e812f9f7a205a094c01d01c3000c09e40ab803a24c448c8415102d007600e80031149007640b80ab11e6038449a812f0a9a007482c825902522442097c0e1126a0cd43128817120a4184208891881c302ac479881701c204bc48e80a702821214493892f02f60dbc48c4141815623cc097891d102e03843188919028240c4482908b0c8e1b1c828892c8283246405588f3025e2474493847d06de24b42fc837d0f5d04be40b80e10c62105c85589052116192432b849b08de2c6c22a891081c3205c2038569123902ae037892708fa02ac49a881712321044070891d082e0012070c33100de169c0978659125e0eb44888485209d02ae40b817108f21a7438d867d00de0cc429d80e1090208e415c85e0803b249c00188a5123202ac1b7907308fe1664073801d1e1d04f649a88a51262056440b413b8c7211d446f410f87aa0dda07ec2b1055e305a064c32d11a9031e3e28858812333645b183a519c901e632680fd138633a2039c0190405013e308869508660b6a022c0fd0e9100a600c81dc800b00140888078800b01cc61b80051bd210b409e4005986e001425b8e26800b00a402781f31c46389c52a8e0508860012014c0450a3630dc0148e2714aa23d2022c045012101e60a28072808b01140398b0b1a9900a60638c37021e00a452a8cdf00f203246f44029822200a2087c0c7186e01e47f18de919be03261578e2680f301e4063c0e30a36013c52a800507aa388a061c3a902b901ce0398cdf12de01cc048ce2719be04441578de880e701cc0248c3680e7050c7138e1f0876013c7118a55000900a6702804f1c460014014404f8226389c0878141186d00a6061836d02c601ca002cb951c0a13ec0028c370052376c0278de90122389c38e86ab0b361ab438683a50275013e0228e050e3a0e9427d802f03ea35a401d80708053001461b8029009d01e60888c36809f04446f440298532389a002c0e302922e542b08e0501c61c7435486d3000a0e9427d802f1c4e051c7088029009e0e1c37780c71c3e21e42bf807902ea05dc6b48da70ec20794255407981920f5c369837f10fa01e41d884231c2d031e27d8fad0dce0afc6b4803b018d05267138c37054a376a0a3c71d0d62191401784fb10e635a401d868c828b10b46ed8e27053237a209dc5ab093a0a64155813b1bb637dc0a58e208287389c0a083df096d05061588de8827b0a5c6ed413b8bb23892098c86b04f2279a082c599065103de07b8575154e07a408282a281ef03ec07b828d094e2a9c00c8d4e825f05c405385ff20f504b625684a501f102de05b85328253081409d41258822103c4484123860a1542025c04b0129047e48b8a9e82130acc15a832882070b240b389b481fb0abc12b40f98a2e006428940438086112a076c0f901da125462c40f998ba41cc62b83d318bd03b6076907318ad03b61e78c5e81d7004462640e980060262070c481027a423206cc1b500360a3a068c0d101362a22068cb671e322d1205bc0b707461f6a005c687001502d600c83a0815f00641bb40939f423832048ce2303c62e5203ac01903f901560b8870a80a73c0402a805280bb18a42c2405b84221eb2019c03f006500d61e983cf1a890066287851120720cfc00c80930ade15b40378223002a038424f877714260d242d28436803301d481c833f003200d402d87dd037601741bd83d31ab62dd4048843d005e086a02ed0390ad2006419f850f07a60e2c69a405b806a02bc81c833f0a1e15a402d838b1a61016e81c8569067e02bc4aa80191f8612d428785110dd23f44041807516e2) (ReplayFast.packedGroup 6 0x8fc0a4405f805a044402f801702a61534122802901d201bc040812d05ee05241a38fa5047e0be480e8d671d3a0ea416484c101ae21dc06085fd027e0efc2918209079219d44d18661003d020600b822502a5017e089802d802e054c2a687b1002e00b40149039004a00dc0ef402d802e054c01486312062000c2778a9b0b260b1c08a40278a9a1ef402f902a802f054c44e801701ca207a00bc01704f204c44d68027030e16044f4824b023603da013c01704f2207c0a9802d01e60cbc4f440178262054c44e881f002e03cc436886901020a1c01340818262054c40f801701e621b443483850676009e01080f6802f04c4013801705de22740bd824b01ea061407b4027913a207c0a98015034605b40404017807e038c40f889d02a625140c5813904f216dc3098843002e034c0b381310b4209e465d881f02a6253434d8027027a150442990bf10c104e665d8131007e038c40f8153128a062c13c8843027209f406990d70ed608343478f9301ee065c4a69101058504e6421881f02a604e40b3c7f904960a040bd41398262207c0a9816f027a214c06b816710ce04e4436418b8262038c40f815310d226b40c6818b005a061c2c089e9049604f407b418d90d200fc40f81530236034c86b88d30ed641b20c5c31b063a06744dc413d82320b8c65d8c24823709e441789ad19760cb44a6802d0d3e061c345827b13bd039600a81a305ea020647482d700b6015c040402d805a039407b402d84f2054c40f90bf139a0cec3478fcb0256173c1df89e5083200b466340e58262054c40f820d113a09e40b880e5218226b448589e901e71e3c2e3833d1b0d039665d813105de253434f87230d161a1440f889d04f2099c0a9806f081227a42ca811b13ca035c13e82bd0576039417a89ad0b423f6416185ad01e604f20b6c2f5113903d61258029103e054c20487e105c203dc12281bb026205b442188690c52214c2d0827f02de0d5c08c818b0d3e1a8c27482c510c21a2c367860302b603d416186b9080a0f820c5d0cf203a065c10282fd058505b6014824b01ee207c0a98409030e04640b682e102621f8413c8e57135a09fc16280f513bd061e13c89b8830b03b407388a68023004404a41818496023a02dc1870312068c02d417f84320d320bdc84310d6214c2c0886c82f341cc0864175868e23441a6402f805e0dc20a7c4fd0a0200720a0d07310a904d681d810c8187043452a81bb021a04d40618640826b0434885811303a1043609a8141021904d673f8f030282348c0888134828303a40a082411d7105060a08c71056e3c0a0a0c141022239fa0a0c2ab1e0504d615c8c70824f000c163410d9a460abc78140ff880e42b207bc8d304f21fe206ccf4d1e8a10ec64a40d7841a1742053cc3f18760f4c61940a59ed62faa03cc3d31765018e27780f9009f092c02781ed0356017e031805f009e07b406b8519203a0b440f684d7094a18b400d854d07ca0e4c088876702ca10c42314063847e035a02fc04f03da0bda027c0d709ae129403c804f0032018c0d1823f203a3f0c477805f1275018e03180a700f213644b04063814e013c0d484d9094e054c03180ab014a0a2a053c07901ee06a425384ef04962a84053902105b63c040dc40a78496032a027c519003618b403c80f701ae06a426b84d9094e08fc053856d144212547b2804f04da118c4b040a7a1561d7406c905280f306a4053806314c2136425389450346054c3bb8aa100f1029e07f80a7014b068c00c84d709b2129c24a80a52042418a053c519014e298207fc0ff0032029c17440ff81ae08fc277824b1e02106480e81b880bf17b42f5805f0832407426340d789b22ac406b824b09b2053a06bc1a9094e092c76a40a5814a0cf408640a599962a8424a843111061dda031d0390a6e035c0f7801b00c6164405b80a5056a07c2052c33d01ae07b40f7801b00c628fc05240d780361462052c0b70b22060415782b9154203b200dc0a5003213bc05380e9215641545bc902b09b20314359905301fe006c22a828f04420c22052c0a7014a240a05ecbe30ed21f8a052c019049640e40528019018a029c1d5854d0a96185c074845505ee116c07d836700360502053c0a72072092c2b6862d00323c0404c86690d4e009422a8149048210dc01980d6814f092c04c84ef08aa0064125856d0c5a3c043349053086e029c05e8ecd021b125400340bd84b2049c24a9020814f115412586690c5a15b400c902b09b23c048298fa520be10dc2c99039029208fc0c540a592b20092036c0a713f60294351865b0d3e1c8c31489f30006236c43d90e90aaa0cb4036846f090a3b244fa40a58c52000c4a688da80db27ec4f9859f0c5e126c20089d70006236c0ba887b014a01b469d8717141a35ac0ad869f0dba11341cf8764814b18bc24d840110f605d483080b913ae27ec4f9859f0582057c00188db02e2029c1ab869f0d461a2c32d864f000e029419e80bd137a019c08c827b026a26cc07187a2814f0bbc4fd40a590f6056c05380a513da26cc0ff810c82eb18a44fd40a5814a029c05c895d13d901de2fd86030ad5014e01b805300ed05ae0018adc82d320e43fe401385c2034404d80130562302c1cc8c0882cf0cf438a41659f86024a091c59f024505860b0891f174905861cc83a51ca5024e22981010125))) (q (q (ReplayFast.packedGroup 6 0xdc0a5857b0686040c150825c806f07f400b8419203a224c114402f818229a43ea83d3092a28ac027402d809600dc839801f006602641208ecd1e0200bc0169113002e07b400c805b092a02dc2c882b90835016e00b836f00b60514075807c80b7106480e8882805b07f429b8017167e094c24a83d3005900be017801703fa14dc4ba402f8cd2006401785fc809f255411782b914c900be17a8a3f0519007e839804d0a320264120804d010200bc00f8495009d007e083801f002e04b42c8805b03a6064405e80b11f8502063ec804d809e041c019809904820134839849508ba15ec15c8342809b005c017c02f013201340408033048241cc0278083092a06b2041c22305ca238c4bc8701079212a461a82b91c390206839804f020e1f640408495109502060178099044601340198241009e020404180a512f1020e1118303006205cc33386af0fda02ca040cc3f18660f244718c35010a1c02038c49500090136017804f020e00cc04c82411e0230040388ce92072013405d8cac809b33645b1804d01021254045408199d200ac2a1405199b2339c2658cdb09a6023415286a919a63e2c0a180510afa28d2038c0990482041c0198c01005e19a4780907316c633640488071088633a2038ccd919ca00ac38e8ce9054a334c32f8071195900be04c8241010233a401980990482020460086691e0200bc01d82a50cbe334a017c09904820204673802f0106337481c83c919b100be04c8241020e0204780804f1d9a32f40198c010176339c3448cd9005e036c042cf1d221100be66c835d16c602146568ce70996148c0bb822319c215fc017867b0c6e066c27386ff19b6337451583cf000900be66c8b630d5e00bc1e484d301160da466e40bb88ae0a946694081813209040198080810b021439284430381029624a8005079e02cc61940819e02041c4ad81db010212e422b849e80b71f1c20184110ad22032027c05b20e602641208ecd0cd2013c26e834705ee014c085840d0c5e2c8c81085ef014a10dc2e281af0a9e12c4049404f80b60264334834705ee014c810851506ce013c1c7405b8cd23b3404c8241020e41cc019833d00b60bdc78091130a3218c484084010ada008c2b887d480b720842158431025205a4494801d101e26544904015802a016a05ac0150a51029600a877880eb0224441815101ce0c52037c0d71005009e05280b5178e030c0078b8f0abe02ec5b481d500de02940648bbb07962efc5118027177a01d40bf40c987a62f1a062c04100b3020c02c40bb814a2f1c52a80bb1775030e81c8bbb178e029405dc3d3016b12545e140af801a01aa052d07317762f041e78bc680eb2ef483983dc80a7014c24a80750496014c00d8017207219a4242801f07562b242b483b308561c02040c1c112b60ae404240758f6e0dda031c2ed05de0072029c007016a014c12586690132018c7b290210642116a029c0530496026403180251eca40e464d40639eca018c64d405f82c23934724839f1739008e001807505c2008c3fc886b02de0cb4431812310c9008e00f841700ea000c170801702e2008c314805f01920d9203ac00300ae0b1c6c2402382e2005c0068a6106b61a8c327802301fe2722011c171002e0034530835b0d46193c011805f802e017a011c171002e03fc01189ca80bf03fc4e7400d80be00643d8854706ee295465f8017092a0592000c0010142028c006405f80ea18c402f40758006023c78086691ec2005c03a807305ea06e42578a2f093d01ae43489e7002e0204036404784820262005c85500162162007d0731d7a3b841e98edb07ee020c7e4834d1dc6003c15c8d18801f3b846fd84891b7601241a6844300820fdc6ea82b100d639d400780eb1b16091c05c4035856e3ac200fc0af021e007c2dd8047021a00d40b18027075d00d601a81631e91011e0238376806b11bc05780cf018605141e98083006a35240208058806b02bc06780c307a611bc065401f8176035c18d80e9015e031411f800502f20db401a84d501960f4c6e580d3014a252c00f86611f16005c1cc8f1703ce2de40128d9505c201341238a7109ca007455a880681a702bc02940cb800a02bc7a480cf03a606f45f585931b3100d60bc80bb01ae00d46a440bb86ee02ec81c810c817703a4002814d01aa034c05d837704460db407181d30196325c1e48c8701ca3c0422c8c930f7e238c889841a81c70db406980bb16a616fc05e40d58176035c60781350b7e035206bc24101d103561b680e90482243a069c0af01a502ee05780bb01a705344ac40bb817603a412080d51a9102ee18d80e9048208fc0a68f0101c60ddc057907301a6009405d905281a741cc08683c901a6133c00280e303f611bc07480af044603142ad82e10572373c5f68f350a46074c00f80e504a20074330845108b218842d886d31e8e1c8421c87b50e3616e42f140d381c607ec66481770a4641cc6a5810d121e034c072845901ae350a072c5691fa1035e2bf844306ba1f74228845f10f218ec35684a106e2137c2c88fcd0991034e071825a818b13ec1bb400f83ca003a040c02313bd017e00c9030805b1f7c4b383a51c25009e041813a802f005c01480e902a6153401680270f6203140a4835f09b208ec1dd4027805a005c0a98029004e000c02f40278a9a03a43de80271ace) (ReplayFast.packedGroup 6 0x21b403282e10f0a1a84389800311ae194c3c8807713a2263c80e8049040a083418089ba80df019417a846513d501b687985a3219a138c0e7841f033e0334227406ba0e6002a02dc535003d014e0a78052801b003402d4051801a0142013c00d004d00fe006803e80cb0034035405d801a01b2029c00d02bd013e0068088809b00341fa404b801a0492024c00d0a71011e0068b048083003428c403d801a267a01dc00d100100ce00689a4805f003441d402d801a2312014c00d0831009600689a680370024019842e8017002c00d83df00dd002e00582e509721ddc1d2811312b5002e0118057127e0adc3e68057008e3fc4251800a8047006c8398e0f003e00440208dd501b9006e21780090eed00561218011847a010412080490022000c00a801b14aa23343808957092e0f64189805710961f8200dcf9d170900561208003002208f4020801b002a295488c8092802b010452a80148037003403682410006004402080231302295405c91190ace0ed439a80fb11ba1ecc0ff862700f5005688c848d0f420ed2008c011000601240068b0508da165c19480e7002a003413b827510010056006804e8023000c0208049002a0794008800d011200b44414015801a015c1208003047a012480c906f002a220c03a900100510056001801b047a090402482590c2621d418b817511a2009483984950029009676b82b11cdd006e006801b009200941258023011200b61928f62804b006c120804900060094014c00d14a600bc0444025801a10040208a55012a446409582150241008e11e80410482092c6d786691009006e006806d047a00944414015801a08f400d802300da220c00a8025a03a1e32011c241000e08f40248431007617241898023010d00560068241000e01b44418025002a07fc12f827910fd0096006823d110601b40c4804103ca073442482df0b12027c82e852a803700341208007008201245c2806f022e01b4170854510fe27fc0b887390d46193c00d805d2116027c012401b803e10042ae8f691326006a012c8490171007e00f802519ce38d401982af1bdd0096024801fa0e630fc00f8ce7055a37bc15980091bf9007e00f8e0d05f60314080401f9c1a031418f4019813603f46ad400d80ae0064004800d02920062006c003003200341bb82f720e604440268631082e40c418781cb003d008e2cb817d007900660068029000641cc01281ab001a00a4839802516f2000c00c837710aa10047808023036100a62a68fa502760064006906f207a12cc3bb4019801a003c2a68fa50006412c001800d001e15347d2905f001a03a4007906f015a40f2006c00300ae0034839802900a5003600680410006012a006c00320e600340168029003100b6001802c80333c0400c80c70f61014e03980650482010411e80530032326c04a911900fe0c5c46883b480b3015c02c4061857203b202cc05920e62eb202ccbb700f201642df826e80b3018402083c900b22ec2030c0ed16ce0ae45dc405f81f6049c08a405b881e10442cb888e80a301ac20987f910ca219c20e84450db2197423940458f76444c05b4033800600ca00fc401003d00fe1fa85951ec500ee03086c28063026c6be82b118110076022825b007e05aa00dc51f006230f2007c01b05ee016c8398051003a01c401d8b790592005c01d85030b26003c02f8111053a098a038c05b096201c41338448803b01c4132801c80b7006c02881490a31006e03882670102007403e80510962006c1c2805a8037006c00b408184ca01c203ec07104ca1124258407180fa01442588071107a0e14029883e80e301f441e84b100e2014400b8503010220fc0a4832f001d020600d819480fb09d4038c4b1002e033c2b488fd003a18a4001807100c625340ae869f02ae1b744a9890080a3000c028827500fa0204028883d05e218a44a6869f0e4623ac2cb90e9025d0206132805080fb014413287f280a301440018071912e099c3f74051896204cc00e80e911d6165c073856900e20cf40288119012e23ac00b811d0036111c22486d90cba04da038c8eb00b6041401f80ee80b7241c133881880a323e41338808809f01440af4027804e013a028c2790fdd013e11e84b1041e057c007855f019e3b747e48d38804f009c0f0800e806f104c002403193c20012017c0e7069900b604c800902a9007e2ad8023015e0bda004c00320e6014404c8241003e013c083803103fa00b401986691e0200bc004803680a300cc04c8241005a127a027c099048200b40188107003e07f429b8140806300cc04c8241005a041c7808031009e444c4e0884b092a0ae4053404f99ce3364269808b1456036a018c02d003e006404c82410fba07b40198031020e06ec1118ecd0cd23c040278ce7197a30046748cad0a46444c028404f947e016c889804e80b7238c3808b8512ae28a43a0404f82e6199c3218e011f4e2e42004c2451d9a0264120801f005a00cc0dd82230012013c1e983cf00e2338a027cecd0132088c1208033003e06ec016800911c60f3c4ab8004801307ac0188cd91b4a2e440b985230cc219d41058009146100de52b8892805f06ec04c82231c1a339c4bc88e2805b0264016833d20e6007c01982410cd23c040838037002e0bd4144802f0bf900de00b8099005a0cf40299073003e00cc1208ecd03fa)) (q (ReplayFast.packedGroup 5 0xe83980190006008c00b811300bd000e00c802b0012000c021402b8046005c01581fd00ca125453e80548057044c00cd0730406008c01c80b5003202ac06f806f00ba157c022402980ce00a2011c0470376008c035804f007a07f40159073009500ae015808d0d62191429b8fa7005d013e08987768093015c1344013a0e6049c00940278092013c1d280508027004c0364021804e0052006c00d0041003e122800e807f091401f401f803e0242038c1e700410136122804c80df007c42e406d803e3602034c9170041019e867802080cb007c2964061848a2a7a02fc01f0af5016e00f874c80b3007c2c84055803e2552028c01f19fd013e00f8d088097007c66c4049803e2d9a023c01f180100f600f8b628067007c6aa402f803e336a016c01f1ab5009668e801fa0e6049c00f81830212009200fc127001200b4000c01700ca007c0028000805b00bc0c1802d092a026c00c80ed07a618fa016c02f005a060c06883a304b5007600e8046805f060c04d80611af900960128d3907a629ec1a682b9079e125476b402d8226049c033809b00b100960c183408043000c0128005005e00b40268021009d00b60018033000a00b43f94033800600145c1802f0066001441f80250c560bbc1aa86a308263ef423e899c806700940018021005f0014012883d118e05644d4402d804a09e402d88c8804b00b40028024805b000c0168033005e012405c402f8baa000c0168335006600bc01f82ef00aa00f2024d08d0d3a1c6c19a802f02e21b5c30081a0800314d400040458076342407080ec8077026c0244037806e09a200cc0191a160184759403784d6098a006c20d002900160028495000e0024125808f024e017c839862f045a00341ca805f0c5e027200ec50300a500362f787670861001600e81810496049c002803706de00348398343021a039c208840f007500de0328017006e21aa002c62f093612142378127003a06041258045002e001403284130ff2165c0738050808b0dbc025800d20e604341a1841101ce00ea006c36f207204340068f010089012e1b7840f09fa043481c806901b1007602e824b013219a40088f610096218c209801c809719a47b0809900220174207801d8b76026400880090039012660a82b11ab1000600082ef13d50006025800110da01943c2869f0e4618ac4f1850b13d5000643680650f0a1a8c327869f0d161b74000862b0f86005c09380ed028e02fc4f1802b21161614033815b0142028c02f806d13610006032862b0f8621b43e0801705c21e1434f86a30d16193c4f5804b009201bc27f89b10b4203c405f80010b09012600b804b003e) (ReplayFast.packedGroup 3 0x7480010022001483980030082019400f800f00d100160898127000a000c7f7800b001e015c020803700e208ec031801d004200d40764005824e41cc0018041000a02a4013805300750016001804116c2018c0244003824e0044003800320e6004c0fb8019002e016427680f9001200542dd805b00360034002803e803704b408f4019801210ba009c00720e6096c3bb801700ae03441d1803100a1001e24a8019000e004c00d8023001a00fc026802d0066177c01240238006006400a801303da04b4030802880330024009c05703f21ddc00b85370025))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25384 : (runProg 6 (evenMask 217) (s25384,get4 s25384 0) p25384).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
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
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h70 h72 h76 h88 h90 h96 h100 h102 h108 h112 h118 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u76 Z2275 76) 108) 112)
  have u106 := (R u112 (R u108 (R u76 Z2281 76) 108) 112)
  have u124 := (R u112 (R u108 (R u76 Z2287 76) 108) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s25384 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4765 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1021 u88 88),(R Z5854 u107 107),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2030,(R Z7039 u88 88),Z2030,Z2030⟩,⟨(R u63 Z3237 63),(R Z7522 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4889 u72 72) u107 107),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u26 Z1238 26),(R Z6290 u122 122),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u38 Z2368 38),Z7142,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3543,Z7646,Z3543,Z3543⟩⟩,⟨⟨(R u76 Z593 76),(R Z5216 u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1471 u31 31),(R Z6562 u118 118),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2666,Z7229,Z2666,Z2666⟩,⟨Z3795,(R Z7752 u118 118),Z3795,Z3795⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5452 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1786,Z6770,Z1786,Z1786⟩,⟨(R u49 Z2921 49),(R Z7341 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4254⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4791 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1075,Z6006,Z1075,Z1075⟩,⟨Z2104,Z7065,Z2104,Z2104⟩,⟨(R u63 Z3265 63),(R Z7548 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z302 15),Z5068,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u26 Z1296 26),(R Z6386 u88 88),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u49 Z2524 49),Z7167,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3617,Z7670,Z3617,Z3617⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5292 u106 106) u107 107),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 Z1504 32),Z6639,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2706 49),Z7249,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3859,Z7784,Z3859,Z3859⟩⟩,⟨⟨Z941,(R (R Z5497 u107 107) u124 124),Z941,Z941⟩,⟨Z1830,Z6811,Z1830,Z1830⟩,⟨(R u63 Z3025 63),(R (R Z7397 u118 118) u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4458⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4826 u72 72),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1119 70),Z6131,(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨Z2155,(R (R Z7094 u88 88) u122 122),Z2155,Z2155⟩,⟨Z3352,Z7581,Z3352,Z3352⟩⟩,⟨⟨(R Z377 u6 6),(R Z5092 u100 100),(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1343,Z6454,Z1343,Z1343⟩,⟨Z2541,Z7190,Z2541,Z2541⟩,⟨Z3661,(R Z7696 u122 122),Z3661,Z3661⟩⟩,⟨⟨(R u70 Z702 70),(R Z5321 u107 107),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1546,(R (R Z6710 u118 118) u122 122),Z1546,Z1546⟩,⟨(R u63 Z2814 63),(R Z7271 u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3883,(R Z7816 u122 122),Z3883,Z3883⟩⟩,⟨⟨Z973,(R Z5692 u106 106),Z973,Z973⟩,⟨(R u38 Z1925 38),Z6832,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z3151 127),Z7445,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4585 u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4860 u72 72) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1185,Z6194,Z1185,Z1185⟩,⟨Z2338,(R Z7117 u122 122),Z2338,Z2338⟩,⟨Z3488,(R Z7622 u122 122),Z3488,Z3488⟩⟩,⟨⟨Z455,Z5186,Z455,Z455⟩,⟨Z1394,Z6518,Z1394,Z1394⟩,⟨(R u49 Z2597 49),(R Z7209 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3724,(R Z7730 u118 118),Z3724,Z3724⟩⟩,⟨⟨(R u79 Z748 79),Z5396,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6749,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2874,(R Z7307 u88 88),Z2874,Z2874⟩,(R (R Z4042 u72 72) u124 124)⟩,⟨⟨Z989,(R (R (R Z5777 u100 100) u107 107) u124 124),Z989,Z989⟩,⟨Z2002,(R Z6855 u122 122),Z2002,Z2002⟩,⟨Z3198,(R (R Z7500 u88 88) u122 122),Z3198,Z3198⟩,(R Z4692 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4772 u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1045,Z5958,Z1045,Z1045⟩,⟨Z2036,Z7043,Z2036,Z2036⟩,⟨(R u127 Z3248 127),(R Z7527 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4895 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1282 u90 90),Z6306,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2384,Z7146,Z2384,Z2384⟩,⟨Z3572,(R Z7651 u122 122),Z3572,Z3572⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z5237 u100 100),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1481,Z6570,Z1481,Z1481⟩,⟨Z2670,Z7235,Z2670,Z2670⟩,⟨Z3813,(R Z7758 u122 122),Z3813,Z3813⟩⟩,⟨⟨Z903,(R Z5468 u100 100),Z903,Z903⟩,⟨Z1791,Z6782,Z1791,Z1791⟩,⟨(R u113 Z2955 113),Z7346,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4303⟩⟩,⟨⟨⟨Z35,(R Z4796 u72 72),Z35,Z35⟩,⟨Z1080,Z6019,Z1080,Z1080⟩,⟨(R (R Z2130 u106 106) u107 107),(R Z7080 u118 118),(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7553 u88 88),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u15 Z320 15),Z5073,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1300 26),(R (R Z6398 u88 88) u122 122),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u113 Z2528 113),(R Z7171 u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3632,Z7682,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z657 79),(R Z5297 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1510,Z6662,Z1510,Z1510⟩,⟨(R u113 Z2739 113),Z7254,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3864,(R Z7795 u122 122),Z3864,Z3864⟩⟩,⟨⟨Z951,(R Z5508 u124 124),Z951,Z951⟩,⟨(R Z1840 u44 44),(R Z6817 u122 122),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R (R Z3068 u107 107) u124 124),Z7411,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩,(R Z4488 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4832 u72 72) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1153 u31 31),Z6155,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2210 u44 44),Z7098,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3393,Z7588,Z3393,Z3393⟩⟩,⟨⟨(R u1 Z415 1),Z5101,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,Z6470,Z1369,Z1369⟩,⟨(R u49 Z2545 49),Z7195,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3682,(R Z7704 u122 122),Z3682,Z3682⟩⟩,⟨⟨(R u70 Z715 70),Z5326,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z6734 u88 88),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u127 Z2837 127),(R Z7276 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨(R Z3986 u72 72),(R Z7828 u118 118),(R Z3986 u72 72),(R Z3986 u72 72)⟩⟩,⟨⟨Z977,(R (R Z5761 u100 100) u106 106),Z977,Z977⟩,⟨(R u38 Z1930 38),Z6839,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z3162 127),(R Z7466 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4628 u107 107)⟩⟩,⟨⟨⟨Z153,(R (R Z4865 u72 72) u100 100),Z153,Z153⟩,⟨(R u32 Z1191 32),Z6207,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2344 u111 111),(R Z7126 u118 118),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3496,Z7633,Z3496,Z3496⟩⟩,⟨⟨(R Z481 u12 12),Z5196,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u32 Z1399 32),(R Z6527 u118 118),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u113 Z2621 113),(R (R Z7214 u88 88) u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3739,Z7734,Z3739,Z3739⟩⟩,⟨⟨(R u79 Z754 79),Z5409,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6753,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2883,(R Z7313 u88 88),Z2883,Z2883⟩,(R Z4152 u100 100)⟩,⟨⟨Z1000,(R Z5787 u100 100),Z1000,Z1000⟩,⟨Z2009,Z6866,Z2009,Z2009⟩,⟨Z3203,(R Z7505 u88 88),Z3203,Z3203⟩,(R Z4724 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4778 u72 72) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1053,Z5978,Z1053,Z1053⟩,⟨(R u38 Z2043 38),Z7047,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u127 Z3253 127),(R Z7532 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u70 Z290 70),(R Z4902 u72 72),(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1287,(R Z6342 u118 118),Z1287,Z1287⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7151 u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3589,(R Z7658 u118 118),Z3589,Z3589⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z5256 u124 124),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1494,(R Z6594 u118 118),Z1494,Z1494⟩,⟨Z2686,Z7239,Z2686,Z2686⟩,⟨Z3828,(R Z7766 u118 118),Z3828,Z3828⟩⟩,⟨⟨Z913,(R Z5481 u106 106),Z913,Z913⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6796 u88 88),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u26 Z2972 26),Z7359,(R u26 Z2972 26),(R u26 Z2972 26)⟩,(R Z4332 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4801 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1087,Z6102,Z1087,Z1087⟩,⟨Z2141,(R Z7084 u88 88),Z2141,Z2141⟩,⟨(R u127 (R u112 Z3298 112) 127),(R (R Z7563 u88 88) u122 122),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u79 Z344 79),Z5080,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1304 26),Z6410,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u113 Z2532 113),Z7177,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3641,(R Z7686 u122 122),Z3641,Z3641⟩⟩,⟨⟨Z669,(R Z5310 u124 124),Z669,Z669⟩,⟨(R u32 Z1514 32),Z6691,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R Z2750 u118 118),Z7261,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3874,Z7800,Z3874,Z3874⟩⟩,⟨⟨Z964,(R Z5616 u100 100),Z964,Z964⟩,⟨Z1886,Z6821,Z1886,Z1886⟩,⟨(R Z3095 u44 44),(R Z7432 u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R Z4558 u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4837 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1171,(R Z6163 u118 118),Z1171,Z1171⟩,⟨Z2295,(R Z7105 u118 118),Z2295,Z2295⟩,⟨Z3399,Z7601,Z3399,Z3399⟩⟩,⟨⟨(R u65 Z437 65),Z5137,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1376,Z6483,Z1376,Z1376⟩,⟨(R u49 Z2549 49),(R Z7201 u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3688,(R Z7711 u122 122),Z3688,Z3688⟩⟩,⟨⟨(R u15 Z726 15),Z5351,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u32 Z1617 32),Z6739,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u127 Z2847 127),Z7287,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨(R Z3998 u72 72),Z7837,(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩,⟨⟨Z981,(R Z5767 u100 100),Z981,Z981⟩,⟨(R u38 Z1938 38),Z6844,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u127 Z3166 127),(R Z7484 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4652 u106 106) u107 107)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4877 u72 72) u107 107),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u32 Z1197 32),Z6222,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u38 Z2353 38),Z7130,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3505,Z7637,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z524 15),Z5205,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u26 Z1409 26),Z6539,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2632 113),Z7218,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3763,(R Z7739 u118 118),Z3763,Z3763⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5431,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1736,Z6760,Z1736,Z1736⟩,⟨(R Z2906 u118 118),Z7329,(R Z2906 u118 118),(R Z2906 u118 118)⟩,Z4172⟩,⟨⟨Z1010,(R Z5822 u106 106),Z1010,Z1010⟩,⟨Z2016,(R Z6873 u122 122),Z2016,Z2016⟩,⟨(R (R Z3225 u118 118) u122 122),(R (R Z7511 u88 88) u122 122),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩,(R Z4752 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4783 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1070,Z5991,Z1070,Z1070⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R Z7052 u122 122),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u127 Z3259 127),(R Z7542 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R (R u70 Z297 70) u72 72) u102 102),Z5060,(R (R (R u70 Z297 70) u72 72) u102 102),(R (R (R u70 Z297 70) u72 72) u102 102)⟩,⟨(R u26 Z1292 26),(R Z6358 u88 88),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u112 (R u108 Z2497 108) 112),(R Z7157 u122 122),(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,⟨Z3613,Z7664,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5275 u100 100) u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1499,Z6615,Z1499,Z1499⟩,⟨(R (R Z2698 u100 100) u124 124),Z7245,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3832,Z7779,Z3832,Z3832⟩⟩,⟨⟨Z922,(R Z5491 u106 106),Z922,Z922⟩,⟨Z1822,(R Z6803 u88 88),Z1822,Z1822⟩,⟨(R u26 Z2984 26),(R Z7381 u118 118),(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z4360⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4807 u72 72) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1102 u6 6),Z6118,(R Z1102 u6 6),(R Z1102 u6 6)⟩,⟨Z2145,(R Z7089 u88 88),Z2145,Z2145⟩,⟨Z3320,Z7569,Z3320,Z3320⟩⟩,⟨⟨Z360,Z5085,Z360,Z360⟩,⟨(R u26 Z1308 26),Z6438,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u113 Z2536 113),(R Z7186 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3649,Z7690,Z3649,Z3649⟩⟩,⟨⟨Z694,Z5315,Z694,Z694⟩,⟨Z1520,(R Z6699 u122 122),Z1520,Z1520⟩,⟨(R u38 Z2769 38),Z7265,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3879,(R Z7807 u122 122),Z3879,Z3879⟩⟩,⟨⟨Z969,(R Z5669 u100 100),Z969,Z969⟩,⟨(R Z1919 u102 102),(R Z6828 u122 122),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z3125 63),Z7437,(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4572 u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4843 u72 72) u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1179 u88 88),(R Z6178 u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2326,Z7111,Z2326,Z2326⟩,⟨Z3455,(R Z7611 u122 122),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z447 65),(R Z5173 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1389,Z6494,Z1389,Z1389⟩,⟨(R u113 Z2571 113),(R Z7205 u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3715,(R Z7722 u122 122),Z3715,Z3715⟩⟩,⟨⟨(R u15 Z732 15),(R Z5379 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z6745,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨Z2855,(R Z7291 u122 122),Z2855,Z2855⟩,⟨(R (R Z4022 u72 72) u106 106),(R (R Z7842 u118 118) u122 122),(R (R Z4022 u72 72) u106 106),(R (R Z4022 u72 72) u106 106)⟩⟩,⟨⟨Z985,(R (R (R Z5772 u100 100) u106 106) u124 124),Z985,Z985⟩,⟨Z1978,Z6849,Z1978,Z1978⟩,⟨Z3194,(R Z7490 u88 88),Z3194,Z3194⟩,(R Z4672 u106 106)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4883 u72 72) u106 106) u107 107),Z194,Z194⟩,⟨(R u32 Z1202 32),Z6242,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2358,(R Z7135 u118 118),Z2358,Z2358⟩,⟨Z3521,(R Z7642 u122 122),Z3521,Z3521⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5210,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1447,Z6554,Z1447,Z1447⟩,⟨(R u113 Z2636 113),(R Z7225 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3773,Z7745,Z3773,Z3773⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5441 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6765 u88 88),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2910 u88 88),Z7333,(R Z2910 u88 88),(R Z2910 u88 88)⟩,(R Z4214 u100 100)⟩,⟨⟨(R Z1017 u88 88),(R Z5846 u106 106),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R Z2025 u111 111),(R Z6882 u122 122),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R (R Z3229 u118 118) u122 122),(R Z7518 u88 88),(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩,(R (R Z4758 u72 72) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4767 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1022 u88 88),Z5883,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u38 Z2031 38),Z7040,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u63 Z3238 63),(R Z7523 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4891 u72 72) u107 107),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1274,(R Z6294 u88 88),Z1274,Z1274⟩,⟨(R Z2371 u48 48),(R Z7143 u118 118),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3547,Z7648,Z3547,Z3547⟩⟩,⟨⟨(R u76 Z594 76),Z5219,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1478,(R Z6563 u118 118),Z1478,Z1478⟩,⟨Z2667,Z7230,Z2667,Z2667⟩,⟨Z3799,(R Z7753 u122 122),Z3799,Z3799⟩⟩,⟨⟨Z864,(R Z5465 u100 100),Z864,Z864⟩,⟨Z1787,Z6772,Z1787,Z1787⟩,⟨(R u49 Z2932 49),(R Z7342 u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4256⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4792 u72 72) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,Z6014,Z1076,Z1076⟩,⟨Z2108,(R Z7066 u118 118),Z2108,Z2108⟩,⟨(R u63 Z3266 63),(R Z7549 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z305 15),Z5070,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u26 Z1297 26),(R Z6390 u88 88),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u113 Z2525 113),(R Z7168 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3618,(R Z7671 u118 118),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z647 79),(R Z5293 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u26 Z1506 26),Z6642,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2707 49),Z7250,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3860,Z7791,Z3860,Z3860⟩⟩,⟨⟨Z948,(R Z5498 u107 107),Z948,Z948⟩,⟨Z1831,Z6814,Z1831,Z1831⟩,⟨(R u63 Z3037 63),(R Z7399 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4462 u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z4828 u72 72) u100 100),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z1124 u88 88) u118 118),Z6138,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2156,Z7095,Z2156,Z2156⟩,⟨Z3357,Z7585,Z3357,Z3357⟩⟩,⟨⟨Z378,(R Z5095 u106 106),Z378,Z378⟩,⟨(R Z1363 u31 31),Z6455,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u49 Z2542 49),Z7191,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3671,Z7698,Z3671,Z3671⟩⟩,⟨⟨(R u70 Z705 70),Z5322,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z6711 u118 118) u122 122),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u63 Z2815 63),Z7272,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3885,(R (R Z7817 u118 118) u122 122),Z3885,Z3885⟩⟩,⟨⟨Z974,(R Z5693 u107 107),Z974,Z974⟩,⟨(R u38 Z1926 38),Z6835,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u127 Z3152 127),(R Z7451 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4587 u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4861 u72 72) u100 100) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1186,Z6195,Z1186,Z1186⟩,⟨Z2339,Z7118,Z2339,Z2339⟩,⟨Z3489,(R Z7629 u122 122),Z3489,Z3489⟩⟩,⟨⟨Z459,Z5191,Z459,Z459⟩,⟨(R u32 (R u26 Z1395 26) 32),Z6519,(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨(R u49 Z2598 49),(R Z7211 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3733,(R Z7731 u122 122),Z3733,Z3733⟩⟩,⟨⟨(R u79 Z749 79),(R Z5400 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6750 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2875,(R Z7308 u88 88),Z2875,Z2875⟩,(R (R Z4044 u72 72) u124 124)⟩,⟨⟨Z990,(R (R Z5778 u100 100) u107 107),Z990,Z990⟩,⟨Z2004,Z6856,Z2004,Z2004⟩,⟨Z3200,(R Z7501 u88 88),Z3200,Z3200⟩,Z4700⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4774 u72 72) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1046,Z5962,Z1046,Z1046⟩,⟨Z2037,Z7044,Z2037,Z2037⟩,⟨(R u127 Z3249 127),(R Z7528 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4896 u72 72) u124 124),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1283 u90 90),Z6310,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u112 Z2390 112),Z7148,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3575,Z7653,Z3575,Z3575⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z5240 u106 106),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1482,Z6586,Z1482,Z1482⟩,⟨Z2671,(R Z7236 u118 118),Z2671,Z2671⟩,⟨Z3816,Z7763,Z3816,Z3816⟩⟩,⟨⟨Z906,(R Z5470 u100 100),Z906,Z906⟩,⟨(R (R Z1812 u100 100) u107 107),(R Z6791 u118 118),(R (R Z1812 u100 100) u107 107),(R (R Z1812 u100 100) u107 107)⟩,⟨(R u113 Z2956 113),Z7350,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4318⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4797 u72 72) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1081,(R Z6022 u118 118),Z1081,Z1081⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z7081 u122 122),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R Z7556 u88 88) u122 122),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u79 Z340 79),Z5075,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1301 26),Z6402,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u113 Z2529 113),(R (R Z7172 u118 118) u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3633,(R Z7683 u118 118),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z658 79),(R Z5300 u107 107),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 (R u26 Z1511 26) 32),(R Z6667 u118 118),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u113 Z2743 113),(R Z7255 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3866,(R (R Z7796 u118 118) u122 122),Z3866,Z3866⟩⟩,⟨⟨Z952,(R (R Z5610 u100 100) u106 106),Z952,Z952⟩,⟨(R Z1844 u44 44),Z6818,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z3086,(R Z7421 u118 118),Z3086,Z3086⟩,Z4496⟩⟩,⟨⟨⟨Z88,(R Z4833 u72 72),Z88,Z88⟩,⟨(R Z1154 u31 31),Z6158,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R Z2212 u44 44),Z7100,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3394,Z7590,Z3394,Z3394⟩⟩,⟨⟨(R u1 Z424 1),(R Z5128 u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1370,Z6478,Z1370,Z1370⟩,⟨(R u49 Z2546 49),Z7198,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3683,Z7705,Z3683,Z3683⟩⟩,⟨⟨Z716,(R Z5342 u100 100),Z716,Z716⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6735,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2840 127),(R Z7277 u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨(R Z3988 u72 72),(R Z7829 u122 122),(R Z3988 u72 72),(R Z3988 u72 72)⟩⟩,⟨⟨Z978,(R (R Z5762 u100 100) u107 107),Z978,Z978⟩,⟨(R u38 Z1932 38),Z6840,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z3163 127),Z7470,(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4632⟩⟩,⟨⟨⟨Z154,(R (R (R Z4866 u72 72) u100 100) u124 124),Z154,Z154⟩,⟨Z1192,Z6210,Z1192,Z1192⟩,⟨(R Z2345 u111 111),(R Z7127 u122 122),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3498,Z7634,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z486 76),(R Z5198 u100 100),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u32 Z1401 32),(R Z6530 u122 122),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u113 Z2622 113),Z7215,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3741,Z7735,Z3741,Z3741⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R Z5415 u124 124),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6754,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2884,(R Z7317 u88 88),Z2884,Z2884⟩,Z4160⟩,⟨⟨Z1004,(R (R Z5788 u100 100) u124 124),Z1004,Z1004⟩,⟨Z2010,(R Z6867 u118 118),Z2010,Z2010⟩,⟨Z3213,(R Z7506 u88 88),Z3213,Z3213⟩,Z4728⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4779 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1057,Z5982,Z1057,Z1057⟩,⟨(R u38 Z2046 38),Z7049,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3254 127),(R Z7536 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R u70 Z294 70) u72 72),(R (R Z4903 u72 72) u124 124),(R (R u70 Z294 70) u72 72),(R (R u70 Z294 70) u72 72)⟩,⟨(R u26 Z1289 26),(R Z6346 u122 122),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7152,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3591,(R Z7659 u122 122),Z3591,Z3591⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z5270 u100 100) u106 106),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1495,(R Z6595 u118 118),Z1495,Z1495⟩,⟨(R (R Z2694 u100 100) u124 124),Z7240,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3829,(R Z7767 u122 122),Z3829,Z3829⟩⟩,⟨⟨(R Z914 u90 90),(R Z5486 u124 124),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1817 u107 107),(R Z6797 u88 88),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2977,(R Z7361 u122 122),Z2977,Z2977⟩,(R Z4342 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4803 u72 72) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1089,Z6106,Z1089,Z1089⟩,⟨Z2142,(R Z7085 u88 88),Z2142,Z2142⟩,⟨Z3317,(R (R Z7565 u88 88) u122 122),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z346 79),(R Z5081 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1305 26),Z6411,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u113 Z2533 113),Z7178,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3642,(R (R Z7687 u118 118) u122 122),Z3642,Z3642⟩⟩,⟨⟨Z671,Z5311,Z671,Z671⟩,⟨(R u32 Z1515 32),(R Z6694 u118 118),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u38 Z2761 38),Z7262,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3875,(R Z7801 u118 118),Z3875,Z3875⟩⟩,⟨⟨Z965,(R Z5635 u106 106),Z965,Z965⟩,⟨Z1897,Z6825,Z1897,Z1897⟩,⟨(R Z3096 u44 44),(R Z7433 u122 122),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R Z4560 u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4839 u72 72) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1174,(R Z6166 u122 122),Z1174,Z1174⟩,⟨Z2312,(R Z7106 u122 122),Z2312,Z2312⟩,⟨Z3420,Z7602,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z440 65),(R Z5154 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,(R Z6486 u118 118),Z1381,Z1381⟩,⟨(R u49 Z2550 49),(R Z7202 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3697,Z7715,Z3697,Z3697⟩⟩,⟨⟨(R u15 Z727 15),Z5360,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u32 (R Z1627 u31 31) 32),Z6741,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u127 Z2849 127),(R Z7288 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨(R (R Z4010 u72 72) u100 100),(R Z7838 u118 118),(R (R Z4010 u72 72) u100 100),(R (R Z4010 u72 72) u100 100)⟩⟩,⟨⟨Z982,(R (R (R Z5768 u100 100) u106 106) u107 107),Z982,Z982⟩,⟨(R u38 Z1941 38),Z6845,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z3175,(R Z7486 u118 118),Z3175,Z3175⟩,(R Z4656 u106 106)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4880 u72 72),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1198,(R Z6226 u118 118),Z1198,Z1198⟩,⟨Z2355,Z7131,Z2355,Z2355⟩,⟨Z3506,Z7639,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z529 15),(R Z5206 u124 124),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u32 Z1412 32),Z6543,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u113 Z2633 113),Z7219,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3765,(R Z7740 u122 122),Z3765,Z3765⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5436 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z6761,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7330 u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,(R Z4184 u124 124)⟩,⟨⟨Z1011,(R (R Z5840 u106 106) u107 107),Z1011,Z1011⟩,⟨Z2019,Z6878,Z2019,Z2019⟩,⟨(R Z3226 u122 122),(R Z7512 u88 88),(R Z3226 u122 122),(R Z3226 u122 122)⟩,(R Z4753 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4784 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1071,Z5994,Z1071,Z1071⟩,⟨Z2083,(R Z7054 u88 88),Z2083,Z2083⟩,⟨(R u127 Z3261 127),(R (R Z7544 u88 88) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),Z5061,(R (R u70 Z298 70) u102 102),(R (R u70 Z298 70) u102 102)⟩,⟨(R u26 Z1293 26),(R Z6362 u88 88),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u112 (R (R Z2504 u80 80) u111 111) 112),Z7159,(R u112 (R (R Z2504 u80 80) u111 111) 112),(R u112 (R (R Z2504 u80 80) u111 111) 112)⟩,⟨Z3614,(R Z7665 u118 118),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z622 15),(R Z5276 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1500,Z6618,Z1500,Z1500⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z7246 u118 118),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3847,(R Z7780 u118 118),Z3847,Z3847⟩⟩,⟨⟨Z924,(R (R Z5492 u106 106) u124 124),Z924,Z924⟩,⟨Z1824,(R (R Z6805 u88 88) u122 122),Z1824,Z1824⟩,⟨Z2986,(R Z7387 u122 122),Z2986,Z2986⟩,(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4810 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1107,Z6122,Z1107,Z1107⟩,⟨Z2146,(R Z7091 u88 88),Z2146,Z2146⟩,⟨Z3324,Z7571,Z3324,Z3324⟩⟩,⟨⟨Z372,(R Z5086 u124 124),Z372,Z372⟩,⟨(R u26 Z1310 26),(R Z6442 u118 118),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u113 Z2537 113),(R Z7187 u122 122),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3652,Z7693,Z3652,Z3652⟩⟩,⟨⟨(R Z695 u6 6),(R Z5317 u100 100),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1534,(R Z6702 u118 118),Z1534,Z1534⟩,⟨(R u38 Z2773 38),Z7268,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3880,Z7812,Z3880,Z3880⟩⟩,⟨⟨Z970,(R Z5671 u100 100),Z970,Z970⟩,⟨(R Z1920 u102 102),Z6829,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z3127 63),Z7441,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4580 u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4846 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1180 u88 88),Z6182,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2327,Z7112,Z2327,Z2327⟩,⟨Z3456,Z7615,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z449 65),(R Z5175 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1390,Z6495,Z1390,Z1390⟩,⟨(R u113 Z2577 113),(R Z7206 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3716,Z7727,Z3716,Z3716⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5380 u100 100) u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z6746 u118 118),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨Z2859,(R (R Z7292 u118 118) u122 122),Z2859,Z2859⟩,⟨(R (R Z4024 u72 72) u106 106),(R Z7850 u122 122),(R (R Z4024 u72 72) u106 106),(R (R Z4024 u72 72) u106 106)⟩⟩,⟨⟨Z986,(R (R Z5773 u100 100) u106 106),Z986,Z986⟩,⟨Z1998,Z6852,Z1998,Z1998⟩,⟨Z3195,(R Z7494 u88 88),Z3195,Z3195⟩,(R Z4676 u107 107)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4886 u72 72) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1205,Z6246,Z1205,Z1205⟩,⟨(R u38 Z2365 38),(R Z7136 u122 122),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3524,Z7643,Z3524,Z3524⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5212 u100 100),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1452,Z6555,Z1452,Z1452⟩,⟨Z2647,(R Z7226 u122 122),Z2647,Z2647⟩,⟨Z3774,(R Z7747 u122 122),Z3774,Z3774⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5442,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1765,Z6767,Z1765,Z1765⟩,⟨(R (R Z2911 u88 88) u118 118),Z7334,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,Z4236⟩,⟨⟨(R Z1018 u88 88),(R (R Z5850 u106 106) u124 124),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R Z2027 u111 111),(R (R Z6883 u118 118) u122 122),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u63 Z3232 63),(R Z7519 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R Z4760 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4768 u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,Z5923,Z1023,Z1023⟩,⟨(R u38 Z2033 38),Z7041,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u63 Z3241 63),(R Z7524 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4892 u72 72) u107 107) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1277,Z6298,Z1277,Z1277⟩,⟨(R u112 Z2377 112),(R Z7144 u122 122),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3566,Z7649,Z3566,Z3566⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z5220 u124 124),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1479,(R Z6566 u122 122),Z1479,Z1479⟩,⟨Z2668,Z7231,Z2668,Z2668⟩,⟨Z3800,Z7755,Z3800,Z3800⟩⟩,⟨⟨Z887,(R (R Z5466 u100 100) u106 106),Z887,Z887⟩,⟨Z1788,Z6776,Z1788,Z1788⟩,⟨(R u113 Z2952 113),Z7343,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4288 u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4793 u72 72) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,Z6015,Z1077,Z1077⟩,⟨Z2109,(R Z7067 u122 122),Z2109,Z2109⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R Z7550 u88 88) u118 118),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z5071 u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1298 26),(R (R Z6394 u88 88) u118 118),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u113 Z2526 113),(R Z7169 u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3619,(R Z7672 u122 122),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z648 79),(R Z5295 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1507 26),(R Z6647 u118 118),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2719 49),Z7251,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3861,(R Z7793 u122 122),Z3861,Z3861⟩⟩,⟨⟨Z949,(R Z5506 u124 124),Z949,Z949⟩,⟨Z1834,Z6815,Z1834,Z1834⟩,⟨(R u127 Z3057 127),(R Z7401 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4830 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,Z6143,Z1129,Z1129⟩,⟨(R Z2159 u44 44),Z7096,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3359,(R Z7586 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R Z379 u6 6),Z5099,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R Z1364 u31 31),Z6458,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u49 Z2543 49),Z7192,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3675,Z7702,Z3675,Z3675⟩⟩,⟨⟨(R u70 Z706 70),Z5324,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R (R Z1548 u90 90) u96 96),Z6731,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u63 Z2826 63),Z7274,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3886,Z7820,Z3886,Z3886⟩⟩,⟨⟨Z975,Z5706,Z975,Z975⟩,⟨(R u38 Z1927 38),Z6836,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u127 Z3153 127),(R Z7452 u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4588 u100 100)⟩⟩,⟨⟨⟨Z139,(R (R (R Z4862 u72 72) u100 100) u107 107),Z139,Z139⟩,⟨(R u32 Z1187 32),Z6198,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2342 u111 111),Z7121,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3491,(R Z7631 u122 122),Z3491,Z3491⟩⟩,⟨⟨(R u26 Z476 26),(R Z5192 u124 124),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u26 Z1396 26),Z6522,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u49 Z2609 49),(R Z7212 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3735,(R (R Z7732 u118 118) u122 122),Z3735,Z3735⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5401 u106 106) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6751,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2878,(R Z7309 u88 88),Z2878,Z2878⟩,(R Z4048 u72 72)⟩,⟨⟨Z998,(R Z5780 u100 100),Z998,Z998⟩,⟨Z2006,(R Z6861 u118 118),Z2006,Z2006⟩,⟨Z3201,(R Z7502 u88 88),Z3201,Z3201⟩,(R Z4704 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4776 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1051,Z5970,Z1051,Z1051⟩,⟨Z2040,Z7045,Z2040,Z2040⟩,⟨(R u127 Z3250 127),(R (R Z7529 u88 88) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4897 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1285 u90 90),Z6311,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2399 u102 102) u106 106),Z7149,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3578,Z7656,Z3578,Z3578⟩⟩,⟨⟨(R u76 Z605 76),(R Z5245 u124 124),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1491,Z6587,Z1491,Z1491⟩,⟨Z2673,(R Z7237 u122 122),Z2673,Z2673⟩,⟨Z3823,(R Z7764 u118 118),Z3823,Z3823⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z5471 u100 100) u124 124),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6794 u88 88),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u113 Z2958 113),(R Z7351 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4798 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1083,(R Z6023 u118 118),Z1083,Z1083⟩,⟨(R (R Z2133 u106 106) u107 107),(R Z7082 u88 88),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨(R u127 Z3292 127),(R Z7561 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z341 79),Z5076,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1302 26),Z6406,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u113 Z2530 113),(R Z7174 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3637,(R Z7684 u122 122),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5301 u107 107) u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 (R u26 Z1512 26) 32),(R Z6670 u122 122),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u113 Z2744 113),(R Z7256 u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3868,Z7797,Z3868,Z3868⟩⟩,⟨⟨Z960,(R Z5614 u100 100),Z960,Z960⟩,⟨Z1871,Z6819,Z1871,Z1871⟩,⟨Z3093,(R Z7422 u122 122),Z3093,Z3093⟩,Z4504⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4835 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1167,Z6159,Z1167,Z1167⟩,⟨(R Z2214 u44 44),Z7101,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3395,Z7594,Z3395,Z3395⟩⟩,⟨⟨(R u1 Z426 1),(R Z5131 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1371,Z6479,Z1371,Z1371⟩,⟨(R u49 Z2547 49),Z7199,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3684,Z7708,Z3684,Z3684⟩⟩,⟨⟨(R u70 Z717 70),Z5349,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6736,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2841 127),Z7279,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨(R Z3990 u72 72),(R Z7831 u122 122),(R Z3990 u72 72),(R Z3990 u72 72)⟩⟩,⟨⟨Z979,(R Z5765 u100 100),Z979,Z979⟩,⟨(R u38 Z1935 38),Z6841,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u127 Z3164 127),(R Z7472 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4644 u124 124)⟩⟩,⟨⟨⟨Z160,(R (R Z4867 u72 72) u100 100),Z160,Z160⟩,⟨(R u32 Z1193 32),Z6218,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2347 u111 111),Z7128,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3500,Z7635,Z3500,Z3500⟩⟩,⟨⟨(R u76 Z496 76),Z5200,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u32 (R u26 Z1405 26) 32),Z6535,(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨(R u113 Z2623 113),Z7216,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3742,Z7737,Z3742,Z3742⟩⟩,⟨⟨(R u15 Z760 15),Z5416,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1712,Z6755,Z1712,Z1712⟩,⟨Z2891,(R (R Z7319 u88 88) u122 122),Z2891,Z2891⟩,(R Z4164 u106 106)⟩,⟨⟨Z1005,(R Z5820 u106 106),Z1005,Z1005⟩,⟨Z2013,(R Z6868 u122 122),Z2013,Z2013⟩,⟨Z3219,(R Z7509 u88 88),Z3219,Z3219⟩,(R Z4732 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4781 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1058,Z5986,Z1058,Z1058⟩,⟨Z2049,Z7050,Z2049,Z2049⟩,⟨(R u127 Z3256 127),(R (R Z7538 u88 88) u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R (R u70 Z295 70) u72 72) u102 102),Z5057,(R (R (R u70 Z295 70) u72 72) u102 102),(R (R (R u70 Z295 70) u72 72) u102 102)⟩,⟨(R u26 Z1290 26),(R Z6350 u88 88),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u112 (R u108 Z2491 108) 112),Z7155,(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,⟨Z3593,Z7660,Z3593,Z3593⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R Z5271 u100 100) u107 107),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1496,(R Z6598 u122 122),Z1496,Z1496⟩,⟨(R Z2695 u124 124),Z7241,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3830,(R (R Z7768 u118 118) u122 122),Z3830,Z3830⟩⟩,⟨⟨(R Z915 u90 90),Z5487,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1819,(R Z6799 u88 88),Z1819,Z1819⟩,⟨(R u26 Z2978 26),Z7379,(R u26 Z2978 26),(R u26 Z2978 26)⟩,(R Z4344 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4805 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1091,Z6110,Z1091,Z1091⟩,⟨Z2143,(R Z7087 u88 88),Z2143,Z2143⟩,⟨Z3318,(R (R (R Z7566 u88 88) u118 118) u122 122),Z3318,Z3318⟩⟩,⟨⟨(R Z349 u72 72),(R Z5082 u107 107),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u26 Z1306 26),Z6414,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u113 Z2534 113),Z7181,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3644,Z7688,Z3644,Z3644⟩⟩,⟨⟨(R Z692 u6 6),(R Z5312 u124 124),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u32 Z1516 32),(R Z6695 u118 118),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u38 Z2767 38),(R Z7263 u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3876,(R Z7802 u122 122),Z3876,Z3876⟩⟩,⟨⟨Z966,(R (R Z5636 u106 106) u124 124),Z966,Z966⟩,⟨Z1911,Z6826,Z1911,Z1911⟩,⟨(R Z3097 u44 44),Z7434,(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R (R Z4564 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4841 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1176 u88 88),Z6170,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2318,Z7107,Z2318,Z2318⟩,⟨Z3451,(R Z7604 u122 122),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5155 u100 100) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1382,(R Z6487 u118 118),Z1382,Z1382⟩,⟨(R u49 Z2551 49),(R Z7203 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3703,(R Z7716 u118 118),Z3703,Z3703⟩⟩,⟨⟨(R u15 Z728 15),Z5362,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u32 (R Z1628 u31 31) 32),Z6742,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u127 Z2850 127),(R Z7289 u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨(R (R Z4012 u72 72) u100 100),(R Z7839 u122 122),(R (R Z4012 u72 72) u100 100),(R (R Z4012 u72 72) u100 100)⟩⟩,⟨⟨Z983,(R (R Z5769 u100 100) u106 106),Z983,Z983⟩,⟨(R u38 (R Z1946 u6 6) 38),(R Z6846 u118 118),(R u38 (R Z1946 u6 6) 38),(R u38 (R Z1946 u6 6) 38)⟩,⟨Z3177,(R (R Z7488 u118 118) u122 122),Z3177,Z3177⟩,(R Z4664 u106 106)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z4881 u72 72) u124 124),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u32 Z1199 32),(R Z6227 u118 118),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u38 Z2356 38),Z7133,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3517,Z7640,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z531 15),Z5207,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u76 Z1428 76),Z6546,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u113 Z2634 113),Z7220,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3767,Z7741,Z3767,Z3767⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5437 u107 107),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z6762 u118 118),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z7331 u122 122),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,Z4188⟩,⟨⟨Z1012,(R Z5844 u106 106),Z1012,Z1012⟩,⟨Z2022,(R Z6880 u122 122),Z2022,Z2022⟩,⟨(R Z3227 u118 118),(R Z7514 u88 88),(R Z3227 u118 118),(R Z3227 u118 118)⟩,(R Z4755 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4786 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1072,Z5995,Z1072,Z1072⟩,⟨Z2084,Z7058,Z2084,Z2084⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7545 u88 88) u122 122),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R (R (R u70 Z299 70) u72 72) u102 102),(R Z5063 u100 100),(R (R (R u70 Z299 70) u72 72) u102 102),(R (R (R u70 Z299 70) u72 72) u102 102)⟩,⟨(R u26 Z1294 26),(R Z6370 u88 88),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u49 Z2515 49),Z7160,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3615,(R Z7666 u122 122),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z634 15),(R Z5290 u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u32 (R u26 Z1501 26) 32),(R Z6623 u118 118),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨Z2700,(R Z7247 u122 122),Z2700,Z2700⟩,⟨Z3854,(R Z7781 u122 122),Z3854,Z3854⟩⟩,⟨⟨Z938,(R Z5493 u106 106),Z938,Z938⟩,⟨Z1825,Z6808,Z1825,Z1825⟩,⟨Z3018,(R Z7395 u118 118),Z3018,Z3018⟩,Z4366⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4811 u72 72) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u70 Z1108 70),Z6126,(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z2153,(R Z7092 u88 88),Z2153,Z2153⟩,⟨Z3328,(R Z7576 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R Z375 u6 6),Z5087,(R Z375 u6 6),(R Z375 u6 6)⟩,⟨(R u26 Z1311 26),(R Z6446 u122 122),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u113 Z2538 113),(R Z7188 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3654,Z7694,Z3654,Z3654⟩⟩,⟨⟨(R Z696 u6 6),Z5319,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1535,(R Z6703 u118 118),Z1535,Z1535⟩,⟨Z2775,Z7269,Z2775,Z2775⟩,⟨Z3881,(R Z7813 u118 118),Z3881,Z3881⟩⟩,⟨⟨Z971,(R Z5690 u106 106),Z971,Z971⟩,⟨(R Z1922 u102 102),Z6830,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z3128 63),(R Z7442 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4582 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4847 u72 72) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1181,Z6186,Z1181,Z1181⟩,⟨Z2328,Z7114,Z2328,Z2328⟩,⟨Z3458,(R Z7616 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5176 u106 106) u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1392,Z6498,Z1392,Z1392⟩,⟨(R (R Z2593 u118 118) u122 122),(R Z7207 u88 88),(R (R Z2593 u118 118) u122 122),(R (R Z2593 u118 118) u122 122)⟩,⟨Z3719,(R Z7728 u118 118),Z3719,Z3719⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z5381 u100 100),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6747 u122 122),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2871,Z7296,Z2871,Z2871⟩,⟨(R Z4038 u72 72),(R (R Z7851 u118 118) u122 122),(R Z4038 u72 72),(R Z4038 u72 72)⟩⟩,⟨⟨Z987,(R (R Z5774 u100 100) u107 107),Z987,Z987⟩,⟨Z1999,Z6853,Z1999,Z1999⟩,⟨Z3196,(R Z7497 u88 88),Z3196,Z3196⟩,(R Z4684 u107 107)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R (R Z4887 u72 72) u106 106) u124 124),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1235,Z6250,Z1235,Z1235⟩,⟨(R u38 Z2366 38),Z7138,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3528,Z7644,Z3528,Z3528⟩⟩,⟨⟨(R u79 Z550 79),Z5214,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1468 u31 31),Z6558,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2664,Z7227,Z2664,Z2664⟩,⟨Z3793,Z7748,Z3793,Z3793⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5444 u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1770,Z6768,Z1770,Z1770⟩,⟨Z2912,Z7336,Z2912,Z2912⟩,Z4242⟩,⟨⟨(R Z1019 u88 88),(R Z5851 u106 106),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R Z2028 u111 111),Z7037,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u63 Z3233 63),(R (R Z7520 u88 88) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R (R Z4761 u72 72) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4769 u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1025,(R Z5947 u118 118),Z1025,Z1025⟩,⟨(R u38 Z2034 38),Z7042,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7525 u88 88),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4893 u72 72) u107 107),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1280,Z6302,Z1280,Z1280⟩,⟨(R u112 Z2378 112),Z7145,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3570,(R Z7650 u118 118),Z3570,Z3570⟩⟩,⟨⟨(R u76 Z599 76),Z5221,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1480,(R Z6567 u122 122),Z1480,Z1480⟩,⟨Z2669,Z7234,Z2669,Z2669⟩,⟨Z3810,Z7756,Z3810,Z3810⟩⟩,⟨⟨Z902,(R (R Z5467 u100 100) u107 107),Z902,Z902⟩,⟨Z1789,(R Z6778 u122 122),Z1789,Z1789⟩,⟨(R u113 Z2953 113),Z7345,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4301⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4794 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1078,Z6018,Z1078,Z1078⟩,⟨Z2128,Z7069,Z2128,Z2128⟩,⟨(R u63 Z3269 63),(R (R Z7551 u88 88) u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z309 15),Z5072,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1299 26),(R (R Z6395 u88 88) u118 118),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u113 Z2527 113),(R Z7170 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3620,(R Z7677 u122 122),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5296 u106 106) u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1509,(R Z6651 u122 122),Z1509,Z1509⟩,⟨(R u113 Z2738 113),Z7253,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3863,(R Z7794 u118 118),Z3863,Z3863⟩⟩,⟨⟨Z950,Z5507,Z950,Z950⟩,⟨Z1837,(R Z6816 u118 118),Z1837,Z1837⟩,⟨(R u127 Z3062 127),(R Z7404 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4484⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4831 u72 72) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1130,Z6146,Z1130,Z1130⟩,⟨(R Z2162 u44 44),Z7097,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3392,(R Z7587 u122 122),Z3392,Z3392⟩⟩,⟨⟨Z406,(R Z5100 u124 124),Z406,Z406⟩,⟨(R Z1366 u31 31),Z6462,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u49 Z2544 49),Z7193,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3680,(R Z7703 u118 118),Z3680,Z3680⟩⟩,⟨⟨(R u70 Z714 70),(R Z5325 u124 124),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6732,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u127 Z2834 127),Z7275,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨(R Z3982 u72 72),(R Z7822 u122 122),(R Z3982 u72 72),(R Z3982 u72 72)⟩⟩,⟨⟨Z976,(R Z5707 u124 124),Z976,Z976⟩,⟨(R u38 Z1929 38),(R Z6837 u118 118),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z3154 127),(R Z7459 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4624 u106 106)⟩⟩,⟨⟨⟨Z141,(R (R Z4863 u72 72) u100 100),Z141,Z141⟩,⟨(R u32 Z1190 32),Z6202,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2343 u111 111),Z7124,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3495,(R (R Z7632 u118 118) u122 122),Z3495,Z3495⟩⟩,⟨⟨(R u26 Z478 26),Z5193,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1398 26),(R Z6526 u118 118),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2610 49),(R (R Z7213 u88 88) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3738,Z7733,Z3738,Z3738⟩⟩,⟨⟨(R u79 Z752 79),(R Z5405 u107 107),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6752,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2880,(R Z7310 u88 88),Z2880,Z2880⟩,Z4128⟩,⟨⟨Z999,(R (R Z5786 u100 100) u124 124),Z999,Z999⟩,⟨Z2007,Z6865,Z2007,Z2007⟩,⟨Z3202,(R Z7503 u88 88),Z3202,Z3202⟩,Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4777 u72 72) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1052,(R Z5974 u88 88),Z1052,Z1052⟩,⟨(R u38 Z2042 38),Z7046,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u127 Z3252 127),(R (R Z7530 u88 88) u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u70 Z281 70),(R (R Z4901 u72 72) u124 124),(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R Z1286 u90 90),Z6338,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7150 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3579,Z7657,Z3579,Z3579⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z5251 u106 106),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1492,Z6590,Z1492,Z1492⟩,⟨Z2680,Z7238,Z2680,Z2680⟩,⟨Z3826,(R Z7765 u122 122),Z3826,Z3826⟩⟩,⟨⟨(R Z912 u90 90),(R Z5472 u100 100),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R Z1814 u100 100),(R Z6795 u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2968,Z7356,Z2968,Z2968⟩,Z4324⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4800 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1085,(R Z6026 u122 122),Z1085,Z1085⟩,⟨(R Z2134 u106 106),(R Z7083 u88 88),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R (R Z7562 u88 88) u118 118),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z5078 u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1303 26),Z6407,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u113 Z2531 113),Z7176,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3639,(R Z7685 u118 118),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z660 79),(R Z5305 u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 (R u26 Z1513 26) 32),Z6690,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u113 Z2745 113),Z7258,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3873,Z7799,Z3873,Z3873⟩⟩,⟨⟨Z961,(R (R Z5615 u100 100) u124 124),Z961,Z961⟩,⟨(R u38 Z1873 38),Z6820,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z3094 u44 44),Z7423,(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4512⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4836 u72 72) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1168,(R Z6162 u118 118),Z1168,Z1168⟩,⟨Z2215,Z7104,Z2215,Z2215⟩,⟨Z3397,(R Z7596 u122 122),Z3397,Z3397⟩⟩,⟨⟨(R u65 Z434 65),Z5135,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1375,Z6482,Z1375,Z1375⟩,⟨(R u49 Z2548 49),(R Z7200 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3686,(R Z7710 u118 118),Z3686,Z3686⟩⟩,⟨⟨(R Z720 u80 80),(R Z5350 u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6738,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2846 127),(R Z7282 u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨(R Z3992 u72 72),(R (R Z7832 u118 118) u122 122),(R Z3992 u72 72),(R Z3992 u72 72)⟩⟩,⟨⟨Z980,(R (R Z5766 u100 100) u124 124),Z980,Z980⟩,⟨(R u38 Z1936 38),Z6842,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u127 Z3165 127),(R Z7473 u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4648⟩⟩,⟨⟨⟨Z164,(R (R Z4876 u72 72) u106 106),Z164,Z164⟩,⟨(R u32 Z1196 32),Z6219,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2348,Z7129,Z2348,Z2348⟩,⟨Z3501,Z7636,Z3501,Z3501⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z5203,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u32 (R u26 Z1407 26) 32),Z6538,(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨(R u113 Z2624 113),Z7217,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3756,Z7738,Z3756,Z3756⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z5417 u124 124),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u38 Z1723 38),Z6757,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2902,Z7320,Z2902,Z2902⟩,(R Z4168 u107 107)⟩,⟨⟨Z1006,(R (R Z5821 u106 106) u124 124),Z1006,Z1006⟩,⟨Z2015,Z6870,Z2015,Z2015⟩,⟨(R (R Z3224 u118 118) u122 122),(R (R Z7510 u88 88) u118 118),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩,(R Z4751 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4782 u72 72) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1063,Z5990,Z1063,Z1063⟩,⟨(R u112 Z2064 112),(R Z7051 u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u127 Z3257 127),(R Z7539 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),Z5058,(R (R (R u70 Z296 70) u72 72) u102 102),(R (R (R u70 Z296 70) u72 72) u102 102)⟩,⟨(R u26 Z1291 26),(R Z6354 u88 88),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u112 (R u108 Z2492 108) 112),(R Z7156 u118 118),(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,⟨Z3595,Z7663,Z3595,Z3595⟩⟩,⟨⟨Z618,(R Z5274 u100 100),Z618,Z618⟩,⟨Z1497,Z6603,Z1497,Z1497⟩,⟨(R (R Z2697 u100 100) u124 124),Z7244,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3831,Z7778,Z3831,Z3831⟩⟩,⟨⟨Z917,(R (R Z5488 u106 106) u107 107),Z917,Z917⟩,⟨Z1821,(R Z6802 u88 88),Z1821,Z1821⟩,⟨(R u26 Z2981 26),Z7380,(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z4352⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z4806 u72 72) u106 106),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1094,(R Z6114 u88 88),Z1094,Z1094⟩,⟨Z2144,(R Z7088 u88 88),Z2144,Z2144⟩,⟨Z3319,Z7567,Z3319,Z3319⟩⟩,⟨⟨Z359,Z5083,Z359,Z359⟩,⟨(R u26 Z1307 26),Z6434,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u113 Z2535 113),Z7185,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3647,Z7689,Z3647,Z3647⟩⟩,⟨⟨(R Z693 u6 6),Z5314,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u26 Z1519 26),(R Z6698 u122 122),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2768,(R Z7264 u122 122),Z2768,Z2768⟩,⟨Z3878,Z7804,Z3878,Z3878⟩⟩,⟨⟨Z967,(R (R Z5665 u100 100) u106 106),Z967,Z967⟩,⟨(R Z1918 u102 102),(R Z6827 u118 118),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z3124,Z7436,Z3124,Z3124⟩,(R (R Z4568 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4842 u72 72) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1177 u88 88),Z6174,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2319,Z7108,Z2319,Z2319⟩,⟨Z3452,(R Z7610 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z446 65),(R Z5156 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,(R Z6490 u122 122),Z1388,Z1388⟩,⟨(R u113 Z2570 113),(R Z7204 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3704,(R Z7717 u122 122),Z3704,Z3704⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5375 u100 100) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z6744,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u127 Z2852 127),(R Z7290 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨(R Z4018 u72 72),(R Z7841 u122 122),(R Z4018 u72 72),(R Z4018 u72 72)⟩⟩,⟨⟨Z984,(R (R Z5771 u100 100) u106 106),Z984,Z984⟩,⟨Z1977,(R Z6847 u122 122),Z1977,Z1977⟩,⟨Z3186,(R Z7489 u88 88),Z3186,Z3186⟩,(R (R Z4668 u106 106) u124 124)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R Z4882 u72 72),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u32 Z1200 32),(R Z6230 u122 122),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u38 Z2357 38),Z7134,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3519,(R Z7641 u118 118),Z3519,Z3519⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5209,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),Z6547,(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨(R u113 Z2635 113),Z7224,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3771,Z7744,Z3771,Z3771⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5440,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6763 u122 122),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R (R Z2909 u88 88) u118 118),Z7332,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z4194⟩,⟨⟨Z1016,(R (R Z5845 u106 106) u124 124),Z1016,Z1016⟩,⟨(R Z2024 u111 111),(R Z6881 u118 118),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R (R Z3228 u118 118) u122 122),(R Z7515 u88 88),(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩,(R Z4756 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4789 u72 72) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1074,Z5998,Z1074,Z1074⟩,⟨Z2096,Z7062,Z2096,Z2096⟩,⟨Z3264,(R Z7546 u88 88),Z3264,Z3264⟩⟩,⟨⟨Z300,(R Z5066 u106 106),Z300,Z300⟩,⟨(R u26 Z1295 26),(R Z6378 u88 88),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u49 Z2518 49),(R Z7162 u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3616,Z7669,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z645 79),Z5291,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u32 Z1503 32),(R Z6626 u122 122),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2705 49),Z7248,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3858,Z7783,Z3858,Z3858⟩⟩,⟨⟨Z940,(R Z5496 u107 107),Z940,Z940⟩,⟨Z1828,Z6809,Z1828,Z1828⟩,⟨(R u63 Z3024 63),(R Z7396 u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4446 u107 107)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4812 u72 72),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1110 70),Z6130,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2154,(R (R Z7093 u88 88) u118 118),Z2154,Z2154⟩,⟨Z3351,(R Z7577 u122 122),Z3351,Z3351⟩⟩,⟨⟨(R Z376 u6 6),Z5089,(R Z376 u6 6),(R Z376 u6 6)⟩,⟨Z1341,Z6450,Z1341,Z1341⟩,⟨(R u113 Z2540 113),Z7189,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3660,(R Z7695 u118 118),Z3660,Z3660⟩⟩,⟨⟨(R Z697 u6 6),(R Z5320 u106 106),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1536,(R Z6706 u122 122),Z1536,Z1536⟩,⟨Z2806,(R Z7270 u118 118),Z2806,Z2806⟩,⟨Z3882,(R Z7814 u122 122),Z3882,Z3882⟩⟩,⟨⟨Z972,(R (R Z5691 u106 106) u124 124),Z972,Z972⟩,⟨Z1923,Z6831,Z1923,Z1923⟩,⟨(R u63 Z3140 63),(R Z7443 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4584 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4848 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u32 Z1184 32),Z6190,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2330,(R Z7116 u118 118),Z2330,Z2330⟩,⟨Z3465,(R Z7617 u122 122),Z3465,Z3465⟩⟩,⟨⟨(R u65 Z452 65),(R Z5177 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1393,Z6507,Z1393,Z1393⟩,⟨Z2594,(R Z7208 u88 88),Z2594,Z2594⟩,⟨Z3722,(R Z7729 u122 122),Z3722,Z3722⟩⟩,⟨⟨(R u79 Z747 79),Z5394,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6748,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2872,(R Z7305 u118 118),Z2872,Z2872⟩,⟨(R Z4040 u72 72),(R (R Z7852 u118 118) u122 122),(R Z4040 u72 72),(R Z4040 u72 72)⟩⟩,⟨⟨Z988,(R (R Z5776 u100 100) u107 107),Z988,Z988⟩,⟨Z2001,(R Z6854 u118 118),Z2001,Z2001⟩,⟨Z3197,(R (R Z7499 u88 88) u118 118),Z3197,Z3197⟩,(R (R Z4688 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z4888 u72 72) u106 106),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u26 Z1236 26),Z6255,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2367,Z7141,Z2367,Z2367⟩,⟨Z3536,Z7645,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z555 79),(R Z5215 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1470 u31 31),Z6559,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2665,Z7228,Z2665,Z2665⟩,⟨Z3794,Z7751,Z3794,Z3794⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5451,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1783,Z6769,Z1783,Z1783⟩,⟨(R u49 Z2920 49),Z7340,(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4246 u124 124)⟩,⟨⟨Z1020,(R (R Z5852 u106 106) u124 124),Z1020,Z1020⟩,⟨(R Z2029 u111 111),Z7038,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u63 Z3234 63),(R (R Z7521 u88 88) u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R (R Z4762 u72 72) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25384 ok25384)
